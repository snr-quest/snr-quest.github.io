"""Rebuild the C-CD-001-Robust-Focusing projection bank and chart from C-MA-008-Occluded-Robust-Focusing source fields."""
import json
from pathlib import Path
import sys, argparse
import numpy as np
ROOT = Path(__file__).resolve().parents[1]
parser=argparse.ArgumentParser()
parser.add_argument("--repo",type=Path,default=ROOT)
parser.add_argument("--fields",type=Path)
parser.add_argument("--verify",action="store_true",help="Check published artifacts; fetch pinned ETH files unless --fields is given")
parser.add_argument("--export",type=Path,help="Write a reusable projection bank (.npz)")
parser.add_argument("--profiles",type=Path,help="Write the five example profiles")
args=parser.parse_args()
if not (args.fields or args.verify):
    parser.error("provide --fields or --verify")
sys.path.insert(0,str(args.repo))
import airy, airy_extract as source

# read_port checks the project SHA-256 for each raw port before parsing it.
from concurrent.futures import ThreadPoolExecutor
with ThreadPoolExecutor(max_workers=5) as pool:
    fields=np.stack(list(pool.map(lambda p:source.read_port(p,args.fields),range(128))),axis=1)
assert fields.shape==(91,128,16)
assert source.OFFSETS==airy.OFFSETS
assert np.all(fields[:,:,:4]==fields[:,0:1,:4])

def drive(row,amps):
    x,z=row[0,[1,3]]
    D=np.hypot(x-source.X,z-source.Z)
    modes=np.repeat(amps,16)*np.exp(1j*source.K*D)/D
    masks=[]
    for shift in source.OFFSETS:
        cx,cz=.885+shift/1000,1.5348649646984565
        t=np.clip(((cx-source.X)*(x-source.X)+(cz-source.Z)*(z-source.Z))/D**2,0,1)
        masks.append(np.hypot(source.X+t*(x-source.X)-cx,source.Z+t*(z-source.Z)-cz)>.1)
    return modes,np.array(masks)

def check(index,row,amps):
    G=(row[:,4::2]+1j*row[:,5::2]).T
    G[3:]*=np.sqrt(1.256637061e-6/8.854187817e-12)
    T=G/np.linalg.svd(G,compute_uv=False)[0]
    v,masks=drive(row,amps)
    norms=np.linalg.norm(masks*v,axis=1)
    assert min(norms)>0
    beams=(masks*v/norms[:,None]).T
    x=beams[:,2]
    ref=T@x
    a=np.linalg.norm(ref)
    assert a>0
    u=ref/a
    # This block uses only the nominal response and one projected complex
    # number per port in the union of the changed supports, per target.
    changed=np.any(masks!=masks[2],axis=0)
    row_data=u.conj()@T[:,changed]
    delta=(masks.astype(int)-masks[2].astype(int))[:,changed]*v[changed]/norms[:,None]
    pred=np.abs(a*norms[2]/norms+delta@row_data)
    l1=np.linalg.norm(delta,ord=1,axis=1)
    rho=np.minimum(1,np.abs(x.conj()@beams))
    bound=np.maximum(0,a*rho-np.sqrt(max(0,1-a*a))*np.sqrt(1-rho*rho))
    # Full channels are used here as an independent evaluation of the inequality.
    actual=np.linalg.norm(T@beams,axis=0)
    np.testing.assert_allclose(pred,np.abs(u.conj()@(T@beams)),atol=1e-12,rtol=0)
    assert (bound<=pred+1e-11).all() and (pred<=actual+1e-11).all()
    # Independent of the evaluated taper. Compute once per target.
    if index not in fixed:
        v0,_=drive(row,[1]*8)
        x0=v0*masks[2]
        x0/=np.linalg.norm(x0)
        u0=T@x0
        u0/=np.linalg.norm(u0)
        g0=u0.conj()@T
        residual=T-np.outer(u0,g0)
        gamma=np.linalg.svd(residual,compute_uv=False)[0]**2
        fixed[index]=(x0,g0,gamma)
    x0,g0,gamma=fixed[index]
    projected=np.abs(g0@beams)**2
    upper=projected+gamma*np.maximum(0,1-np.abs(x0.conj()@beams)**2)
    assert (projected<=actual**2+1e-11).all() and (actual**2<=upper+1e-11).all()
    return np.vstack([np.array([bound,pred,actual])**2,projected,upper]),l1,changed.sum()

def run(values,threshold):
    return airy.longest([int(np.floor(1e6*v)) for v in values],threshold)

totals=np.zeros(5,dtype=int)
fixed={}
profiles={}
for issue,x in [('uniform',airy.DEMO),*airy.ARCHIVE.items()]:
    a=x['amps']
    scores,l1,ports=zip(*(check(index,row,a) for index,row in enumerate(fields)))
    scores=np.array(scores)
    profiles[issue]=dict(amps=a, **{name:arr.round(12).tolist() for name,arr in
        zip(("overlap","full","lo","hi"),scores[:,[0,2,3,4],:].min(axis=2).T)})
    l1=np.array(l1)
    assert np.all(scores[:,2,:]*1e6+1e-6>=np.array([airy.profile(a,s) for s in source.OFFSETS]).T)
    print('source',issue,'changed ports (min/median/max)',min(ports),np.median(ports),max(ports))
    for k in ['R70','R75','R80','R83']:
        t=airy.LIMITS[k]
        vals=scores.min(axis=2)
        rows=[run(v,t) for v in vals.T]
        frozen=airy.measure(a,k)
        pass_mask=vals[:,3]>=t/1e6+1e-10
        fail_mask=vals[:,4]<t/1e6-1e-10
        assert not np.any(pass_mask & (vals[:,2]<t/1e6))
        assert not np.any(fail_mask & (vals[:,2]>=t/1e6))
        totals+=np.array([len(vals),pass_mask.sum(),fail_mask.sum(),(vals[:,2]>=t/1e6).sum(),(vals[:,0]>=t/1e6).sum()],dtype=int)
        print(k,*(r['count'] for r in [*rows,frozen]))
        if issue=='35' and k=='R80':
            sl=slice(frozen['first'],frozen['last']+1)
            err=np.sqrt(scores[sl,1,:])-np.sqrt(t/1e6)
            tolerance=np.min(np.divide(err,l1[sl],out=np.full_like(err,np.inf),where=l1[sl]>0))
            print('R80 #35 intervals',rows,'frozen',frozen)
            print('R80 #35 on frozen interval: minima',vals[sl].min(axis=0))
            print('R80 #35 minimum amplitude margin',err.min(),'per-port amplitude tolerance',tolerance)
            print('R80 #35 changed ports on frozen interval',min(ports[sl]),max(ports[sl]))
print("target tests, shared pass, shared fail, actual pass, universal pass",totals)

# Hold out more amplitude vectors. One reference row per position was fixed
# without looking at these vectors. Counts are deterministic coverage checks,
# not independent measurements, empirical device probabilities or formal proofs.
rng=np.random.default_rng(20261226)
weights=rng.integers(1,17,size=(128,8))
thresholds=np.array([.70,.75,.80,.83])
counts=np.zeros((4,5),dtype=int)
gap=[]
for i,row in enumerate(fields):
    x0,g0,gamma=fixed[i]
    v,masks=drive(row,[1]*8)
    beams=weights.repeat(16,axis=1)[:,None,:]*(masks*v)[None,:,:]
    beams/=np.linalg.norm(beams,axis=2,keepdims=True)
    # This block uses no full G. Compress with a fixed nominal anchor.
    lo=np.abs(np.einsum('j,ikj->ik',g0,beams))**2
    rem=np.maximum(0,1-np.abs(np.einsum('j,ikj->ik',x0.conj(),beams))**2)
    hi=lo+gamma*rem
    # Compare against full-field floating-point evaluation afterwards.
    G=(row[:,4::2]+1j*row[:,5::2]).T
    G[3:]*=np.sqrt(1.256637061e-6/8.854187817e-12)
    T=G/np.linalg.svd(G,compute_uv=False)[0]
    truth=np.linalg.norm(np.einsum('lj,ikj->ikl',T,beams),axis=2)**2
    assert np.all(lo<=truth+1e-11) and np.all(truth<=hi+1e-11)
    true_min=truth.min(axis=1)
    lower,upper=lo.min(axis=1),hi.min(axis=1)
    gap.extend(true_min-lower)
    for j,t in enumerate(thresholds):
        ok=lower>=t+1e-10
        bad=upper<t-1e-10
        assert not (ok & (true_min<t)).any()
        assert not (bad & (true_min>=t)).any()
        counts[j]+=[len(ok),int(ok.sum()),int(bad.sum()),int((~ok & ~bad).sum()),int((true_min>=t).sum())]
print('random tapers, columns: total / pass / fail / unresolved / full-field pass')
print(counts)
print('total',counts.sum(axis=0),'worst missed energy',max(gap))
if args.export or args.verify:
    drives,masks=zip(*(drive(row,[1]*8) for row in fields))
    arrays=dict(version=1,source=source.SOURCE,
        grid_sha256=airy.SHA,offset_mm=source.OFFSETS,
        um=[r['um'] for r in airy.ROWS],drive=np.stack(drives),mask=np.stack(masks),
        projection=np.stack([fixed[i][1] for i in range(91)]),
        gamma=np.array([fixed[i][2] for i in range(91)]))

    if args.export:
        np.savez_compressed(args.export,**arrays)
    if args.verify:
        here=Path(__file__).resolve().parent
        with np.load(here/"ma008_bank.npz",allow_pickle=False) as db:
            assert set(arrays)==set(db.files)
            for name,arr in arrays.items():
                if np.asarray(arr).dtype.kind in "fc":
                    np.testing.assert_allclose(arr,db[name],atol=1e-10,rtol=1e-10)
                else:
                    np.testing.assert_array_equal(arr,db[name])
        published=json.loads((here/"profiles.json").read_bytes())
        assert published.keys()==profiles.keys()
        for key,case in profiles.items():
            for name,values in case.items():
                np.testing.assert_allclose(values,published[key][name],atol=1e-10,rtol=0)
        print("Rebuilt C-CD-001-Robust-Focusing from ETH and matched the distributed bank and chart")
if args.profiles:
    args.profiles.write_text(json.dumps(profiles,indent=1)+"\n",encoding="utf8")
