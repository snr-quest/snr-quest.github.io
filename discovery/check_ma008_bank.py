"""Small independent regression test using only the projection bank and NumPy."""
from pathlib import Path
import json
import numpy as np
from screen_ma008 import bounds, longest

with np.load(Path(__file__).with_name('ma008_bank.npz'),allow_pickle=False) as db:
    for key,d in json.loads(Path(__file__).with_name("profiles.json").read_bytes()).items():
        lo,hi=bounds(db,d["amps"])
        np.testing.assert_allclose([lo,hi],[d["lo"],d["hi"]],atol=1e-11,rtol=0)
        assert np.all(lo<=np.array(d["full"])+1e-10) and np.all(hi>=np.array(d["full"])-1e-10)
    samples=np.random.default_rng(20261226).integers(1,17,size=(128,8))
    r=np.array([bounds(db,v) for v in samples])
    p=r[:,0,:,None] >= np.array([.70,.75,.80,.83])+1e-10
    f=r[:,1,:,None] < np.array([.70,.75,.80,.83])-1e-10
    assert (p.sum(),f.sum())==(2273,44130)
    runs=np.array([(longest(p[i,:,j]),longest(~f[i,:,j])) for i in range(128) for j in range(4)])
    assert (runs[:,0]<=runs[:,1]).all()
    print('Longest run determined for',sum(runs[:,0]==runs[:,1]),'of',len(runs))
    print('Five-point minimum: definitely pass / possibly pass',(runs>=5).sum(axis=0))
    assert sum(runs[:,0]==runs[:,1])==467 and list((runs>=5).sum(axis=0))==[50,54]
    for a,label,expected in [([1]*8,"Uniform",(24,27)),([13,11,8,3,8,9,14,13],"#35",(57,57))]:
        lo,hi=bounds(db,a)
        assert (longest(lo>=.8+1e-10),longest(hi>=.8-1e-10))==expected
        print(label,'R80',expected)
