"""Standalone numerical screening with the C-MA-008-Occluded-Robust-Focusing projection bank. NumPy only."""
import argparse
from pathlib import Path
import numpy as np

def bounds(bank,weights):
    a=np.asarray(weights)
    if a.shape!=(8,) or a.dtype.kind not in 'iu' or not np.all((1<=a)&(a<=16)):
        raise ValueError("Expected eight integer amplitudes, each between 1 and 16")
    if int(bank["version"])!=1 or list(bank["offset_mm"])!=[-40,-20,0,20,40]:
        raise ValueError("Unknown bank version or grid")
    drive=bank['drive'][:,None,:]*bank['mask']
    ref=drive[:,2,:]
    ref=ref/np.linalg.norm(ref,axis=1,keepdims=True)
    trial=drive*np.repeat(a,16)[None,None,:]
    trial/=np.linalg.norm(trial,axis=2,keepdims=True)
    lower=np.abs(np.einsum('ij,ikj->ik',bank['projection'],trial))**2
    ov=np.abs(np.einsum('ij,ikj->ik',ref.conj(),trial))**2
    upper=lower+bank['gamma'][:,None]*np.maximum(0,1-ov)
    if not (np.isfinite(upper).all() and np.isfinite(lower).all() and np.all(upper>=lower)):
        raise ValueError("Invalid data")
    return lower.min(axis=1),upper.min(axis=1)

def longest(mask):
    best=run=0
    for ok in mask:
        run=run+1 if ok else 0
        best=max(best,run)
    return best

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('amps',type=int,nargs=8)
    cli.add_argument('--bank',type=Path,default=Path(__file__).with_name('ma008_bank.npz'))
    args=cli.parse_args()
    with np.load(args.bank,allow_pickle=False) as bank:
        lo,hi=bounds(bank,args.amps)
    print('Numerical estimates only. No formal rounding guarantees.')
    for n in (70,75,80,83):
        passed=lo>=n/100+1e-10
        failed=hi<n/100-1e-10
        print(f'R{n}  pass {passed.sum():2}  fail {failed.sum():2}  unresolved {(~passed & ~failed).sum():2}  '
              f'longest run [{longest(passed)}, {longest(~failed)}]')
