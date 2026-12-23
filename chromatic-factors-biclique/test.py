"""Rebuild the certificates, test additional inputs, and reject a corruption."""
from pathlib import Path
from random import Random
from construct import build
from verify import check
import json

examples = {
    'quadratic': [1,0,1],
    'quartic': [1,0,0,0,1],
    'quintic': [-1,1,0,0,0,1],
    'repeated': [1,0,3,0,3,0,1],
    'septic': [1,4,-4,-10,3,6,-1,1],
    'octic': [1,0,0,0,0,0,0,0,1],
}
if __name__=='__main__':
    for name,f in examples.items():
        obj = build(f)
        check(obj)
        p = Path(__file__).parent/'examples'/(name+'.json')
        if json.loads(p.read_text()) != obj:
            raise ValueError('Reproduction failed')
        print('verified',name,flush=True)
    rng = Random(20261213)
    for d in range(1,7):
        for _ in range(6):
            f = [rng.randrange(-1000,1001) for i in range(d)]+[1]
            check(build(f))
    print('verified 36 more monic polynomials')
    obj['counts'][0] += 1
    try:
        check(obj)
    except ValueError:
        print('rejected altered certificate')
    else:
        raise AssertionError('Accepted altered certificate')
