"""Deliberately corrupt inputs in memory. No stored record is altered."""
from copy import deepcopy
import json
import cover, finite
from poly import X
from cert import R, p, q, F

if not __debug__:
    raise RuntimeError("enable assertions")


def reject(label, f, expected):
    try:
        f()
    except expected:
        print('rejected', label)
        return
    raise AssertionError('accepted ' + label)


def test():
    data = json.loads(finite.path.read_text())['8']
    ex = deepcopy(data)
    ex['primal'][-1] = '2/3'
    reject('false eight-voter guarantee',lambda: finite.verify(8,ex),AssertionError)
    for label, value in [('negative dual weight','-1'),('wrong dual normalization','1')]:
        ex = deepcopy(data)
        ex['dual'][0][1] = value
        reject(label,lambda: finite.verify(8,ex),AssertionError)
    ex = deepcopy(data)
    ex['dual'][0][0][0] += 1
    reject('ninth voter in witness',lambda: finite.verify(8,ex),AssertionError)
    reject('negative quadratic with positive endpoints',
           lambda: ((X-F(1,2))*(X-F(1,2))-F(1,100)).positive(0,1),ValueError)
    reject('false trial range',lambda: R.between(0,p,q,1),ValueError)
    reject('concave corner test',lambda: cover.quadratic(0,1,0),AssertionError)
    assert cover.quadratic(1,0,1) == 0
    print('seven negative tests passed')


if __name__ == '__main__':
    test()
