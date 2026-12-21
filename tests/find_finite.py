"""Optional search. Rounded guesses are accepted only after exact checks."""
import json
import numpy as np
from scipy.optimize import linprog
from finite import constraints, verify, path


def find(n):
    keys, rows = zip(*constraints(n))
    a = np.array(rows, dtype=float)
    obj = np.zeros(len(rows[0])-1)
    obj[-1] = -1
    ans = linprog(obj, -a[:, 1:], a[:, 0], bounds=(None, None), method='highs-ds',
                  options={'primal_feasibility_tolerance': 1e-9, 'dual_feasibility_tolerance': 1e-9})
    assert ans.success
    # Select an independent set from the active constraints. Re-solve
    # both systems over QQ before testing all rows.
    from sympy import Matrix
    active = np.flatnonzero(ans.ineqlin.residual < 1e-6)
    basis = []
    for i in active:
        if Matrix([row[1:] for row in basis+[rows[i]]]).rank() > len(basis):
            basis.append(rows[i])
        if len(basis) == len(obj):
            break
    primal = Matrix([row[1:] for row in basis]).inv()*Matrix([-row[0] for row in basis])
    nz = np.flatnonzero(ans.ineqlin.marginals < -1e-12)
    dual = Matrix([rows[i][1:] for i in nz]).T.gauss_jordan_solve(Matrix([0]*(len(obj)-1)+[-1]))[0]
    record = {'primal': list(map(str, primal)),
              'dual': [[keys[i], str(t)] for i,t in zip(nz, dual)]}
    verify(n, record)
    return record


if __name__ == '__main__':
    results = {n: find(n) for n in range(1,25)}
    path.write_text(json.dumps(results, indent=2)+'\n')
