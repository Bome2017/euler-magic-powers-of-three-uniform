import sympy as s
from itertools import combinations
t=s.symbols('t')
F=[t*t-12,4-6*t,6+4*t,4+6*t,t*t-6,12-2*t,6-4*t,12+2*t,t*t+4]
R=s.Matrix(3,3,F)
assert (R*R.T-(t*t+14)**2*s.eye(3)).applyfunc(s.expand)==s.zeros(3)
for f,g in combinations(F,2):
    p,q=s.Poly(f*f,t),s.Poly(g*g,t)
    assert p.monic()!=q.monic()
assert max(sum(abs(c) for c in s.Poly(f,t).all_coeffs()) for f in F)<=14
P={1}; B=1
for k in range(1,4):
    v=1000*B+1
    Q=[int(f.subs(t,v))**2 for f in F]
    assert all(Q)
    P={a*b for a in P for b in Q}
    B*=max(Q)
    assert len(P)==9**k and max(P)==B
    print(k,len(P), 'parameter digits',len(str(v)))
