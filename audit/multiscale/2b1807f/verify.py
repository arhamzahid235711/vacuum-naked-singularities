"""Independent exact sign and rank checks of the new argument.
Inputs only the explicit 4-D Lorentz action and the vacuum Weyl formula as in
the earlier referee script. Does not test PDEs or the hypotheses of any theorem.
"""
import runpy, pathlib
import sympy as sp
env=runpy.run_path(str(pathlib.Path(__file__).parent/'prev/verify_ue024.py'))
E,B,R=map(env.get, ('E','B','R'))
d,w=map(sp.Matrix,(sp.symbols("d0:3",real=True),sp.symbols("w0:3",real=True)))
basis=sp.eye(3)
D,W=[sp.Matrix.hstack(*(x.cross(v) for v in basis.columnspace())) for x in (d,w)]
A=sp.Matrix([[sp.zeros(1),d.T],[d,W]])
eta=sp.diag(-1,1,1,1)
assert A.T*eta+eta*A==sp.zeros(4)
pairs=((1,0),(2,0),(3,0),(2,3),(3,1),(1,2))
M=sp.Matrix(6,6,lambda i,j:R(*pairs[i],*pairs[j]))
assert M==sp.Matrix([[E,B],[B,-E]])
def wedge(a,b):
    return sp.Matrix([a[i]*b[j]-a[j]*b[i] for i,j in pairs])
e=sp.eye(4)
K=sp.Matrix.hstack(*(wedge(A[:,i],e[:,j])+wedge(e[:,i],A[:,j]) for i,j in pairs))
assert K==sp.Matrix([[W,D],[-D,W]])
J=K.T*M+M*K
C=E+sp.I*B
L=W+sp.I*D
assert (J[:3,:3]+sp.I*J[:3,3:] - C*L + L*C).expand()==sp.zeros(3)
ax=sp.diag(1,1,-2)
Z=ax*L-L*ax
assert sp.solve(list(Z),[*d,*w]) == {w[0]:0,w[1]:0,d[0]:0,d[1]:0}
assert A[:,3].subs({w[0]:0,w[1]:0}) == d[2]*e[:,0]
a,b=sp.symbols("a b",real=True)
I=(8*((a*ax)**2-(b*ax)**2).trace())**2+(16*((a*ax)*(b*ax)).trace())**2
assert sp.expand(I-48**2*(a**2+b**2)**2)==0
print('B6101–6124: Lorentz action, Weyl decomposition, commutator, axial stabilizer, scalar and boost constraint checked.')

