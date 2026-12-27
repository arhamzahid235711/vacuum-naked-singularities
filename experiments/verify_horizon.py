"""Independent algebra checks for GF-020--023. Only symbolic algebra, no PDE solver."""
from sympy import Matrix, Integer, symbols, eye, simplify, integrate, diff, Rational
lam, f1, f2, rho = symbols("lambda f1 f2 rho",real=True)
Q=lam*(lam-2)
block=Matrix([[(lam-3)/2,1],[-2*Q,-2*(lam+1)]])
inv=Matrix([[-2*(lam+1),-1],[2*Q,(lam-3)/2]])/(Q+3)
assert simplify(block*inv)==eye(2)
assert simplify(block.det()-Q-3)==0
Pe=Pb=2-lam
for P,term,anticipated in [(Pe,Q,-(Q+6)/2),(Pb,0,(Q-6)/2)]:
    assert simplify((P-3)*(1+P)/2-term-Rational(3,2)-anticipated)==0
# Symbols for the null frame e_1,e_2,U,L and a type-D algebraic Riemann tensor.
G=Matrix([[1,0,0,0],[0,1,0,0],[0,0,0,-2],[0,0,-2,0]])
e1,e2,U,L = [eye(4)[:,i] for i in range(4)]
a=f1*e1+f2*e2
X=[e1+f1*L,e2+f2*L]
Uf=U+2*a+(f1**2+f2**2)*L
def bivector(x,y):
    return Matrix([x[i]*y[j]-x[j]*y[i] for i,j in [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]])
C=Matrix.zeros(6,6)
C[0,0]=-rho
C[1,2]=C[2,1]=C[3,4]=C[4,3]=-rho
C[5,5]=4*rho
def R(w,z,x,y):
    return (bivector(w,z).T*C*bivector(x,y))[0].expand()
frame=[e1,e2,U,L]
Ric=Matrix(4,4, lambda i,j: sum(G.inv()[a,b]*R(frame[a],frame[j],frame[b],frame[i]) for a in range(4) for b in range(4)))
assert Ric==Matrix.zeros(4,4)
assert simplify((Uf.T*G*Uf)[0])==0 and (Uf.T*G*L)[0]==-2
assert all(simplify((v.T*G*Uf)[0])==0 for v in X)
A=Matrix(2,2,lambda i,j:R(X[i],Uf,X[j],Uf))
b=Matrix(2,1,lambda i,j:R(X[i],Uf,Uf,L)/2)
df=Matrix([f1,f2])
assert simplify(A-6*rho*(2*df*df.T-(df.T*df)[0]*eye(2)))==Matrix.zeros(2,2)
assert simplify(b+3*rho*df)==Matrix.zeros(2,1)
# Polynomial endpoint tests from the original time derivatives for each parity.
s=symbols("s",real=True)
for ell in range(2,10):
    n=Integer(ell*(ell+1))
    for k in [(s-1)**2*(s-2)**2,s*(s-1)**3*(s-2)**4]:
        M=integrate(k,(s,1,s))
        M0=integrate(k,(s,1,2))
        M1=integrate((2-s)*k,(s,1,2))
        h=integrate(s*diff(k,s)/2+(n-2)*k/2,(s,1,s))
        assert simplify(h.subs(s,2)-(n-3)*M0/2)==0
        for electric in [0,1]:
            t=-2*electric*n*(n-2)*M
            torsion=(n-2)*k/2
            beta=(2-n)*h-t/2+s*torsion
            afinal=integrate(-beta+3*h,(s,1,2))
            target=3*M0+((1-2*electric)*n*(n-2)-6)*M1/2
            assert simplify(afinal-target)==0
print('All horizon algebra checks passed (symbols, exact cut, vacuum algebra, 32 endpoint examples).')

