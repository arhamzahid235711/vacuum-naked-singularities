"""Exact algebraic checks for the matching manuscript. Requires SymPy."""
import sympy as sp

n,r,v,x=sp.symbols("n r v x")
D=1-1/r
P=r*(r-1)
mu=1/(2*r**2)
X=sp.Function("X")(r,v)

def T(X):
    return (2*r*r*X.diff(r,v)+P*X.diff(r,2)
            +(7-4*r)*X.diff(r)+(6-n-15/r)*X)

def U(f):
    return -D*f.diff(r)

def V(f):
    return 2*f.diff(v)+D*f.diff(r)

def dhr(b):
    return U(V(b))+(2*mu-5*D/r)*V(b)+(D/r+2*mu)*U(b)+(D*(n-2-4*D)/r**2+4*mu**2)*b

def zero(f):
    assert sp.simplify(sp.together(f))==0, sp.simplify(sp.together(f))

zero(T(X)+r**7/D**2*dhr(D*X/r**5))
print("DHR radial conversion OK")
k=sp.Function("k")(r,v)
F=-(k.diff(r,2)+2*k.diff(r)/r)/2
br=2*r*r*k.diff(r,v)+2*r*k.diff(v)+(P*k.diff(r)).diff(r)
L=r*r*br.diff(r,2)+2*r*br.diff(r)-2*br-(n-2)*(r*r*k.diff(r)).diff(r)
zero(T(r**5*F)+r**3*L/2)
print("Radial Ricci elimination OK")

N=n*(n-2)
hz=sp.Matrix([[(n-3)/2,-1],[-2*N,2*(n+1)]])
zero(hz.det()+N+3)
print("HZ determinant OK")

def coeff(i,k):
    d=i-k
    return (-1)**d*sp.Rational(1,i+1)*(k*(k-1)+(7*d+10)*k+(n-6)*(d+1)+sp.Rational(15,2)*(d+1)*(d+2))

def radial_generator(t):
    return (x/(1+x)*t.diff(x,2)+(3-4*x)/(1+x)**2*t.diff(x)
            +(6-n)/(1+x)**2*t-15/(1+x)**3*t)

for i in range(6):
    for j in range(i+2):
        a=sp.series(radial_generator(x**j),x,0,i+1).removeO().expand().coeff(x,i)
        if j==i+1:
            zero(a-(i+1)*(i+3))
        else:
            zero(a+(i+1)*coeff(i,j))
print("TJ coefficients through j=6 OK")

for j in range(1,7):
    I=[1]
    for i in range(j-1):
        I.append(sp.expand(-sum(coeff(i,l)*I[l] for l in range(i+1))/(j-1-i)))
    diag=sp.expand(sum(coeff(j-1,l)*I[l] for l in range(j)))
    poly=sp.Poly((-1)**(j-1)*diag.subs(n,n+6),n)
    assert poly.degree()==j and all(q>0 for q in poly.all_coeffs())
    elec=diag*(-N-3*(j+2))/(2*j*(j+1))
    magn=diag*(N-3*(j+2))/(2*j*(j+1))
    assert elec.subs(n,6)!=0 and ((magn.subs(n,6)==0)==(j==6))
    print("j",j,"at n=6, scalar map to Y_j(2) from moment j+1: E",elec.subs(n,6),"F",magn.subs(n,6))

