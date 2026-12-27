from sympy import symbols, Function, diff, simplify, collect, expand
r,v,n=symbols('r v n')
X=Function('X')(r,v)
D=1-1/r
mu=1/(2*r**2)
b=D*X/r**5
U=lambda Z: -D*diff(Z,r)
V=lambda Z: 2*diff(Z,v)+D*diff(Z,r)
eq=U(V(b))+(2*mu-5*D/r)*V(b)+(D/r+2*mu)*U(b)+(D*(n-2-4*D)/r**2+4*mu**2)*b
print(simplify(-r**7/D**2 * eq-(2*r**2*diff(X,v,r)+r*(r-1)*diff(X,r,r)+(7-4*r)*diff(X,r)+(6-n-15/r)*X)))
Delta=r**2*D
S=-2
psi=D**2/r*X
dr=lambda F: diff(F,r)+diff(F,v)/D
R=r**4/Delta*diff(psi,v,v)-Delta**(-S)*dr(Delta**(S+1)*dr(psi))-2*S*(r**2/(2*Delta)-r)*diff(psi,v)+(n-2)*psi
print(simplify(-r/D**2 * R-(2*r**2*diff(X,v,r)+r*(r-1)*diff(X,r,r)+(7-4*r)*diff(X,r)+(6-n-15/r)*X)))
k=Function('k')(r,v)
B=2*r**2*diff(k,r,v)+2*r*diff(k,v)+diff(r*(r-1)*diff(k,r),r)
LL=r**2*diff(B,r,r)+2*r*diff(B,r)-2*B-(n-2)*diff(r**2*diff(k,r),r)
F=-(diff(k,r,r)+2*diff(k,r)/r)/2
X=r**5*F
print(simplify(-r**3*LL/2-(2*r**2*diff(X,v,r)+r*(r-1)*diff(X,r,r)+(7-4*r)*diff(X,r)+(6-n-15/r)*X)))
