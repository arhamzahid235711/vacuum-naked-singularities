import sympy as S
r,n,v=S.symbols('r n v')
D=1-1/r; m=1/(2*r*r)
u=lambda f:-D*S.diff(f,r)
w=lambda f:2*S.diff(f,v)+D*S.diff(f,r)
X=S.Function('X')(v,r)
for f in (D*X,D*X/r**5):
 E=u(w(f))+(2*m-5*D/r)*w(f)+(D/r+2*m)*u(f)+(D*(n-2-4*D)/r**2+4*m*m)*f
 print(S.collect(S.expand(S.cancel(-E*r*r*X/(D*f))),[X,*E.atoms(S.Derivative)],S.factor))
x=S.Symbol('x')
def b(i,k):
 t=x**k
 return -S.expand(S.series((x/(1+x)*t.diff(x,2)+(3-4*x)/(1+x)**2*t.diff(x)+(6-n-15/(1+x))/(1+x)**2*t),x,0,i+1).removeO()).coeff(x,i)/(i+1)
for j in range(1,7):
 c=[1]
 for i in range(j):
  c.append(S.factor(sum(b(i,k)*c[k] for k in range(i+1))/(-(j-i-1) if i<j-1 else 1)))
 print(j,c[-1],S.factor(c[-1].subs(n,6)))
