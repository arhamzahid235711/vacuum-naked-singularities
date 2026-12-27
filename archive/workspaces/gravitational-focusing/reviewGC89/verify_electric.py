"""Referee 3. Direct jet checks on a round stereographic chart.
No equations are taken from an earlier audit.
Coordinates 0=advanced time, 1=radius, 2,3=normal stereographic coordinates.
"""
from functools import lru_cache
from sympy import Matrix, zeros, eye, symbols, Function, simplify, factor, diff, cancel, expand, Rational, binomial
v,r,x,y,n=symbols('v r x y n')
coord=(v,r,x,y)
D=1-1/r
F=(1+(x*x+y*y)/4)**-2
g=Matrix([[-D,1,0,0],[1,0,0,0],[0,0,r*r*F,0],[0,0,0,r*r*F]])
ig=Matrix([[0,1,0,0],[1,D,0,0],[0,0,1/(r*r*F),0],[0,0,0,1/(r*r*F)]])
u=range(4)
ang=range(2,4)
@lru_cache(None)
def G(a,b,c):
    return factor(sum(ig[a,d]*(diff(g[d,c],coord[b])+diff(g[b,d],coord[c])-diff(g[b,c],coord[d])) for d in u)/2)
def pole(expr):
    return expr.subs({x:0,y:0})
def test_harmonic(m,mag):
    P=[1,x,x*x-y*y][m]
    Y=P*(1-n*(x*x+y*y)/(4*(m+1)))
    xi=Matrix([diff(Y,x),diff(Y,y)])
    if mag: xi=Matrix([[0,1],[-1,0]])*xi
    H=Matrix(2,2,lambda i,j:diff(xi[j],coord[i+2])-sum(G(d,i+2,j+2)*xi[d-2] for d in ang))
    H=H+H.T-H.trace()*eye(2)
    f,t=(0,0) if mag else (Function('f')(v,r),Function('t')(v,r))
    b=Function('b')(v,r)
    k=Function('k')(v,r)
    h=zeros(4)
    h[0,0]=f*Y
    for i in ang:
        h[0,i]=h[i,0]=b*xi[i-2]
        for j in ang:
            h[i,j]=r*r*((F*t*Y if i==j else 0)+k*H[i-2,j-2])
    @lru_cache(None)
    def C(a,i,j):
        return sum(ig[a,l]*(diff(h[l,i],coord[j])+diff(h[l,j],coord[i])-diff(h[i,j],coord[l])-2*sum(h[l,d]*G(d,i,j) for d in u)) for l in u)/2
    @lru_cache(None)
    def Ri(i,j):
        return factor(pole(sum(diff(C(a,i,j),coord[a])-diff(C(a,i,a),coord[j])+
                           sum(G(a,a,l)*C(l,i,j)+C(a,a,l)*G(l,i,j)-G(a,j,l)*C(l,i,a)-C(a,j,l)*G(l,i,a) for l in u)
                           for a in u)))
    H0=H.applyfunc(pole)
    if m==0:
        assert not mag
        assert factor(Ri(1,1)+diff(t,r,2)+2*diff(t,r)/r)==0
        print("rr trace tested")
        print("Direct rv", Ri(1,0))
        target=(diff(f,r,2)+2*diff(f,r)/r-n*diff(b,r)/r**2-2*diff(t,v)/r-2*diff(t,v,r)-diff(D,r)*diff(t,r))/2
        assert factor(Ri(1,0)-target)==0
        print("rv tested electric")
        alpha=Function("alpha")(v)
        fp=(n*b+(r*r-1)*diff(alpha,v)+alpha*D)/r**2
        assert factor(target.subs(t,alpha*D).subs(diff(f,r,2),diff(fp,r)).subs(diff(f,r),fp).doit())==0
        print("integrated fp tested")
        assert pole(C(1,1,0))==diff(f,r)/2
        assert pole(C(0,1,0))==0
        assert factor(sum(pole(C(a,a,0)) for a in ang)-diff(t,v))==0
        assert factor(sum(pole(C(a,a,1)) for a in u)-diff(t,r))==0
    elif m==1:
        i=3 if mag else 2
        assert pole(xi[i-2])!=0
        expected=(diff(b,r,2)-2*b/r**2-(n-2)*diff(k,r)-diff(t,r))/2
        assert factor(Ri(1,i)/pole(xi[i-2])-expected)==0
        print("ra tested", "magnetic" if mag else "electric")
    else:
        assert (H0*H0).trace()!=0
        R=Matrix(2,2,lambda i,j:Ri(i+2,j+2))
        R=R-R.trace()*eye(2)/2
        expected=(diff(b,r)-2*r**2*diff(k,r,v)-2*r*diff(k,v)-diff(r*(r-1)*diff(k,r),r))/2
        assert (R-expected*H0).applyfunc(factor)==zeros(2)
        # Direct curvature variation from C^i_{aj}, not from the claimed radial equation
        def curv(i,j):
            # R^i_{ r j r} linearization
            return pole(diff(C(i,1,1),coord[j])-diff(C(i,j,1),r)+sum(G(i,j,l)*C(l,1,1)+C(i,j,l)*G(l,1,1)-G(i,1,l)*C(l,j,1)-C(i,1,l)*G(l,j,1) for l in u))
        K=Matrix(2,2,lambda i,j:curv(i+2,j+2))
        K=K-K.trace()*eye(2)/2
        assert (K+H0*(diff(k,r,2)+2*diff(k,r)/r)/2).applyfunc(factor)==zeros(2)
        print("tf(ab) and extreme curvature tested", "magnetic" if mag else "electric")
test_harmonic(0,False)
for m in [1,2]:
    for mag in [False,True]: test_harmonic(m,mag)
def Teuk(X):
    return 2*r**2*diff(X,r,v)+r*(r-1)*diff(X,r,2)+(7-4*r)*diff(X,r)+(6-n-15/r)*X
k=Function('k')(v,r)
bprime=2*r*r*diff(k,r,v)+2*r*diff(k,v)+diff(r*(r-1)*diff(k,r),r)
L=r*r*diff(bprime,r,2)+2*r*diff(bprime,r)-2*bprime-(n-2)*diff(r*r*diff(k,r),r)
assert factor(Teuk(-r**5*(diff(k,r,2)+2*diff(k,r)/r)/2)+r**3*L/2)==0
print("elimination to horizon equation tested")
mu=1/(2*r**2)
X=Function('X')(v,r)
b=D*X/r**5
def U(z):return -D*diff(z,r)
def V(z):return 2*diff(z,v)+D*diff(z,r)
eq=U(V(b))+(2*mu-5*D/r)*V(b)+(D/r+2*mu)*U(b)+(D*(n-2-4*D)/r**2+4*mu**2)*b
assert factor(-r**7*eq/D**2-Teuk(X))==0
print("external equation change of dependent variable tested")

