"""Independent resonance test through arbitrary prescribed m.
Three checks:
1. symbolic transformation and the special exact homogeneous solution;
2. local beta equation (without the four-term projected moment recurrence);
3. a zero-residue Wronskian proof giving the coefficient in closed form.
"""
from fractions import Fraction as F
from collections import defaultdict
from sympy import symbols,Function,diff,factor,expand,exp,log,simplify,Rational
import sys
r=symbols("r")
n,m=symbols("n m",positive=True,integer=True)
x=r-1
k=n-2
X=Function("X")(r);beta=Function("beta")(r)
def radial(U):
    return r*(r-1)*diff(U,r,2)+(7-4*r-m*r*r)*diff(U,r)+(6-n-15/r)*U
def other(U):return r*r*diff(U,r,2)+2*r*diff(U,r)-2*U
U=-m*(r*r*diff(X,r)+r*X)+diff(r*(r-1)*diff(X,r),r)-diff(beta,r)
T=-r**5*(diff(X,r,2)+2*diff(X,r)/r)/2
resid=radial(T)+r**3*other(U)/2
constraint=r*r*diff(beta,r,2)-2*beta-k*r*r*diff(X,r)
assert expand(resid+r**3*diff(constraint,r)/2)==0
print("GC-009 (14) differential identity holds modulo derivative of the beta constraint.")
W=exp(m*x)*r**7*x**(m-3)
b=1-3/n
Y=exp(m*x)*x**(m-2)*r**5*(r-3/n)
def on_res(f):return factor(f.subs(m,n*k/3))
logY=m+(m-2)/x+5/r+1/(r-3/n)
logW=m+7/r+(m-3)/x
assert simplify(diff(W,r)/W-logW)==0
assert simplify(factor(diff(Y,r)/Y-logY))==0
assert on_res(r*x*(diff(logY,r)+logY**2)+(7-4*r-m*r**2)*logY+(6-n-15/r))==0
assert simplify(logW+(7-4*r-m*r**2)/(r*x))==0
Hfactor=(r-3/n)*x/r**2
assert simplify(factor(Y/W-Hfactor))==0
assert simplify(Hfactor/(r*x)-(r-3/n)/r**3)==0
d=k/(k+3)
Xfirst=1-d*(1-1/r)
betaFirst=k*d/2-m*(1-d)*r**2/2+d/r
assert on_res(U.subs({X:Xfirst,beta:betaFirst}).doit())==0
assert on_res(constraint.subs({X:Xfirst,beta:betaFirst}).doit())==0
assert on_res(betaFirst.subs(r,1))==0
assert on_res(diff(betaFirst,r).subs(r,1)+k)==0
print("Exact special outgoing solution, Wronskian and homogeneous first column verified.")
def transfer(ell,n,k,m,X0,P1):
    xx,bb=defaultdict(F),defaultdict(F)
    xx[0]=F(X0)
    bb[1]=F(P1)
    for i in range(1,m+1):
        if i>=2:
            src=k*((i-1)*xx[i-1]+2*(i-2)*xx[i-2]+(i-3)*xx[i-3])
            bb[i]=(src-2*(i-1)*(i-2)*bb[i-1]-((i-2)*(i-3)-2)*bb[i-2])/(i*(i-1))
        L=(i*(i-1)-m*(2*i-1))*xx[i-1]-m*(i-1)*xx[i-2]-i*bb[i]
        if i<m:xx[i]=-L/(i*(i-m))
    return L,xx,bb
def residue(n,m):
    b=F(n-3,n)
    hh=defaultdict(F)
    hh[0]=F(1)
    for i in range(1,m-1):
        p=(b+1)*(i-1)+m*b+3*b+2
        q=i-2+m*(b+1)+5
        hh[i]=-(p*hh[i-1]+q*hh[i-2]+m*hh[i-3])/(b*i)
        assert hh[i]*(-1)**i>0
    return F(n+m,(m-1)**2)*hh[m-2]
def polynomial_P(bb,i):
    return sum((-1)**(i-j)*(i-j+1)*bb[j] for j in range(i+1))
def verify(ell):
    n=ell*(ell+1);k=n-2;m=n*k//3
    assert 3*m==n*k and m%8==0
    L1,x1,b1=transfer(ell,n,k,m,1,-k)
    L2,x2,b2=transfer(ell,n,k,m,0,1)
    assert L1==0
    assert all(x1[i]==F((-1)**i*k,k+3) for i in range(1,m))
    c=residue(n,m)
    assert L2==c and c>0
    print("ell", ell, "m",m, "zero, positive, residue agree. c bit lengths",c.numerator.bit_length(),c.denominator.bit_length())
    if ell==2:
        assert c==F(88744,9)
        assert -F(2*k,m)*F(18,7)*c==-F(177488,7)
        print("Direct coefficient", c)
        for i in range(1,m+1):
            print(i,x1[i] if i<m else "-",polynomial_P(b1,i),x2[i] if i<m else "-",polynomial_P(b2,i))
if __name__=='__main__':
    limit=int(sys.argv[1]) if len(sys.argv)>1 else 8
    for ell in range(2,limit+1): verify(ell)

