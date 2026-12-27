"""Direct time evolution of a mixed pair, with all lower corrections.
All arithmetic is rational. Time functions are Laurent polynomials in s,
D=s*d/ds. We solve the inhomogeneous hierarchy at each s with the actual
initial conditions, not only its endpoint projection.
"""
from fractions import Fraction as Q
from collections import defaultdict
from math import comb
from sympy import Matrix,Rational
class P(dict):
    def __init__(self,terms=0):
        if isinstance(terms,dict):
            super().__init__({i:Q(v) for i,v in terms.items() if v!=0})
        else:super().__init__({0:Q(terms)} if terms else {})
    def __neg__(self):
        return P({i:-v for i,v in self.items()})
    def __add__(self,u):
        if not isinstance(u,P):u=P(u)
        d=dict(self)
        for i,v in u.items():d[i]=d.get(i,Q(0))+v
        return P(d)
    __radd__=__add__
    def __sub__(self,u):return self+(-u)
    def __rsub__(self,u):return -self+u
    def __mul__(self,u):
        if not isinstance(u,P):
            u=Q(u)
            return P({i:v*u for i,v in self.items()})
        d=defaultdict(Q)
        for i,v in self.items():
            for j,w in u.items():d[i+j]+=v*w
        return P(d)
    __rmul__=__mul__
    def __truediv__(self,u):return self*Q(1,u)
    def __pow__(self,j):
        if j<0: raise ValueError
        if j==0:return P(1)
        if j==1:return self
        return (self*self)**(j//2)*(self if j%2 else 1)
    def D(self):return P({i:i*v for i,v in self.items()})
    def val(self,s):return sum((v*Q(s)**i for i,v in self.items()),Q(0))
    def shiftint(self,j):
        """solve (D+j)X=self with X(1)=0, assuming no logarithmic source"""
        assert not self.get(-j)
        h=P({i:v/(i+j) for i,v in self.items()})
        return h-P({-j:h.val(1)})
    def moment(self,j):
        """integrate s^j self(s) ds/s from 1 to 2"""
        assert not self.get(-j)
        return sum((v*(Q(2)**(i+j)-1)/(i+j) for i,v in self.items()),Q(0))
    def derivative(self,m):
        out=self
        for _ in range(m):out=P({i-1:i*v for i,v in out.items() if i})
        return out
s=P({1:1});z=P()
def angular_constants(ell):
    a1=1-Q((ell+1)**2-1,(2*ell+1)*(2*ell+3))-Q(ell**2-1,(2*ell+1)*(2*ell-1))
    a2=1-Q((ell+1)**2-4,(2*ell+1)*(2*ell+3))-Q(ell**2-4,(2*ell+1)*(2*ell-1))
    return a1,3*a2,1-3*a2/2,6-15*a1/2
def initial(s0,m,kap,alpha=z,S=None,Qc=None,Tc=None,binit=None):
    """Solve coefficient ODE in time. b represents r^2 psi or the linear metric shift."""
    g=[z]*(m+1);b=[z]*(m+1)
    g[0]=s0
    b[1]=-kap*s0 if binit is None else binit
    for i in range(1,m+1):
        if i>=2:
            t=((i-1)*g[i-1]+2*(i-2)*g[i-2]+(i-3)*g[i-3])
            rhs=kap*t-2*(i-1)*(i-2)*b[i-1]-((i-2)*(i-3)-2)*b[i-2]
            if i==2:rhs=rhs+alpha
            if S is not None:rhs=rhs+kap*S[i-2]-(i-1)*Qc[i-1]
            b[i]=rhs/(i*(i-1))
        forcing=b[i]-(i-1)*g[i-1]-((2*i-1)*g[i-1]+(i-1)*g[i-2]).D()/i
        if S is not None:forcing=forcing-S[i-1].D()/(2*i)-Tc[i]
        g[i]=forcing.shiftint(i)
        assert g[i].D()+i*g[i]==forcing and g[i].val(1)==0
    return g,b
def mul(u,v):
    return [sum((u[i]*v[k-i] for i in range(k+1)),P()) for k in range(len(u))]
def add(u,v):return [x+y for x,y in zip(u,v)]
def subtract(u,v):return [x-y for x,y in zip(u,v)]
def times(u,a):return [x*a for x in u]
def radial(u):return [(k+1)*v for k,v in enumerate(u[1:])]+[P()]
def horizon(ell,m,e,h):
    kap=ell*(ell+1)-2
    a1,C,W,V=angular_constants(ell)
    r2=[1,2,1]+[0]*(m-2)
    r4=mul(r2,r2)
    ri2=[(-1)**i*(i+1) for i in range(m+1)]
    D0=[0]+[(-1)**(i-1) for i in range(1,m+1)]
    a=48*e.shiftint(1)
    Te=times(D0,a)
    k,b=initial(e,m,4,a)
    l,jj=initial(h,m,kap)
    j=mul(jj,ri2)
    fp=mul(add(add(times(b,6),times([0,2,1]+[0]*(m-2),a.D()/2)),times(D0,a)),ri2)
    f=[P()]+[term/(i+1) for i,term in enumerate(fp[:-1])]
    for arr in [Te,k,b,l,j,f]:
        for u in arr:
            assert min(u.keys(),default=0)>=0
            assert u.val(1)==u.val(2)==0
    G=add(times(Te,2-3*a1),times(k,-3*a1))
    J=add(times(Te,W),times(k,-2*C))
    Qc=subtract(mul(mul(r4,G),radial(j)),times(mul(mul(r2,b),radial(l)),V))
    S=mul(mul(r2,J),radial(l))
    lnu=[u.D()/2 for u in l]
    Tc=mul(r2,add(subtract(mul(J,add(subtract(lnu,j),mul(D0,radial(l)))),times(mul(f,radial(l)),W)),times(mul(b,radial(j)),V/kap)))
    # Hist = integral_t^log2 e Dh. Unweighted integral vanishes.
    Hist=-(e*h.D()).shiftint(0)
    assert Hist.val(1)==Hist.val(2)==0
    ch0=C*e*h
    b1=-kap*ch0-2*kap*C*Hist-Qc[0]
    g,bm=initial(ch0,m,kap,S=S,Qc=Qc,Tc=Tc,binit=b1)
    return g,bm,S,Qc,Tc,Hist
def exact_test(ell=2,order=5):
    n=ell*(ell+1);kap=n-2;m=kap*n//3
    w=(s-1)*(2-s)
    e=((s*(3-s))**m*w**(m+order)).derivative(m)
    h=((s*(3-s))**m*w**(m+order+1)).derivative(m)
    assert (e*h.D()).moment(0)==0
    assert all(u.moment(j)==0 for u in [e,h] for j in range(1,m+1))
    g,bm,S,Qc,Tc,Hist=horizon(ell,m,e,h)
    bare=g[m].val(2)
    # A simple scalar polynomial basis of corrections. We use one more
    # free profile, fixing its order m-1 moment to zero just as in the
    # reduced endpoint map.
    basis=[w**order*s**a for a in range(m)]
    columns=[initial(phi,m,kap)[0] for phi in basis]
    mat=Matrix([[arr[i].val(2) for arr in columns] for i in range(1,m)]
                 +[[phi.moment(m) for phi in basis]])
    rhs=Matrix([-g[i].val(2) for i in range(1,m)]+[0])
    coeff=list(mat.inv()*rhs)
    correction=sum((base*Q(c) for c,base in zip(coeff,basis)),P())
    assert correction.moment(m)==0
    cg,cb=initial(correction,m,kap)
    gt=add(g,cg)
    bt=add(bm,cb)
    assert all(a.val(2)==0 for a in gt[:m])
    assert gt[m].val(2)!=0
    exact=-2**(m-1)*gt[m].val(2)
    # Direct comparison against the weighted residual, for all the actual
    # corrected lower functions (no setting X0 to zero in this test).
    assert Hist.moment(m)==(e*h.D()).moment(m)/m
    X=[u.moment(m) for u in gt[:m]]
    L=((m*(m-1)-m*(2*m-1))*X[-1]-m*(m-1)*X[-2]
       -m*bt[m].moment(m)-Q(m,2)*S[m-1].moment(m)+m*Tc[m].moment(m))
    assert L==2*m*exact
    # Direct nullspace test in top row.
    zero=Matrix([0]*(m-1)+[1])
    nullcoeff=list(mat.inv()*zero)
    knul=sum((base*Q(c) for c,base in zip(nullcoeff,basis)),P())
    nul,_=initial(knul,m,kap)
    assert all(a.val(2)==0 for a in nul)
    assert knul.moment(m)==1
    print("ell =",ell,"m =",m,"endpoint vanishing order =",order)
    print("Uncorrected chi_m(2)",bare)
    print("Corrected chi_m(2)",gt[m].val(2))
    print("L_m",L)
    print("All first moments, unweighted torsion, retained equations and projected residual checked.")
    print("Independent unit omitted-moment perturbation has zero effect through order m.")
if __name__=='__main__':exact_test()

