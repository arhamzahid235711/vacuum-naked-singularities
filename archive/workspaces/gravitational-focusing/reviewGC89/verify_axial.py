"""Exact Killing-current, mixed angular coefficients and horizon checks.
No code from the GC-008/009 notes is used.
"""
from sympy import Matrix,diag,zeros,eye,symbols,Function,expand,factor,trace,diff,Poly,legendre,Rational as R,integrate
import itertools as it

nu,r,z,phi=symbols('nu r z phi')
coords=(nu,r,z,phi)
def fun(a): return Function(a)(nu,r,z)
H,B,Q,L,a,b=map(fun,('H','B','Q','L','a','b'))
v=Matrix([b,0,a,1])
gbase=Matrix([[H,1,B],[1,0,0],[B,0,Q]])
baseInv=gbase.inv()
g=diag(gbase,0)+L*v*v.T
inv=zeros(4);inv[:3,:3]=baseInv
inv[:3,3]=-baseInv*v[:3,:]
inv[3,:3]=inv[:3,3].T
inv[3,3]=1/L+(v[:3,:].T*baseInv*v[:3,:])[0]
assert (g*inv-eye(4)).applyfunc(factor)==zeros(4)
assert factor(g.det()+Q*L)==0
X=g[:,3]
dX=Matrix(4,4,lambda i,j:diff(X[j],coords[i])-diff(X[i],coords[j]))
raised=inv*dX*inv.T
# I=Q*F^{nu r}/L, J=Q*F^{nu z}/L, K=Q*F^{r z}/L.
currents=[factor(Q*raised[i,j]/L) for i,j in [(0,1),(0,2),(1,2)]]
expected=[Q*diff(b,r)-B*diff(a,r),diff(a,r),diff(a,nu)-diff(b,z)-H*diff(a,r)+B*diff(b,r)]
for i in range(3):
    assert factor(currents[i]-expected[i])==0
print("Raw four-dimensional determinant, inverse and the three antisymmetric currents checked.")
# The common density multiplying these currents is L^(3/2) Q^(-1/2).
# Mixed expansion for e E2 and h F_ell, scalar functions arbitrary.
R0=r*r
D=1-1/r
A=1-z*z
Y=(3*z*z-1)/2
te,k,f,b0,l,j=map(lambda a:Function(a)(nu,r),('te','k','f','b0','l','j'))
u1,u2=symbols('u1 u2')
dq=te*Y+3*k*A
dl=te*Y-3*k*A
eps,delta=symbols('eps delta')
def pp(u):
    return factor(diff(u,eps,delta).subs({eps:0,delta:0}))
def azint(p):
    return sum(2*coef/(e[0]+1) for e,coef in Poly(p,z).terms() if e[0]%2==0)
def azi(p):
    return factor(azint(expand(p)))
def avgA(ell,h):
    return 1-R((ell+1)**2-h*h,(2*ell+1)*(2*ell+3))-R(ell*ell-h*h,(2*ell+1)*(2*ell-1))
# Include arbitrary neighboring mixed harmonics to test orthogonality.
Ac=Function("Ac")(nu,r);Bc=Function("Bc")(nu,r)
Ad=Function("Ad")(nu,r);Bd=Function("Bd")(nu,r)
for ell in range(2,9):
    n=ell*(ell+1); kap=n-2
    P=legendre(ell,z); Pp=diff(P,z); Ppp=diff(Pp,z)
    Dp=diff(legendre(ell+2,z),z);Dpp=diff(Dp,z)
    assert expand(diff(A*A*Ppp,z)+kap*A*Pp)==0
    I1=azi(A*Pp**2); I2=azi(A**2*Ppp**2)
    assert I2==kap*I1
    a1=azi(A**2*Pp**2)/I1;a2=azi(A**3*Ppp**2)/I2
    assert (a1,a2)==(avgA(ell,1),avgA(ell,2))
    C=3*a2;W=1-3*a2/2;V=6-15*a1/2
    G=2*te*(1-3*a1/2)-3*k*a1
    J=W*te-2*C*k
    assert C>0 and V==3*azi(z*A**2*Pp*Ppp)/I1
    if ell==2:
        assert (C,W,V,a1)==(R(18,7),-R(2,7),R(12,7),R(4,7))
        assert expand(G-(2*te-12*k)/7)==0
    aa=delta*l*Ppp+eps*delta*(Ac*Ppp+Ad*Dpp)
    bb=delta*j*Pp+eps*delta*(Bc*Pp+Bd*Dp)
    q=R0/A*(1+eps*dq)
    t=R0*A*A*(1+eps*(3*dl-dq)/2)
    gbaseH=-D+eps*f*Y;gbaseB=3*eps*z*b0
    # Use four-dimensional formulas already checked, then integrate the
    # derivative in z explicitly, on unrestricted angular polynomials.
    I_m=expand(diff(t*(q*diff(bb,r)-gbaseB*diff(aa,r)),eps,delta).subs({eps:0,delta:0}))
    J_m=expand(diff(t*diff(aa,r),eps,delta).subs({eps:0,delta:0}))
    K_m=expand(diff(t*(diff(aa,nu)-diff(bb,z)-gbaseH*diff(aa,r)+gbaseB*diff(bb,r)),eps,delta).subs({eps:0,delta:0}))
    I_m=I_m.cancel()
    Ip=azint(Pp*I_m)/I1
    Jp=azint(Ppp*J_m)/I2
    Kp=azint(Ppp*K_m)/I2
    assert factor(azint(Pp*diff(J_m,z))/I1+kap*Jp)==0
    assert factor(azint(Pp*diff(K_m,z))/I1+kap*Kp)==0
    assert factor(Ip-(r**4*diff(Bc,r)+r**4*G*diff(j,r)-V*r**2*b0*diff(l,r)))==0
    assert factor(Jp-r**2*(diff(Ac,r)+J*diff(l,r)))==0
    assert factor(Kp-r**2*(diff(Ac,nu)-Bc+D*diff(Ac,r)+J*(diff(l,nu)-j+D*diff(l,r))-W*f*diff(l,r)+V/kap*b0*diff(j,r)))==0
    # Horizon mixed term from division by the vertical metric component
    horizon_correction=azi(A**2*Ppp**2*3*A)/I2
    assert horizon_correction==C
    # Mixed metric representative and area source cancellation.
    E=Matrix([[3*A,0],[0,-3*A]])
    F=Matrix([[0,A**2*Ppp],[Ppp,0]])
    assert (E*F+F*E).applyfunc(expand)==zeros(2)
    assert trace(E*F)==0
    print("ell",ell, "C W V", C,W,V, "all projected terms checked")
print("Exact angular checks passed.")

