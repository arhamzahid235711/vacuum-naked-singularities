"""Checks of GF-051--054.

The torsion identity uses exact SymPy integration in one angular direction.
The numerical test uses the scalar optical system and its angular derivative,
and also tests the first control derivative by complex-step differentiation.
The approximate cell energies here are piecewise constant square pulses
with exact unit averages, a numerical model of the smooth group construction.
The convergence proof in the note uses genuinely smooth profiles.
"""
from sympy import symbols, Matrix, diff, integrate, simplify
import numpy as np
from scipy.integrate import solve_ivp

r, ep = symbols("r epsilon",real=True)
f0,f1,f2,g0,g1,g2,U,V,dU,dV = symbols("f0 f1 f2 g0 g1 g2 U V dU dV")
base=f0+f1*r+f2*r**2
dbase=g0+g1*r+g2*r**2
b=r**5*(1-r)**5
u=diff(b,r,2)
w=diff(u,r)
for a in [u,w]:
    assert integrate(a,(r,0,1))==integrate(r*a,(r,0,1))==0
C=integrate(w**2,(r,0,1))
def tor(phi, dphi):
    return phi*diff(dphi,r)-diff(phi,r)*dphi
dZ=tor(base+ep*(u*U+w*V),dbase+ep*(u*dU+w*dV))-tor(base,dbase)
assert simplify(integrate(dZ.expand(),(r,0,1))+2*ep**2*C*(U*dV-V*dU))==0
T,r1,r2=symbols("T r1 r2")
assert simplify(Matrix([[r1-T,r2-T],[-1,-1]]).det()-(r2-r1))==0
print("Exact torsion change and optical determinant passed. Integral C =",C)

def intensity(t, a, x):
    h=0.42+0.17*t+a*(0.25+0.11*t*t)+x*(0.27+t*0.13)
    return h*h, 2*h*(0.27+t*0.13)

def rhs(y, e, ex):
    phi,p,q,z,T=y
    return np.array([p,-e*phi,z,-e*q-ex*phi,phi*z-p*q],dtype=complex)

def continuous(a):
    return solve_ivp(lambda t,y: rhs(y,*intensity(t,a,0.3)), [0.,1.],
                     [0.5+0j,1.,0.02,0.01,0.],rtol=3e-13,atol=3e-14,
                     method='DOP853').y[:,-1]

def flow(y, e, ex, h):
    # Constant potential. The fifth component is the torsion source integral
    # using q=∂_x phi. Its derivative has slope −ex*phi**2.
    phi,p,q,z,T=y
    if e==0:
        return np.array([phi+h*p,p,q+h*z,z,T+h*(phi*z-p*q)])
    a=e**0.5
    c=np.cos(a*h)
    s=np.sin(a*h)/a
    ds=(h*c-s)/(2*e)
    dc=-h*s/2
    P=phi*c+p*s
    Q=-phi*e*s+p*c
    Px=q*c+z*s+ex*(phi*dc+p*ds)
    Qx=-q*e*s+z*c+ex*(-phi*(s+e*ds)+p*dc)
    # Numerically stable triangular integration of the optical torsion via
    # an eight-point Gauss rule on the constant-potential segment
    tau=h*quad_t
    g=(phi*np.cos(a*tau)+p*np.sin(a*tau)/a)**2
    memory=T+h*(phi*z-p*q)-ex*h**2*np.dot(quad_w,(1-quad_t)*g)
    return np.array([P,Q,Px,Qx,memory])

quad_t,quad_w=np.polynomial.legendre.leggauss(8)
quad_t=(quad_t+1)/2
quad_w=quad_w/2

def cells(a, count, groups):
    widths=4.**-np.arange(1,groups+1)
    step=1/count
    y=np.array([0.5+0j,1.,0.02,0.01,0.])
    for j in range(count):
        E,Ex=intensity((j+0.5)*step,a,0.3)
        for width in widths:
            y=flow(y,E/(groups*width),Ex/(groups*width),step*width)
        y=flow(y,0.,0.,step*(1-widths.sum()))
    return y

def split(y):
    return y.real,y.imag/1.e-20

control=0.18+1.e-20j
target,dtarget=split(continuous(control))
print("groups cells max error max control-derivative error")
for groups in (2,8,20):
    previous=1.
    for count in (8,32,128,512):
        val,dval=split(cells(control,count,groups))
        error=np.max(abs(val-target))
        derror=np.max(abs(dval-dtarget))
        print(f"{groups:6d} {count:5d} {error:.5e} {derror:.5e}")
        assert max(error,derror)<previous
        assert max(error,derror)*count < 1.0
        previous=max(error,derror)
print("Cell convergence and control derivative checks passed.")

