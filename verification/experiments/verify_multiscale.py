"""Local component tests for MS. The final plane waves illustrate GC-019.
Nothing here simulates the repaired spacetime or decides its completeness.
"""
from functools import lru_cache
from itertools import product
from math import exp
from sympy import I, Matrix, Rational, cancel, diag, diff, expand, symbols
from scipy.integrate import quad, solve_ivp


def zero(x):
    if isinstance(x, Matrix):
        for entry in x:
            zero(entry)
    else:
        assert cancel(expand(x)) == 0, x


def pair(x, form, y):
    return (x.T * form * y)[0]


# N, L, e1, e2 as columns in the spin basis p p', q q', p q', q p'.
N, L, X, Y = range(4)
tetrad = Matrix([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, -I], [0, 0, 1, I]])
tetrad = tetrad * diag(1, 1, Rational(1, 2), Rational(1, 2))
bits = ((0, 0), (1, 1), (0, 1), (1, 0))
eta = Matrix([[0, -2, 0, 0], [-2, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
inverse = eta.inv()
R = symbols('R0:5', real=True)
J = symbols('J0:5', real=True)
W = [x + I * y for x, y in zip(R, J)]
m = Matrix([1, I])
mb = m.conjugate()


def alt(a, b):
    return b - a


@lru_cache(None)
def C(a, b, c, d):
    """Use both spin blocks with no preassigned real-frame component."""
    ans = 0
    for inds in product(range(4), repeat=4):
        scale = 1
        for i, j in zip(inds, (a, b, c, d)):
            scale *= tetrad[i, j]
        if scale == 0:
            continue
        h, k = zip(*(bits[i] for i in inds))
        ep = alt(h[0], h[1])*alt(h[2], h[3])
        eq = alt(k[0], k[1])*alt(k[2], k[3])
        ans += 2*scale*(eq*W[sum(h)] + ep*W[sum(k)].conjugate())
    return expand(ans)


def screen(fun):
    return Matrix(2, 2, lambda i, j: fun(i + 2, j + 2))


def stf(a):
    return (a+a.T)/2 - a.trace()*diag(1, 1)/2


def correction(a, b):
    return pair(m, a, m)/2 * pair(mb, b, mb)/2


def spin_and_cut():
    for i, j in product(range(4), repeat=2):
        zero(sum(inverse[p, q]*C(p, i, q, j) for p, q in product(range(4), repeat=2)))
    for i, j, k, l in product(range(4), repeat=4):
        zero(C(i,j,k,l)+C(i,k,l,j)+C(i,l,j,k))
    zero(pair(m, screen(lambda i,j: C(i,N,j,N)), m) - 2*W[0])
    zero(pair(mb, screen(lambda i,j: C(i,L,j,L)), mb) - 2*W[4])
    zero(stf(screen(lambda i,j: C(j,L,N,i))))
    zero(C(N,L,N,L)-4*R[2])
    zero(C(X,Y,N,L)-2*J[2])
    n1, n2, n3, l1, l2, l3 = symbols('n1:4 l1:4', real=True)
    n = Matrix([[n1, n2], [n2, n3]])
    l = Matrix([[l1, l2], [l2, l3]])
    cutK = C(X,Y,X,Y)-(l1*n3+l3*n1)/2+n2*l2
    dh = (C(X,Y,N,L)-(l*n)[0,1]+(l*n)[1,0])/2
    zero(W[2]-correction(n,l)+cutK+n.trace()*l.trace()/4-I*dh)
    # Direct differentiation of P with the matrix Riccati equations.
    dn = -n*n-screen(lambda i,j: C(i,N,j,N))
    dl = -n*l+screen(lambda i,j: C(j,L,N,i))
    zero(pair(m,dn,m)/2+W[0]+n.trace()*pair(m,n,m)/2)
    zero(correction(dn,l)+correction(n,dl)+pair(mb,l,mb)*W[0]/2
         +n.trace()*correction(n,l)+correction(n,n*l))
    print("Weyl blocks, trace and cyclic identities, Gauss, normal curl and Sachs correction passed")


def conformal_components():
    # In the optical conformal gauge S(N,.)=0.
    o, t1, t2, t3, s1, s2, mu = symbols('o t1:4 s1:3 mu', real=True)
    S = Matrix([[0,0,0,0],[0,mu,s1,s2],[0,s1,t1,t2],[0,s2,t2,t3]])

    def riem(i,j,k,l):
        return (o*C(i,j,k,l)+eta[i,k]*S[j,l]+eta[j,l]*S[i,k]
                -eta[i,l]*S[j,k]-eta[j,k]*S[i,l])
    T = S[2:,2:]
    s = S[2:,L]
    zero(screen(lambda i,j: riem(j,L,N,i)-o*C(j,L,N,i))-2*T)
    for i in (X,Y):
        zero(riem(i,L,N,L)-o*C(i,L,N,L)-2*S[i,L])
    for i,j,k in product((X,Y),repeat=3):
        zero(riem(k,L,i,j)-o*C(k,L,i,j)-eta[k,i]*S[L,j]+eta[k,j]*S[L,i])
    for i,j in product((X,Y),repeat=2):
        for k in (X,Y,L):
            zero(riem(j,i,N,k)-o*C(j,i,N,k))
    NS = Matrix(4,4,lambda i,j:C(N,j,N,i)/2)+2*o*S*inverse*S
    dT = NS[2:,2:]
    zero(dT.trace()-2*o*(T*T).trace())
    zero(NS[L,L]-C(N,L,N,L)/2-2*o*(s.T*s)[0])
    Q = pair(m,T,m)
    zero(pair(m,dT,m)-W[0]-2*o*T.trace()*Q)
    l = Matrix(2,2,symbols('l0:4'))
    dl = screen(lambda i,j: riem(j,L,N,i))+2*o*T*l
    zero(stf(dl)-2*stf(T)-2*o*stf(T*l))
    c = pair(mb,l,mb)/2
    nc = pair(mb,dl,mb)/2
    np = -nc*Q-c*pair(m,dT,m)
    zero(np+nc*Q+2*o*c*T.trace()*Q+c*W[0])
    print("Optical Cotton projections, conformal curvature transport and (S4) passed")


def front_equations():
    theta, k, o, mu = symbols('theta k o mu')
    a, b = symbols('a b')
    lh = Matrix([[a,b],[b,-a]])
    l = theta*diag(1,1)/2+lh
    norm_sq = (lh*lh).trace()

    def vec(s):
        return Matrix(symbols(s+'1:3'))
    h, dt, dk, dmu, dn, curv = map(vec,('h','g','k','m','t','c'))
    # The angular differential of the squared shear is an arbitrary covector.
    Lt = k*theta-theta**2/2-norm_sq
    Ldt = theta*dk+(k-theta)*dt-dn-l*dt
    Lh = -dk-2*l*h-curv/2
    H = dt+theta*h
    zero(Ldt+Lt*h+theta*Lh - ((k-theta)*H-l*H-dn-theta*lh*h-norm_sq*h-theta*curv/2))
    A = 2+o*theta
    Lt = -A*mu-theta**2/2-norm_sq
    Ldt = -A*dmu-(o*mu+theta)*dt-dn-l*dt
    Ls = dmu-2*l*h+curv/2
    j = dt+A*h
    zero(Ldt+(-theta+o*Lt)*h+A*Ls
         -(-(o*mu+theta)*j-l*j-dn-A*lh*h-o*norm_sq*h+A*curv/2))
    print("Physical (G6) and compactified (6) derivative cancellations passed")


def currents():
    u, v = symbols('u v')
    density = symbols('d0:5')
    weights = [u**2,2*u**2+v**2,u**2+2*v**2,v**2]
    total = 0
    for h, k in enumerate(weights):
        # The two Bianchi rows give radial terms −(h+1)/r and (4−h)/r.
        # The frame expansions are ±2/r.
        radial = ((2-2*(h+1))*density[h]+(2*(4-h)-2)*density[h+1])/(v-u)
        total += k*radial+diff(k,v)*density[h]+diff(k,u)*density[h+1]
    zero(total)
    x, y, z, t = symbols('x y z t',real=True)
    ab = (x-I*y)*(z+I*t)
    # Real screen coefficients of −2 Re(conj(A) B m).
    row = Matrix([z*z+t*t,x*x+y*y,-2*ab.as_real_imag()[0],2*ab.as_real_imag()[1]])
    zero(pair(row,eta,row))
    print("Flat conformal current cancellation and causal row identity passed")


def concentrating_plane_waves():
    # Scaled layer t=u/δ. The t-domain stays fixed at small widths.
    def bump(t):
        return exp(-1/(1-t*t)) if abs(t)<1 else 0.0
    area = quad(bump,-1,1,epsabs=1.e-13,epsrel=1.e-13)[0]

    def density(t):
        return bump(t)/area
    shape = quad(lambda t: abs(t)**(4/3)*density(t)**2,-1,1,epsabs=1.e-13)[0]
    a = 0.3
    print("GC-019    layer half-width     change in B_m    weighted norm squared     W0 integral")
    for k in (4,7,10,13,16):
        delta = 2.0**(-k)

        def rhs(s,Z):
            # t=s³ removes the nondifferentiability of the second derivative
            # of |t|^(4/3) at zero. Integrate the descaled norm in the last slot.
            F,U,G,V,_,_=Z
            q=a*density(s**3)
            return [3*s*s*w for w in (delta*U,q*F,delta*V,-q*G,-q,s**4*q*q)]
        sol=solve_ivp(rhs,(-1,1),(1.,0.,1.,0.,0.,0.),rtol=1.e-12,atol=1.e-14,
                      method='DOP853',max_step=1/64)
        assert sol.success
        F,U,G,V,mass,scaled_cost=sol.y[:,-1]
        cost=delta**(1/3)*scaled_cost
        jump=(U/F-V/G)/2
        assert min(F,G)>0.9 and abs(mass+a)<2.e-10
        assert abs(jump-a)<delta
        assert abs(cost/delta**(1/3)-a*a*shape)<2.e-10
        print(f"          {delta:16.8f}    {jump:16.10f}       {cost:16.10f}     {mass:10.6f}")


if __name__ == "__main__":
    spin_and_cut()
    conformal_components()
    front_equations()
    currents()
    concentrating_plane_waves()
