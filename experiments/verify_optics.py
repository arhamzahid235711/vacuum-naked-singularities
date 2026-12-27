"""Symbolic checks of GF-025/026 using the covariant divergence in normal coordinates.

This does not use the divergence rewrite (25.4) or commutator formula (25.1).
The two frame elements are the standard orthonormal basis of STF in a normal
frame. For the global construction, the residual frame-connection sum is
zero by rotation invariance, as proved in GF-026.
"""

from sympy import Matrix, Rational, diff, eye, integrate, simplify, sqrt, symbols, zeros

a, b, c, s = symbols("a b c s", real=True)
da = Matrix(symbols("a1 a2"))
db = Matrix(symbols("b1 b2"))
dc = Matrix(symbols("c1 c2"))
dtheta = Matrix(symbols("t1 t2"))
J = Matrix([[0, -1], [1, 0]])
T = Matrix([[1, 0], [0, -1]])/sqrt(2)
h = diff(s**4*(1-s)**4, s, 2)
energy = integrate(diff(h,s)**2, (s, 0, 1))
assert integrate(h, (s,0,1)) == integrate(h*s, (s,0,1)) == 0
assert integrate(diff(h,s), (s,0,1)) == integrate(s*diff(h,s), (s,0,1)) == 0
assert integrate(h*diff(h,s,2), (s,0,1)) == -energy
assert integrate(h*diff(h,s), (s,0,1)) == 0
assert integrate(diff(h,s)*diff(h,s,2), (s,0,1)) == 0
assert integrate(s*diff(h,s)**2, (s,0,1)) == energy/2
assert integrate(s*diff(h,s)*diff(h,s,2), (s,0,1)) == -energy/2

def connection(deriv, k, i, j):
    # First variation for q-normal coordinates
    return (deriv[i][j,k]+deriv[j][i,k]-deriv[k][i,j])/2

def bilinear(X, dX, Y, dY):
    # Negative of first variation with respect to X of div_c Y
    # using the first derivative of the inverse metric and both connections.
    result = zeros(2,1)
    for A in range(2):
        for i in range(2):
            for k in range(2):
                result[A] += X[i,k]*dY[i][k,A]
                result[A] += connection(dX, k, i, i)*Y[k,A]
                result[A] += connection(dX, k, i, A)*Y[i,k]
    return result

# ∫∇(K^2)' ds=0 for compact profiles, and ∫hh''=-∫(h')^2.
Q = zeros(2,1)
for basis in (T, J*T):
    X = a*basis
    Y = b*J*basis+c*basis
    dX = [da[i]*basis+dtheta[i]*J*X for i in range(2)]
    dY = [db[i]*J*basis+dc[i]*basis+dtheta[i]*J*Y for i in range(2)]
    Q += (bilinear(X,dX,Y,dY)-bilinear(Y,dY,X,dX))/2

expected = J*(a*db+b*da)+a*b*dtheta+(c*da-a*dc)/2
assert simplify(Q-expected) == zeros(2,1), simplify(Q-expected)

# Weighted energy and steering controllers
u, v, x, y, n, z, dz = symbols("u v x y n z dz", positive=True)
assert simplify(Matrix([[1,1],[x-1,y-1]]).det()-(y-x)) == 0
assert simplify(sum(e*dz/(2*n) for e in (-1,1))) == 0
assert simplify(sum(e*z/(2*n)*e*n for e in (-1,1))-z) == 0

# First-order target area radius, torsion source, and the second-order
# surviving product from ρ², plus the cancellation from division by r(1)².
eps, R, L, L2, dR, divL, divL2, dB, W = symbols("eps R L L2 dR divL divL2 dB W")
num = (1+2*eps*R)*eps*dB + eps*divL/2 + eps**2*(divL2/2 + R*divL + dR*L)
den = 1+2*eps*R+eps**2*(R**2-2*W)
assert simplify(diff(num/den,eps).subs(eps,0)-(dB+divL/2)) == 0
assert simplify(diff(num/den,eps,2).subs(eps,0)/2-(divL2/2+dR*L)) == 0

print("Passed moment, normal-coordinate torsion, control and gauge checks.")

