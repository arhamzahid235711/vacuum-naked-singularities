"""Local tensor identities in UE-024 and MS-R7. These do not test existence,
regularity, limits, integral or causal arguments, or geometric uniqueness.
Run with python3 experiments/verify_marked_cut.py and SymPy.
"""

from itertools import product
from sympy import Matrix, LeviCivita, Poly, cancel, expand, eye, symbols, zeros


def zero(expression):
    for entry in list(expression) if isinstance(expression, Matrix) else [expression]:
        assert cancel(expand(entry)) == 0, entry


def stf(prefix):
    a, b, c, d, e = symbols(prefix + "0:5")
    return Matrix([[a, b, c], [b, d, e], [c, e, -a-d]])


def magnetic_moment():
    # R(i0,j0)=Eij, R(kl,j0)=eps_ikl Bij and the spatial block is -eps eps E.
    E, B = stf("E"), stf("B")
    mixed = E.row_join(B).col_join(B.row_join(-E))
    basis = [eye(4)[:, i] for i in range(4)]

    def pair(x, y):
        a, b = x[1:, :], y[1:, :]
        return (a*y[0]-b*x[0]).col_join(a.cross(b))

    # Rotate the azimuth into the x,z plane. Both STF matrices are arbitrary.
    z, x = symbols("z x")
    w = Matrix([x, 0, z])
    e = Matrix([0, 0, 1])
    p, J, L = -e+z*w, e.cross(w), Matrix([1, *w])
    val = pair(Matrix([0, *p]), L).dot(mixed*pair(Matrix([0, *J]), L))
    predicted = (-2*e.dot(E*J)+2*z*w.dot(E*J)+2*e.dot(B*e)
                 -4*z*e.dot(B*w)+(1+z*z)*w.dot(B*w))
    zero(Poly(expand(val-predicted), x).rem(Poly(x*x+z*z-1, x)).as_expr())

    sig = [-1, 1, 1, 1]
    ordered = list(product(range(4), repeat=2))
    bp = {(i, j): pair(basis[i], basis[j]) for i, j in ordered}
    R = {(i,j,k,l): bp[i,j].dot(mixed*bp[k,l])
         for (i,j), (k,l) in product(ordered, repeat=2)}
    inv1, inv2 = 0, 0
    for (i,j,k,l), value in R.items():
        dual = sum(LeviCivita(i,j,a,b)*sig[a]*sig[b]*R[a,b,k,l]
                   for (a,b) in ordered)/2
        raised = sig[i]*sig[j]*sig[k]*sig[l]*value
        inv1 += raised*value
        inv2 += raised*dual
    zero(inv1-8*(E*E-B*B).trace())
    zero(inv2**2-(16*(E*B).trace())**2)
    print("UE-024: magnetic moment and the two quadratic Weyl contractions agree.")

    # Infinitesimal Lorentz action on the six bivectors (i0), (23,31,12).
    def cross(a):
        return Matrix.hstack(*(a.cross(eye(3)[:,i]) for i in range(3)))

    w, d = [Matrix(symbols(name+"0:3")) for name in ("w", "d")]
    W, D = cross(w), cross(d)
    A = zeros(4)
    A[0,1:], A[1:,0], A[1:,1:] = d.T, d, W
    K = W.row_join(D).col_join((-D).row_join(W))
    for i,j in ordered:
        zero(pair(A*basis[i], basis[j])+pair(basis[i], A*basis[j])-K*bp[i,j])
    change = K.T*mixed+mixed*K
    X = E*W-W*E-B*D+D*B
    Y = B*W-W*B+E*D-D*E
    zero(change-X.row_join(Y).col_join(Y.row_join(-X)))
    print("MS-R7: bivector action is the commutator of E+iB with W+iD.")



def affine():
    # Affine gauge, order U,z,theta1,theta2. F=g^{zz}.
    a, b, c, p, q, F = symbols("a b c p q F")
    G = Matrix([[a,b],[b,c]])
    P = Matrix([p,q])
    G4 = zeros(4)
    G4[0,0] = P.dot(G*P)-4*F
    G4[0,1] = G4[1,0] = -2
    G4[2:,0] = G*P
    G4[0,2:] = (G*P).T
    G4[2:,2:] = G
    inv = zeros(4)
    inv[1,1] = F
    inv[1,0] = inv[0,1] = -eye(1)[0]/2
    inv[2:,1], inv[1,2:] = P/2, P.T/2
    inv[2:,2:] = G.inv()
    zero(inv*G4-eye(4))
    N, D = Matrix([0,1,0,0]), Matrix([1,-F,-p,-q])
    zero(D.dot(G4*D))
    zero(N.dot(G4*D)+2)

    # g_{z*} is constant so Gamma^m_{zi}=(g^{-1}g')^m_i/2.
    da, db, dc, dp, dq, dF = symbols("da db dc dp dq dF")
    derivative = sum((G4.diff(x)*dx for x, dx in
                      zip([a,b,c,p,q,F], [da,db,dc,dp,dq,dF])), zeros(4))
    gamma = inv*derivative/2
    torsion = -G*Matrix([dp, dq])/4
    zero(gamma[1,2:].T-torsion)
    zero(gamma[1,0]-dF-P.dot(torsion))
    zero(gamma[2:,0]-G.inv()*derivative[2:,0]/2)
    zero(gamma[2:,2:]-G.inv()*derivative[2:,2:]/2)
    zero(gamma[0,:])
    zero(gamma[:,1])

    # Eikonal graph and its pullback in the new angular and null coordinates.
    u, r, s, j = symbols("u r s j")
    d = Matrix([r,s])
    normal = Matrix([-u,1,-r,-s])
    zero(normal.dot(inv*normal)-(F+u-P.dot(d)+d.dot(G.inv()*d)))
    J = eye(4)
    J[1,:] = Matrix([[u,j,r,s]])
    pull = (J.T*G4*J).subs(u,-F+P.dot(d)-d.dot(G.inv()*d))
    shift = -P+2*G.inv()*d
    zero(pull[2:,0]+G*shift)
    zero(pull[0,0]-shift.dot(G*shift))
    zero(pull[0,1]+2*j)
    print("MS-R7: affine inverse, torsion, connection row, graph signs, lapse and shift agree.")


if __name__ == "__main__":
    magnetic_moment()
    affine()

