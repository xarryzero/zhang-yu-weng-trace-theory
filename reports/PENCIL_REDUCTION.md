# Cubic-pencil reduction for the alternating comparison

## Exact statement (analytic proof)

Let A and B be complex Hermitian positive semidefinite matrices of order three. There exist two **real symmetric positive semidefinite** realizations (D,B_-) and (D,B_+) of the same ternary characteristic polynomial

    det(zI - xA - yB)

such that, simultaneously for every integer n >= 2,

    tr((D B_-)^n) <= tr((AB)^n) <= tr((D B_+)^n).

The outer values are attained and are sharp over all Hermitian PSD realizations of the given polynomial. For simple spectrum of A they are found by solving one cubic in one bounded real variable. The symmetrized trace with any prescribed degrees (n,m) is invariant on this family. In particular it suffices to establish the equal-degree alternating comparison on real symmetric PSD pairs in dimension three. This reduction alone leaves the sign of the general (5,5) gap open.

## 1. The feasible line and its endpoints

Use the spectral theorem to put D=A=diag(a1,a2,a3) with a1<a2<a3. Put b_i=B_ii and s=(|B23|^2,|B31|^2,|B12|^2). Denote the three complementary index pairs to i by {j,k}; write r_i=a_j a_k. The part of the determinant linear in y is

    -y sum_i b_i (z-xa_j)(z-xa_k).

Evaluation at z=xa_i and x=1 determines each b_i. The part quadratic in y is

    y^2 sum_i (b_j b_k - s_i)(z-xa_i).

Thus the pencil fixes sum_i s_i and sum_i a_i s_i, and the entire affine line of solutions is s(t)=s(0)+t v with

    v = (a3-a2, -(a3-a1), a2-a1).

Let d_B=det B and put L(t)=d_B-b1 b2 b3+sum_i b_i s_i(t). Expansion of det B gives 2 Re(B12 B23 B31)=L(t). The necessary and sufficient conditions for realization by a Hermitian B are

    s_i(t)>=0,     F(t)=4 s1(t)s2(t)s3(t) - L(t)^2 >= 0.

Indeed if the product is positive choose the phase of one entry to obtain the indicated cosine. When it vanishes the inequality forces L=0, and nonnegative real square roots realize the entries. Every constructed B has the same characteristic polynomial as the starting B (put x=0), so its eigenvalues are nonnegative, including at the boundary. Conditions s_i>=0 give a bounded closed interval because v has both signs. The nonempty feasible set is closed and therefore has a least and a greatest point. Each extremal point has F=0. If F were positive all three moduli would be positive and continuity would allow both perturbation directions. At F=0 all the offdiagonal entries can be chosen real, with the sign of one square root giving the required sign of L.

The eigenvalues of the matrix product AB are nonnegative, including for singular factors, since det(zI-AB)=det(zI-A^(1/2) B A^(1/2)) by Sylvester's identity. Write (S,u,d) for the elementary symmetric functions of its three eigenvalues. Then

    S = sum_i a_i b_i,     d = (det A)(det B),
    u(t) = sum_i r_i (b_j b_k - s_i(t))
         = u(0) - t (a2-a1)(a3-a1)(a3-a2).

The formula for u is the sum of its principal 2-by-2 minors and does not require inversion. In particular u is largest at the least feasible t, and smallest at the greatest t.

If A has a repeated eigenvalue one may diagonalize the compression of B to that eigenspace. The two remaining offdiagonals, joining a common vertex, can be made real by diagonal phases. To see that all realizations have identical alternating traces in this degenerate case, write A=a I+cP where P is a rank-one spectral projection (the scalar case is immediate). The pencil fixes the characteristic polynomial of B and fixes det(T) restricted to the two-dimensional complementary space via the coefficient of the rank-one perturbation cxP, with T=(z-ax)I-yB. In the canonical basis, the pencil therefore fixes the trace and determinant of the complementary compression and the diagonal entry of B in P. Equivalently tr AB and det AB are fixed, while e2(AB)=ab e2(B)+(a^2-ab) det(B|_{P-perp}) when A=diag(a,a,b). Hence all product characteristic polynomials are the same.

## 2. Simultaneous monotonicity

Take two feasible realizations with middle elementary coefficients u <= w. Define

    D_w(T)=1-S T+w T^2-d T^3 = product_i (1-lambda_i(w) T),
    H_w(T)=1/D_w(T),    delta=w-u.

Every coefficient of H_w is nonnegative because the three lambda_i are nonnegative. Since D_u=D_w-delta*T^2, the formal power series logarithm at constant term one gives

    tr[(AB)_u^n] - tr[(AB)_w^n]
       = n sum_{j=1}^{floor(n/2)} delta^j/j [T^(n-2j)] H_w(T)^j.

The right side is nonnegative. If delta>0, then S>0, and the j=1 term is positive for every n>=2. The same endpoint therefore maximizes all powers, even if the feasible set is described only by a polynomial inequality. Equal pencil determinants give equal trace powers of xA+yB and hence equal coefficients and equal symmetrized trace averages.

For n=5 this reduces to the polynomial identity

    P5(S,u,d)=S^5-5 S^3 u+5 S u^2+5 S^2 d-5u d,
    P5(S,u,d)-P5(S,w,d)=5(w-u)[S(S^2-u-w)+d].

The PSD eigenvalue condition gives 3w<=S^2. For u<w the bracket is positive.

### A finite-difference proof checked in Lean

For the two spectral triples (a,b,c) and (x,y,z) with equal sum and product, write u=e2(a,b,c), w=e2(x,y,z), and define f_n=a^n+b^n+c^n-x^n-y^n-z^n. Write E for the forward shift. The cubic recurrence of each triple gives

    (E-c)(E-b)(E-a) f_n = (w-u)(x^(n+1)+y^(n+1)+z^(n+1)).

The initial values of f, (E-a)f, and (E-b)(E-a)f are 0,0,2(w-u). Propagating nonnegativity in reverse order through the three first-order recurrences proves the comparison. If w>u, at least one of x,y,z is positive (otherwise w=0 and u>=0). The forcing is then strictly positive at every index. The same inductions give strict ordering at every n>=2. This proof includes zero roots and coincident roots. Its full real-scalar statement, weak and strict, was checked in CubicMoments.lean.

## 3. Exact witness

Take A=diag(0,16,25) and

    B0 = [5 0 5; 0 5 0; 5 0 5],       B1 = [5 4 0; 4 5 3; 0 3 5].

Both have eigenvalues 0,5,10. Their common characteristic pencil is

    (z-16x-5y)((z-5y)(z-25x-5y)-25y^2).

The entire fiber has s=(9t,25(1-t),16t), 0<=t<=1, L(t)=0. An explicit Hermitian offdiagonal triple is B12=4sqrt(t), B23=3sqrt(t), B31=5i sqrt(1-t), with all three diagonal entries equal to 5. At the first endpoint this representative is conjugate to B0 by a diagonal unitary. The product invariants are S=205, d=0 and u(t)=10000-3600t. The fifth alternating moment increases strictly from 33794378125 to 128350628125 along this fiber. The symmetrized fifth mean remains 7065115834375/42. Both endpoint gaps are positive. The example separates access to all pencil moments from access to the alternating moment, quantitatively on one fiber. It does not falsify the refined comparison.

The Python verifier evaluates the cubic polynomial identity on a 4-by-4-by-4 grid (a polynomial of separate degree at most three is determined there), and sums all 252 words explicitly with integer arithmetic.

## 4. Prior-art boundary

Papri Dey, *Definite determinantal representations via orthostochastic matrices*, arXiv:1708.09559, Section 2.3, in particular equations (9)-(10), pp. 11-13 of the preprint, gives a one-parameter description of complex cubic-pencil realizations and distinguishes the real locus by equality in the unistochastic inequality. Example 2.16 exhibits more than one distinct real realization. The existence and parameterization of this locus, or the mere existence of non-equivalent examples, belongs to the prior literature. See also Helton-Vinnikov, and Plaumann-Sturmfels-Vinzant, arXiv:1011.6057. The logarithmic ratio above uses the classical generating functions of symmetric polynomials. The application selecting one real realization for **all alternating lower comparisons simultaneously**, and the numerical extremal witness, are the candidate contribution. They follow by combining explicit cubic-pencil and symmetric-function calculations, so the present search does not establish priority or a resolution of the public question.

Primary sources: https://arxiv.org/pdf/1708.09559 ; https://arxiv.org/abs/1011.6057 ; https://arxiv.org/abs/2611.00129 ; https://arxiv.org/abs/2603.19927 ; https://arxiv.org/abs/2310.03227 .

