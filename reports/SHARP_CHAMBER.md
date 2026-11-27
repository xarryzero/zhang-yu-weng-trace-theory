# Quantitative fifth-order bound on a fixed spectral chamber

Let F have rows (7,-6,6), (6,9,2), and (-6,2,9). Then F^T F=121 I. Write Q=F/11 and B=Q diag(1,2,3) Q^T. Take A=diag(s,s+x,s+x+y), with s,x,y nonnegative. Let M be the trace sum over the 252 words with five A's and five B's divided by 252.

The exact inequality is

    M - tr((AB)^5) >= (4299809774490/181561972207) (lambda_max(A)-lambda_min(A))^5.

The displayed constant is the best uniform coefficient for this fixed B and ordering of A. Taking A=diag(0,x,x) gives equality for each x>0. Arbitrary nonzero scalar A also gives a zero gap and zero diameter. At A=diag(1,2,3), all six spectra entries are simple within their respective matrices. In the eigenbasis of A, the triangle product of the offdiagonal entries of 121 B is -155520; in the eigenbasis of B, the triangle product of F^T A F has the same value. Neither triangle can be made positive by diagonal phases. These statements define a continuous special family of the three-dimensional alternating-word problem.

## Computation and certificate

The integer matrix 121 B has rows (229,-30,96), (-30,210,54), (96,54,287). The first-letter recurrence S(m,n)=A S(m-1,n)+B S(m,n-1), with S(m,0)=A^m and S(0,n)=B^n, computes the exact scaled gap G. In the Lean file the symbol B designates the integer-scaled matrix, so the corresponding gap is the raw trace sum minus 252 times the alternating trace.

The polynomial G(s,x,y) has 18 positive terms. On subtracting 154793151881640*(x+y)^5 one obtains 17 positive terms. For verification, the coefficients of x^5,x^4y,x^3y^2,x^2y^3,xy^4,y^5 at s=0 before subtraction are

    154793151881640, 805597094700000, 1852106883979680,
    2016410456445120, 1067272711544520, 222321916970640.

All coefficients involving a positive power of s are positive in G. The residual vanishes at s=y=0. Divide the raw constant by 252*121^5 to recover the sharp constant for the normalized trace mean with B eigenvalues 1,2,3.

The sister files chamber_generator.py and Chamber.lean contain the full polynomial, recurrences, inequalities, and exact equality construction. replay_diameter.py independently enumerates all words on scalar, boundary, interior and rational tests. ChamberPSD.lean verifies the PSD input, exact integer spectral frame and the two signed triangles using the same explicit matrices.

The exact numerical constant is specific to this prescribed B. It does not claim global sharpness over other orientations or choices of B. The prior-art and verification reports should accompany any public use.
