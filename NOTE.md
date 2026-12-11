# Uniform proper Euler magic matrices at powers of three

Sanjit Singh Mehat · Independent Researcher

This note describes the argument and its formal verification.

For every integer k ≥ 2 there exists a proper integer Euler magic matrix of order 3^k. The Lean theorem supplies the full distinct-products hypothesis of the imported tensor reduction.

Let f_i be the nine entries of R(t)=quaternionRotation(t,1,2,3):
(t²-12, 4-6t, 6+4t, 4+6t, t²-6, 12-2t, 6-4t, 12+2t, t²+4).
The quaternion identity gives R R^T=(t²+14)² I. All entries are nonzero polynomials. The three monic quadratics have distinct constant terms; the six linear polynomials have distinct roots 2/3,-3/2,-2/3,6,3/2,-6. Thus no two entries are proportional over Q. Their squares are likewise pairwise nonproportional (compare degrees and roots, or use factorization in Q[t]).

Inductively let P be the finite set of positive products of selected entry squares, initially {1}, with the selection-to-product map injective. For each a,b in P and indices i,j, exclude roots of a f_i²-b f_j² unless (a,i)=(b,j). For i=j and a!=b this polynomial is nonzero; for i!=j it is nonzero by nonproportionality. Also exclude zeros of all f_i. Each excluded set is finite; their finite union cannot exhaust the integers. Choose a positive integer outside it. The new products are positive and injective, proving the induction for arbitrary k.

Explicit alternative: if B=max(P), choose t=1000 B+1. Each f_i has coefficient l1 norm <=14; hence each difference has coefficient l1 norm <=392 B. For any nonzero integer polynomial g with degree d>=1 and coefficient l1 norm <=392 B, at t>392 B the leading term has magnitude >=t^d and the sum of lower terms has magnitude <=392 B t^(d-1)<t^d. Nonzero constants never vanish. This bound also excludes zeros of f_i. Update B by multiplying by max_i f_i(t)^2. No enumeration of P is required. This is an existence construction, not an efficient small-entry construction.

Apply upstream exists_proper_eulerMagic_three_pow_of_distinctProducts to the resulting k factors with gamma_i=(t_i²+14)². The theorem constructs the required matrix. The imported reduction and the local separation proof together establish the universal statement.
