/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoPolynomialCertificate
/-! # The finite Cartan polynomial in bidegree two, two

The variables 0--14 are the triangle values a[0,i,j], with 1 ≤ i < j ≤ 6 in
lexicographic order; variables 15--29 are the corresponding values for b.
Each other triangle is replaced by the sum of its three triangles incident to 0.
The first nine terms are the cup-two square of a cup b, the next six are the
three Cartan products, and the last seven are the coboundary of the single
quartic primitive a[0,2,3] a[0,1,2] b[3,4,5] b[2,3,5].

The primitive is from Medina-Mardones, *An effective proof of the Cartan formula:
the even prime*, arXiv:1907.12113v3, Appendix A, Example 20. This file checks only
the finite polynomial identity; its use for original cochains is established separately.
-/
public section
namespace Smoothability
local infixl:65 " +ₚ " => ModTwoPolynomialExpr.add
local infixl:70 " *ₚ " => ModTwoPolynomialExpr.mul
@[expose] def cartanTwoTwoPolynomial : ModTwoPolynomialExpr (Fin 30) :=
  let v : Fin 30 → ModTwoPolynomialExpr (Fin 30) := .var
  v 0 *ₚ (v 9 +ₚ v 6 +ₚ v 5) *ₚ (v 29 +ₚ v 23 +ₚ v 22) *ₚ
    (v 29 +ₚ v 28 +ₚ v 27) +ₚ
  v 0 *ₚ (v 9 +ₚ v 6 +ₚ v 5) *ₚ (v 27 +ₚ v 22 +ₚ v 21) *ₚ
    (v 29 +ₚ v 28 +ₚ v 27) +ₚ
  v 0 *ₚ (v 9 +ₚ v 6 +ₚ v 5) *ₚ (v 24 +ₚ v 21 +ₚ v 20) *ₚ
    (v 29 +ₚ v 28 +ₚ v 27) +ₚ
  v 2 *ₚ (v 5 +ₚ v 1 +ₚ v 0) *ₚ (v 29 +ₚ v 28 +ₚ v 27) *ₚ
    (v 28 +ₚ v 26 +ₚ v 24) +ₚ
  v 1 *ₚ (v 5 +ₚ v 1 +ₚ v 0) *ₚ (v 27 +ₚ v 25 +ₚ v 24) *ₚ
    (v 29 +ₚ v 26 +ₚ v 25) +ₚ
  v 0 *ₚ (v 6 +ₚ v 2 +ₚ v 0) *ₚ (v 24 +ₚ v 21 +ₚ v 20) *ₚ
    (v 29 +ₚ v 28 +ₚ v 27) +ₚ
  v 9 *ₚ v 0 *ₚ (v 29 +ₚ v 28 +ₚ v 27) *ₚ
    (v 26 +ₚ v 23 +ₚ v 20) +ₚ
  v 5 *ₚ v 0 *ₚ (v 27 +ₚ v 25 +ₚ v 24) *ₚ
    (v 29 +ₚ v 23 +ₚ v 22) +ₚ
  v 0 *ₚ v 2 *ₚ (v 24 +ₚ v 21 +ₚ v 20) *ₚ
    (v 29 +ₚ v 28 +ₚ v 27) +ₚ
  v 0 *ₚ (v 9 +ₚ v 6 +ₚ v 5) *ₚ (v 29 +ₚ v 28 +ₚ v 27) *ₚ
    (v 29 +ₚ v 28 +ₚ v 27) +ₚ
  v 1 *ₚ (v 5 +ₚ v 1 +ₚ v 0) *ₚ (v 28 +ₚ v 26 +ₚ v 24) *ₚ
    (v 29 +ₚ v 28 +ₚ v 27) +ₚ
  v 1 *ₚ (v 5 +ₚ v 1 +ₚ v 0) *ₚ (v 29 +ₚ v 26 +ₚ v 25) *ₚ
    (v 27 +ₚ v 25 +ₚ v 24) +ₚ
  v 5 *ₚ v 0 *ₚ (v 28 +ₚ v 26 +ₚ v 24) *ₚ
    (v 29 +ₚ v 28 +ₚ v 27) +ₚ
  v 5 *ₚ v 0 *ₚ (v 29 +ₚ v 26 +ₚ v 25) *ₚ
    (v 27 +ₚ v 25 +ₚ v 24) +ₚ
  v 0 *ₚ v 0 *ₚ (v 24 +ₚ v 21 +ₚ v 20) *ₚ
    (v 29 +ₚ v 28 +ₚ v 27) +ₚ
  (v 9 +ₚ v 2 +ₚ v 1) *ₚ (v 5 +ₚ v 1 +ₚ v 0) *ₚ (v 29 +ₚ v 28 +ₚ v 27) *ₚ
    (v 28 +ₚ v 26 +ₚ v 24) +ₚ
  v 9 *ₚ v 5 *ₚ (v 29 +ₚ v 28 +ₚ v 27) *ₚ
    (v 28 +ₚ v 26 +ₚ v 24) +ₚ
  v 9 *ₚ v 1 *ₚ (v 29 +ₚ v 28 +ₚ v 27) *ₚ
    (v 28 +ₚ v 26 +ₚ v 24) +ₚ
  v 6 *ₚ v 0 *ₚ (v 29 +ₚ v 28 +ₚ v 27) *ₚ
    (v 28 +ₚ v 23 +ₚ v 21) +ₚ
  v 5 *ₚ v 0 *ₚ (v 29 +ₚ v 26 +ₚ v 25) *ₚ
    (v 26 +ₚ v 23 +ₚ v 20) +ₚ
  v 5 *ₚ v 0 *ₚ (v 28 +ₚ v 26 +ₚ v 24) *ₚ
    (v 26 +ₚ v 23 +ₚ v 20) +ₚ
  v 5 *ₚ v 0 *ₚ (v 27 +ₚ v 25 +ₚ v 24) *ₚ
    (v 25 +ₚ v 22 +ₚ v 20)
theorem cartanTwoTwoPolynomial_parity : faceParity cartanTwoTwoPolynomial.terms = ∅ := by
  decide +kernel
theorem cartanTwoTwoPolynomial_zero (v : Fin 30 → ZMod 2) :
    cartanTwoTwoPolynomial.eval v = 0 :=
  cartanTwoTwoPolynomial.eval_zero_of_parity cartanTwoTwoPolynomial_parity v
end Smoothability
