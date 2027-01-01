import DifferentialGeometry.Tensor.Exterior.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Module
import IndexTheory.Index.CurvatureTrace

/-!
# Cartan curvature and the first Pontryagin polynomial on actual forms

The connection convention is `∇ eⱼ = ∑ᵢ eᵢ ωⁱⱼ`, hence
`Ωⁱⱼ = dωⁱⱼ + ∑ₖ ωⁱₖ ∧ ωᵏⱼ`. All entries below are the upstream
bundled smooth differential forms, with its exterior product.

These are local constructions, usable on a frame domain; no global frame is
assumed. Identification with the metric connection, derivation of curvature
covariance from changing connection frames, gluing, closedness and comparison
with the topological Pontryagin class are separate obligations. Pointwise
conjugation invariance of the polynomial itself is proved below, including
varying matrices. This file does not assert either global index theorem.
-/

namespace IndexTheory.Index

noncomputable section
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff BigOperators

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Cartan's second structural expression on a rank-four frame domain. -/
def cartanCurvature4 [BoundarylessManifold I M]
    (omega : Fin 4 → Fin 4 → DifferentialForm I M 1)
    (i j : Fin 4) : DifferentialForm I M 2 :=
  exteriorDerivative (omega i j) + ∑ k, wedge (omega i k) (omega k j)

/-- The trace of the exterior square of a matrix of actual curvature two-forms. -/
def traceWedgeSquare4 (Ω : Fin 4 → Fin 4 → DifferentialForm I M 2) :
    DifferentialForm I M 4 :=
  ∑ i, ∑ j, wedge (Ω i j) (Ω j i)

/-- The Chern--Weil polynomial, not a definition of a topological class. -/
def pontryaginForm4 (Ω : Fin 4 → Fin 4 → DifferentialForm I M 2) :
    DifferentialForm I M 4 :=
  (-(1 / (8 * Real.pi ^ 2))) • traceWedgeSquare4 Ω

/-- The six upper-triangular terms in the oriented orthonormal frame formula. -/
def upperWedgeSquares4 (Ω : Fin 4 → Fin 4 → DifferentialForm I M 2) :
    DifferentialForm I M 4 :=
  wedge (Ω 0 1) (Ω 0 1) + wedge (Ω 0 2) (Ω 0 2) +
  wedge (Ω 0 3) (Ω 0 3) + wedge (Ω 1 2) (Ω 1 2) +
  wedge (Ω 1 3) (Ω 1 3) + wedge (Ω 2 3) (Ω 2 3)

/-- The existing wedge product packaged as a bilinear map on two-forms. -/
def twoFormWedgeBilinear : DifferentialForm I M 2 →ₗ[ℝ]
    DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 4 where
  toFun α :=
    { toFun := wedge α
      map_add' := wedge_add α
      map_smul' := fun c β => wedge_smul c α β }
  map_add' α β := by
    ext γ : 1
    exact add_wedge α β γ
  map_smul' c α := by
    ext β : 1
    exact smul_wedge c α β

/-- Algebraic frame invariance on the actual smooth forms for constant matrices.
The pointwise bilinear identity also allows varying matrices; obtaining the
curvature transformation law from connection forms remains a separate step. -/
theorem traceWedgeSquare4_conjugate
    (P Q : Matrix (Fin 4) (Fin 4) ℝ) (hPQ : P * Q = 1)
    (Ω : Fin 4 → Fin 4 → DifferentialForm I M 2) :
    traceWedgeSquare4 (scalarMatrixLeft Q (scalarMatrixRight Ω P)) =
      traceWedgeSquare4 Ω :=
  bilinearMatrixTrace_conjugate twoFormWedgeBilinear P Q hPQ Ω

theorem pontryaginForm4_conjugate
    (P Q : Matrix (Fin 4) (Fin 4) ℝ) (hPQ : P * Q = 1)
    (Ω : Fin 4 → Fin 4 → DifferentialForm I M 2) :
    pontryaginForm4 (scalarMatrixLeft Q (scalarMatrixRight Ω P)) =
      pontryaginForm4 Ω := by
  exact congrArg (fun α : DifferentialForm I M 4 => (-(1 / (8 * Real.pi ^ 2))) • α)
    (traceWedgeSquare4_conjugate P Q hPQ Ω)

private def alternatingWedgeBilinear {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ]
      (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] (V [⋀^Fin 4]→L[ℝ] ℝ) where
  toFun α :=
    { toFun := fun β => ContinuousAlternatingMap.wedgeProduct α β
        (ContinuousLinearMap.mul ℝ ℝ)
      map_add' := fun β γ => ContinuousAlternatingMap.wedge_add α β γ _
      map_smul' := fun c β => ContinuousAlternatingMap.wedge_smul c α β _ }
  map_add' α β := by
    ext γ : 1
    exact ContinuousAlternatingMap.add_wedge α β γ _
  map_smul' c α := by
    ext β : 1
    exact ContinuousAlternatingMap.smul_wedge c α β _

private def formEvaluation {k : ℕ} (x : M) : DifferentialForm I M k →ₗ[ℝ]
    ((TangentSpace I x) [⋀^Fin k]→L[ℝ] ℝ) where
  toFun α := α x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem traceWedgeSquare4_apply
    (Ω : Fin 4 → Fin 4 → DifferentialForm I M 2) (x : M) :
    traceWedgeSquare4 Ω x = bilinearMatrixTrace alternatingWedgeBilinear
      (fun i j => Ω i j x) (fun i j => Ω i j x) := by
  change formEvaluation x (∑ i, ∑ j, wedge (Ω i j) (Ω j i)) = _
  simp only [map_sum]
  rfl

/-- The first Pontryagin polynomial agrees under pointwise curvature conjugation,
including varying transition matrices. Smoothness is carried by the input forms;
no derivatives of the transition are needed for this algebraic step. -/
theorem pontryaginForm4_eq_of_pointwise_conjugate
    (Ω Ξ : Fin 4 → Fin 4 → DifferentialForm I M 2)
    (P Q : M → Matrix (Fin 4) (Fin 4) ℝ)
    (hPQ : ∀ x, P x * Q x = 1)
    (htrans : ∀ x, (fun i j => Ξ i j x) =
      scalarMatrixLeft (Q x) (scalarMatrixRight (fun i j => Ω i j x) (P x))) :
    pontryaginForm4 Ξ = pontryaginForm4 Ω := by
  have ht : traceWedgeSquare4 Ξ = traceWedgeSquare4 Ω := by
    apply ContMDiffSection.ext
    intro x
    rw [traceWedgeSquare4_apply, traceWedgeSquare4_apply, htrans x]
    exact bilinearMatrixTrace_conjugate alternatingWedgeBilinear (P x) (Q x) (hPQ x) _
  exact congrArg (fun α : DifferentialForm I M 4 => (-(1 / (8 * Real.pi ^ 2))) • α) ht

private theorem wedge_neg_right {k l : ℕ}
    (α : DifferentialForm I M k) (β : DifferentialForm I M l) :
    wedge α (-β) = -wedge α β := by
  simpa only [neg_one_smul] using wedge_smul (-1 : ℝ) α β

private theorem wedge_neg_left {k l : ℕ}
    (α : DifferentialForm I M k) (β : DifferentialForm I M l) :
    wedge (-α) β = -wedge α β := by
  simpa only [neg_one_smul] using smul_wedge (-1 : ℝ) α β

private theorem wedge_zero_left {k l : ℕ} (β : DifferentialForm I M l) :
    wedge (0 : DifferentialForm I M k) β = 0 := by
  simpa using smul_wedge (0 : ℝ) (0 : DifferentialForm I M k) β

private theorem oneForm_wedge_swap (α β : DifferentialForm I M 1) :
    wedge α β = -wedge β α := by
  have hreindex : Fin.finAddCongr (m := 1) (n := 1) = Equiv.refl (Fin 2) := by
    ext i
    rfl
  simpa only [hreindex, reindex_refl, one_mul, pow_one, neg_one_smul] using wedge_comm α β

/-- Skew connection one-forms produce skew curvature two-forms by Cartan's formula. -/
theorem cartanCurvature4_skew [BoundarylessManifold I M]
    (omega : Fin 4 → Fin 4 → DifferentialForm I M 1)
    (hskew : ∀ i j, omega j i = -omega i j) (i j : Fin 4) :
    cartanCurvature4 omega j i = -cartanCurvature4 omega i j := by
  have hd : exteriorDerivative (omega j i) = -exteriorDerivative (omega i j) := by
    rw [hskew i j]
    simpa only [neg_one_smul] using exteriorDerivative_smul (-1 : ℝ) (omega i j)
  have hw (k : Fin 4) : wedge (omega j k) (omega k i) =
      -wedge (omega i k) (omega k j) := by
    rw [hskew k j, hskew i k, wedge_neg_left, wedge_neg_right, neg_neg]
    exact oneForm_wedge_swap _ _
  simp only [cartanCurvature4, hd, hw, Finset.sum_neg_distrib, neg_add_rev]
  abel

/-- Skew symmetry accounts for both the minus sign and the factor two.
No curvature-to-Weyl or tensor-norm identification is hidden in this lemma. -/
theorem traceWedgeSquare4_of_skew
    (Ω : Fin 4 → Fin 4 → DifferentialForm I M 2)
    (hskew : ∀ i j, Ω j i = -Ω i j) :
    traceWedgeSquare4 Ω = (-2 : ℝ) • upperWedgeSquares4 Ω := by
  have hdiag (i : Fin 4) : Ω i i = 0 := by
    have h := hskew i i
    have htwo : (2 : ℝ) • Ω i i = 0 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
      exact eq_neg_iff_add_eq_zero.mp h
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  simp only [traceWedgeSquare4, Fin.sum_univ_four, upperWedgeSquares4]
  simp only [hdiag, hskew 0 1, hskew 0 2, hskew 0 3,
    hskew 1 2, hskew 1 3, hskew 2 3, wedge_zero_left,
    wedge_neg_right, wedge_neg_left]
  module

/-- The standard `1/(4π²)` upper-triangular normalization for a metric connection. -/
theorem pontryaginForm4_of_skew
    (Ω : Fin 4 → Fin 4 → DifferentialForm I M 2)
    (hskew : ∀ i j, Ω j i = -Ω i j) :
    pontryaginForm4 Ω = (1 / (4 * Real.pi ^ 2)) • upperWedgeSquares4 Ω := by
  rw [pontryaginForm4, traceWedgeSquare4_of_skew Ω hskew, smul_smul]
  congr 1
  field_simp
  ring

/-- The normalized polynomial applied to Cartan curvature of skew one-forms. -/
theorem pontryaginForm4_cartan_of_skew [BoundarylessManifold I M]
    (omega : Fin 4 → Fin 4 → DifferentialForm I M 1)
    (hskew : ∀ i j, omega j i = -omega i j) :
    pontryaginForm4 (cartanCurvature4 omega) =
      (1 / (4 * Real.pi ^ 2)) • upperWedgeSquares4 (cartanCurvature4 omega) :=
  pontryaginForm4_of_skew _ (cartanCurvature4_skew omega hskew)

end
end IndexTheory.Index
