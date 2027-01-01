/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.HarmonicStrain
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.CorrectionDecay

/-! # Numerical hypotheses yielding all of Law's approximate-rotation estimates

The source term is the drift connection Laplacian of the given lift. Its first
derivative is taken after lowering the vector index by the same metric.
-/

noncomputable section
open Bundle Set Filter Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Integral.DivergenceTheorem BryantLaw

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop

/-- The Lie derivative of a difference is the difference of its two actual
deformation tensors. -/
theorem vectorStrainField_subtraction (U S : Vec) (x : M) :
    vectorStrainField g (U + (-1 : ℝ) • S) x =
      vectorStrainField g U x - vectorStrainField g S x := by
  apply tensor0SSpace_ext 2 x
  intro v
  have hv : v = vec2 (I := I₄) (v 0) (v 1) := by funext i; fin_cases i <;> rfl
  rw [hv, Tensor0SSpace.sub_apply, vectorStrainField_realizes, vectorStrainField_realizes,
    vectorStrainField_realizes, lieDerivMetric_add_vectorField, lieDerivMetric_smul_vectorField]
  ring

variable [SigmaCompactSpace M]

/-- The harmonic field and its genuine strain satisfy the exponents in
Law v4, Proposition 3.1, given the indicated quantitative bounds on the
transported rotation. All solution and derivative estimates are internal. -/
theorem NormalEndChart.law_rotation_of_forcing_bounds (C : NormalEndChart g f)
    (h : NormalizedSmoothSoliton g f) (hc : C.ScaledCurvatureEstimates)
    (K : Euc 4 →L[ℝ] Euc 4) (U : Vec) (hU : ∀ᶠ x in L∞, C.chartField U x = K x)
    {t e B D J : ℝ} (he : 0 < e) (hB : 0 ≤ B) (hD : 0 ≤ D) (hJ : 0 ≤ J)
    (hq : ∀ x, t ≤ f x → let q := weightedVectorLaplacian g (-f) U x
      √(g.inner x q q) ≤ B * (f x) ^ (-e - 1))
    (hd : ∀ x, t ≤ f x → let Q := weightedVectorLaplacianSection g (-f) U
      √(tensorSquare g (metricNabla0S g (metricDualOneForm g Q)) x) ≤ D / (f x * √(f x)))
    (hj : ∀ x, t ≤ f x → tensorSquare g (vectorStrainField g U) x ≤ J / f x) :
    ∃ (W : Vec) (A L : ℝ), 0 ≤ A ∧ 0 ≤ L ∧
      (∀ x, weightedVectorLaplacian g (-f) W x = 0) ∧
      (∀ᶠ x in L∞, C.gram x (C.chartField W x - K x) (C.chartField W x - K x) ≤ A ^ 2) ∧
      ∃ t' : ℝ, ∀ x, t' ≤ f x → tensorSquare g (vectorStrainField g W) x ≤ L / f x := by
  obtain ⟨W, S, A, hA, hWS, hW, hS, hv, hclose⟩ :=
    C.exists_harmonic_rotation_of_forcing h K U hU he hq
  let Q := weightedVectorLaplacianSection g (-f) U
  have hsq (x) : weightedVectorLaplacian g (-f) S x = Q x :=
    (hS x).trans (weightedVectorLaplacianSection_apply g (-f) U x).symm
  have hV (x) (_ : max t 1 ≤ f x) : √(g.inner x (S x) (S x)) ≤ A := by
    apply (hv x).trans (mul_le_of_le_one_right hA.le ?_)
    apply Real.rpow_le_one_of_one_le_of_nonpos _ (neg_nonpos.mpr he.le)
    linarith [h.toChart.potential_nonneg x]
  have hQ (x) (hx : max t 1 ≤ f x) : √(g.inner x (Q x) (Q x)) ≤ B / f x := by
    have hone := (le_max_right t 1).trans hx
    have hp := zero_lt_one.trans_le hone
    have hb := hq x ((le_max_left t 1).trans hx)
    change √(g.inner x (weightedVectorLaplacian g (-f) U x) _) ≤ _ at hb
    rw [show Q x = weightedVectorLaplacian g (-f) U x from weightedVectorLaplacianSection_apply ..]
    apply hb.trans
    rw [show -e - 1 = -e + (-1) by ring, Real.rpow_add hp, Real.rpow_neg_one, ← mul_assoc]
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hp.le)
    exact mul_le_of_le_one_right hB
      (Real.rpow_le_one_of_one_le_of_nonpos hone (neg_nonpos.mpr he.le))
  obtain ⟨P, hP, u, hu⟩ := C.correcting_field_gradient_decay h.toChart hc S Q hsq hA.le hB hD
    hV hQ (fun y hy => hd y ((le_max_left t 1).trans hy))
  refine ⟨W, A, 2*J+8*P, hA.le, by positivity, hW, hclose, max t u, fun x hx => ?_⟩
  rw [hWS]
  change normSq0S g x 2 (vectorStrainField g (U + (-1:ℝ) • S) x) ≤ _
  rw [vectorStrainField_subtraction]
  have h1 := hj x ((le_max_left t u).trans hx)
  have h2 := (vectorStrainField_norm_le S x).trans (mul_le_mul_of_nonneg_left
    (hu x ((le_max_right t u).trans hx)) (by norm_num))
  have hadd := normSq0S_sub_le g x 2 (vectorStrainField g U x) (vectorStrainField g S x)
  change normSq0S g x 2 (vectorStrainField g U x) ≤ J / f x at h1
  change normSq0S g x 2 (vectorStrainField g S x) ≤ 4*(P/f x) at h2
  rw [add_div]
  linarith only [hadd, h1, h2, show 2*J/f x = 2*(J/f x) by ring,
    show 8*P/f x = 8*(P/f x) by ring]

end BryantBlueprint
