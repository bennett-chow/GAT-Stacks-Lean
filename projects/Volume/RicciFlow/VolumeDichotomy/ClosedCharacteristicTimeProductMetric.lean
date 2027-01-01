/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Metric.OnDomain
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # The canonical positive time-plus-slice metric in genuine coordinates

Only joint smoothness of the literal physical slice coefficients is used.
The clock coefficient is a positive constant. Taking it to be1 gives
 dt²+g_t; taking it to be r⁻² gives the parabolic auxiliary metric.
The open-domain representation permits the actual chart time window.
-/
noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def timeProductForm (q : ℝ) (B : (ℝ × E) → E →L[ℝ] E →L[ℝ] ℝ)
    (p : ℝ × E) : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ :=
  q • (ContinuousLinearMap.lsmul ℝ ℝ).bilinearComp
    (ContinuousLinearMap.fst ℝ ℝ E) (ContinuousLinearMap.fst ℝ ℝ E) +
    (B p).bilinearComp (ContinuousLinearMap.snd ℝ ℝ E) (ContinuousLinearMap.snd ℝ ℝ E)

omit [FiniteDimensional ℝ E] in
private theorem timeProductForm_apply (q : ℝ) (B : (ℝ × E) → E →L[ℝ] E →L[ℝ] ℝ)
    (p v w : ℝ × E) : timeProductForm q B p v w = q * v.1 * w.1 + B p v.2 w.2 := by
  simp only [timeProductForm, add_apply, smul_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  change q * (v.1 * w.1) + B p v.2 w.2 = q * v.1 * w.1 + B p v.2 w.2
  ring

omit [FiniteDimensional ℝ E] in
private theorem timeProductForm_positive (q : ℝ) (hq : 0 < q)
    (B : (ℝ × E) → E →L[ℝ] E →L[ℝ] ℝ) (p : ℝ × E)
    (positive : ∀ v : E, v ≠ 0 → 0 < B p v v)
    (v : ℝ × E) (nonzero : v ≠ 0) : 0 < timeProductForm q B p v v := by
  rw [timeProductForm_apply]
  have clock : 0 ≤ q * v.1 * v.1 := by
    simpa only [pow_two, mul_assoc] using mul_nonneg hq.le (sq_nonneg v.1)
  by_cases spatial : v.2 = 0
  · have temporal : v.1 ≠ 0 := by
      intro h
      exact nonzero (Prod.ext h spatial)
    simp only [spatial, map_zero, add_zero]
    simpa only [pow_two, mul_assoc] using mul_pos hq (sq_pos_of_ne_zero temporal)
  · exact add_pos_of_nonneg_of_pos clock (positive _ spatial)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical full spacetime metric has exactly the original physical
spatial coefficient and the prescribed positive clock weight. It is defined
only on the genuine coordinate domain and can then be restricted to its open
subtype. There is no completion or arbitrary metric replacement. -/
def characteristicTimeProductMetricOn
    (U : Set (ℝ × E)) (q : ℝ) (hq : 0 < q)
    (B : (ℝ × E) → E →L[ℝ] E →L[ℝ] ℝ)
    (smooth : ContDiffOn ℝ ∞ B U)
    (symmetric : ∀ p ∈ U, ∀ v w : E, B p v w = B p w v)
    (positive : ∀ p ∈ U, ∀ v : E, v ≠ 0 → 0 < B p v v) :
    SmoothRiemannianMetricOn (I := 𝓘(ℝ, ℝ × E)) U where
  inner := timeProductForm q B
  symm p hp v w := by
    change q * (v.1 * w.1) + B p v.2 w.2 = q * (w.1 * v.1) + B p w.2 v.2
    rw [symmetric p hp]
    ring
  pos p hp := timeProductForm_positive q hq B p (positive p hp)
  contMDiffOn := by
    have coefficients : ContDiffOn ℝ ∞ (timeProductForm q B) U := by
      apply contDiffOn_clm_apply.mpr
      intro v
      apply contDiffOn_clm_apply.mpr
      intro w
      simp only [timeProductForm_apply]
      exact contDiffOn_const.add ((smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
    intro p hp
    rw [contMDiffWithinAt_section]
    convert! (contMDiffOn_iff_contDiffOn.mpr coefficients) p hp using 1
    funext x
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    have hx : x ∈ (trivializationAt (ℝ × E) (TangentSpace 𝓘(ℝ, ℝ × E)) p).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact mem_univ x
    rw [DifferentialGeometry.BilinearForm.trivializationAt_apply
      (I := 𝓘(ℝ, ℝ × E)) p hx (timeProductForm q B x) v w]
    simp only [TangentBundle.symmL_model_space]
    rfl

/-- The local full metric keeps the physical slice form and clock coefficient
literally; this is the identity needed for time-independent chart gluing. -/
theorem characteristicTimeProductMetricOn_inner
    (U : Set (ℝ × E)) (q : ℝ) (hq : 0 < q)
    (B : (ℝ × E) → E →L[ℝ] E →L[ℝ] ℝ)
    (smooth : ContDiffOn ℝ ∞ B U)
    (symmetric : ∀ p ∈ U, ∀ v w : E, B p v w = B p w v)
    (positive : ∀ p ∈ U, ∀ v : E, v ≠ 0 → 0 < B p v v)
    (p v w : ℝ × E) :
    (characteristicTimeProductMetricOn U q hq B smooth symmetric positive).inner p v w =
      q * v.1 * w.1 + B p v.2 w.2 := timeProductForm_apply q B p v w

end RicciFlow.VolumeDichotomy
