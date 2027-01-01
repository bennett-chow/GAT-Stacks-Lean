/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.ExponentialGeneration
import RicciFlow.Geometry.LieGroup.HomMetric

/-! # Constructing homomorphisms from invariant-field preservation

A smooth map which carries every left-invariant field to the field specified
by one fixed linear map commutes with all invariant flows. If it fixes the
identity and its source is connected, it is an actual group homomorphism.
This is the differential-to-global step for integration in ordered exponential
coordinates; multiplicativity is proved by ODE uniqueness and generation.
-/

noncomputable section
open Function Manifold
open scoped Manifold ContDiff

namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
  [CompleteSpace E] [T2Space G] [BoundarylessManifold I G]
  [CompleteSpace E'] [T2Space G'] [BoundarylessManifold I' G']

set_option backward.isDefEq.respectTransparency false in
/-- Preserving left-invariant fields intertwines the actual global flows,
including their translates through arbitrary points. -/
theorem map_mul_oneParameterCurve_of_invariant_fields
    (f : G → G') (hf : ContMDiff I I' ∞ f)
    (F : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I' G')
    (hF : ∀ g v, mfderiv I I' f g (mulInvariantVectorField v g) =
      mulInvariantVectorField (F v) (f g))
    (g : G) (v : GroupLieAlgebra I G) (t : ℝ) :
    f (g * oneParameterCurve v t) = f g * oneParameterCurve (F v) t := by
  have hγ := isMIntegralCurve_mul_left (isMIntegralCurve_oneParameterCurve v) g
  have hm : IsMIntegralCurve (fun s => f (g * oneParameterCurve v s))
      (mulInvariantVectorField (F v)) := by
    intro s
    apply ((hf.mdifferentiableAt (x := g * oneParameterCurve v s)
      (by simp)).hasMFDerivAt.comp s (hγ s)).congr_mfderiv
    ext
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul]
    exact hF _ v
  have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    ((contMDiff_mulInvariantVectorField_smooth (I := I') (F v)).of_le (by simp))
    hm (isMIntegralCurve_mul_left (isMIntegralCurve_oneParameterCurve (F v)) (f g))
    (by simp)
  exact congrFun heq t

variable [FiniteDimensional ℝ E] [PreconnectedSpace G] [I.Boundaryless]

/-- Identity-preserving smooth maps intertwining all left-invariant fields are
actual group homomorphisms. No multiplicativity or inverse map is an input. -/
def monoidHomOfInvariantFields (f : G → G') (hf : ContMDiff I I' ∞ f) (h1 : f 1 = 1)
    (F : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I' G')
    (hF : ∀ g v, mfderiv I I' f g (mulInvariantVectorField v g) =
      mulInvariantVectorField (F v) (f g)) : G →* G' where
  toFun := f
  map_one' := h1
  map_mul' a b := by
    have hbase (v : GroupLieAlgebra I G) (g : G) :
        f (g * exp v) = f g * exp (F v) :=
      map_mul_oneParameterCurve_of_invariant_fields f hf F hF g v 1
    have hexp (v : GroupLieAlgebra I G) : f (exp v) = exp (F v) := by
      simpa only [one_mul, h1] using hbase v 1
    have hb : b ∈ Subgroup.closure (Set.range (exp (I := I) (G := G))) := by
      rw [closure_range_exp_eq_top]
      trivial
    have hmul : ∀ g, f (g * b) = f g * f b := by
      induction hb using Subgroup.closure_induction with
      | mem b hb =>
        rcases hb with ⟨v, rfl⟩
        intro g
        rw [hexp]
        exact hbase v g
      | one => intro g; simp only [mul_one, h1]
      | mul b c _ _ hb hc =>
        intro g
        rw [← mul_assoc, hc, hb, hc b, mul_assoc]
      | inv b _ hb =>
        intro g
        have hi : f b⁻¹ * f b = 1 := by
          rw [← hb b⁻¹, inv_mul_cancel, h1]
        apply mul_right_cancel (b := f b)
        rw [← hb (g * b⁻¹), inv_mul_cancel_right, mul_assoc, hi, mul_one]
    exact hmul a

@[simp] theorem monoidHomOfInvariantFields_apply
    (f : G → G') (hf : ContMDiff I I' ∞ f) (h1 : f 1 = 1)
    (F : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I' G')
    (hF : ∀ g v, mfderiv I I' f g (mulInvariantVectorField v g) =
      mulInvariantVectorField (F v) (f g)) (g : G) :
    monoidHomOfInvariantFields f hf h1 F hF g = f g := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The constructed homomorphism has exactly the prescribed identity differential. -/
theorem homTangentMap_monoidHomOfInvariantFields
    (f : G → G') (hf : ContMDiff I I' ∞ f) (h1 : f 1 = 1)
    (F : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I' G')
    (hF : ∀ g v, mfderiv I I' f g (mulInvariantVectorField v g) =
      mulInvariantVectorField (F v) (f g)) :
    homTangentMap (I := I) (I' := I') (monoidHomOfInvariantFields f hf h1 F hF) = F := by
  ext v
  have h := hF 1 v
  rw [mulInvariantVectorField_one] at h
  have hv : mulInvariantVectorField (F v) (f 1) = F v := by
    change mfderiv I' I' (fun x : G' => f 1 * x) 1 (F v) = F v
    rw [show (fun x : G' => f 1 * x) = id from funext fun x => by simp only [h1, one_mul, id_eq],
      mfderiv_id]
    rfl
  exact h.trans hv

end LieGroup
