/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Recovering the complex line tests after local regularity

For v and j = Jv the sum of the second derivatives in these directions
is twice the model ddᶜ on (v,j). Vanishing of the trace on each complex
line follows from the full weak current tests.
-/

open Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff

noncomputable section
namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ}

def scalarD (v : E) (f : E → ℝ) (x : E) : ℝ := fderiv ℝ f x v

def scalarPlane (v j : E) (f : E → ℝ) (x : E) : ℝ :=
  scalarD v (scalarD v f) x + scalarD j (scalarD j f) x

private theorem scalarD_smooth (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (scalarD v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem scalarPlane_smooth (hf : ContDiff ℝ ∞ f) (v j : E) :
    ContDiff ℝ ∞ (scalarPlane v j f) :=
  (scalarD_smooth (scalarD_smooth hf v) v).add (scalarD_smooth (scalarD_smooth hf j) j)

theorem scalarPlane_hessian (hf : ContDiff ℝ ∞ f) (v j x : E) :
    scalarPlane v j f x =
      fderiv ℝ (fderiv ℝ f) x v v + fderiv ℝ (fderiv ℝ f) x j j := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h (u : E) : scalarD u (scalarD u f) x = fderiv ℝ (fderiv ℝ f) x u u := by
    unfold scalarD
    rw [fderiv_clm_apply (hd.differentiable one_ne_zero x) (differentiableAt_const u)]
    simp
  rw [scalarPlane, h, h]

theorem scalarPlane_zero_off (v j : E) {x : E} (hx : x ∉ tsupport f) :
    scalarPlane v j f x = 0 := by
  have h (u : E) : x ∉ tsupport (scalarD u f) := fun h => hx (tsupport_fderiv_apply_subset ℝ u h)
  rw [scalarPlane]
  change fderiv ℝ (scalarD v f) x v + fderiv ℝ (scalarD j f) x j = 0
  rw [fderiv_of_notMem_tsupport ℝ (h v), fderiv_of_notMem_tsupport ℝ (h j)]
  simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
private theorem compact_product (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hk : HasCompactSupport g) :
    Integrable (fun x => f x * g x) μ :=
  (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_left (f := f) hk)

private theorem scalarD_parts (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hk : HasCompactSupport g) (v : E) :
    (∫ x, f x * scalarD v g x ∂μ) = -∫ x, scalarD v f x * g x ∂μ :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := f) (g := g) (v := v)
    (compact_product (scalarD_smooth hf v) hg hk)
    (compact_product hf (scalarD_smooth hg v) (hk.fderiv_apply ℝ v))
    (compact_product hf hg hk)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)

/-- Transposing the plane operator gives a positive sign. -/
theorem scalarPlane_parts (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hk : HasCompactSupport g) (v j : E) :
    (∫ x, f x * scalarPlane v j g x ∂μ) = ∫ x, scalarPlane v j f x * g x ∂μ := by
  have h (u : E) :
      (∫ x, f x * scalarD u (scalarD u g) x ∂μ) = ∫ x, scalarD u (scalarD u f) x * g x ∂μ := by
    rw [scalarD_parts hf (scalarD_smooth hg u) (hk.fderiv_apply ℝ u),
      scalarD_parts (scalarD_smooth hf u) hg hk, neg_neg]
  have hl (u : E) : Integrable (fun x => f x * scalarD u (scalarD u g) x) μ :=
    compact_product hf (scalarD_smooth (scalarD_smooth hg u) u)
      ((hk.fderiv_apply ℝ u).fderiv_apply ℝ u)
  have hr (u : E) : Integrable (fun x => scalarD u (scalarD u f) x * g x) μ :=
    compact_product (scalarD_smooth (scalarD_smooth hf u) u) hg hk
  simp only [scalarPlane, mul_add, add_mul]
  rw [integral_add (hl v) (hl j), integral_add (hr v) (hr j), h, h]

/-- For the fixed-scale smooth representative q it suffices to test
the original L¹ function w on a smaller open set U. -/
theorem scalarPlane_vanishes {U : Set E} (hU : IsOpen U) {q w : E → ℝ}
    (hq : ContDiff ℝ ∞ q) (he : q =ᵐ[μ.restrict U] w) (v j : E)
    (htest : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ U →
      (∫ x in U, w x * scalarPlane v j η x ∂μ) = 0) :
    EqOn (scalarPlane v j q) 0 U := by
  have hc := (scalarPlane_smooth hq v j).continuous
  refine eqOn_open_of_ae_eq (μ := μ) ?_ hU hc.continuousOn continuousOn_const
  apply (ae_restrict_iff' hU.measurableSet).mpr
  apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hc.continuousOn.locallyIntegrableOn hU.measurableSet)
  intro η hη hk hs
  simp only [smul_eq_mul, mul_comm (η _)]
  rw [← scalarPlane_parts hq hη hk]
  have hsupp (x : E) (hx : x ∉ U) : q x * scalarPlane v j η x = 0 := by
    rw [scalarPlane_zero_off v j (fun h => hx (hs h)), mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, ← htest η hη hk hs]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

end MMPCheck
end
