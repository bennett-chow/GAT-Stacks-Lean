/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace.
-/
import ScalarPlane
import RicciFlow.Analysis.Complex.CanonicalPotentialGeometricRicci

/-! # The transpose of a coefficient of the initial current

On the complex model space, twice ddᶜ evaluated on the constant pair
(v,w) has formal transpose D_{Jv} D_w − D_{Jw} D_v. For w = Jv this
is the real trace on the two directions v, Jv. In the weak pairing
only the compactly supported test receives derivatives.
-/

open MeasureTheory MeasureTheory.Measure FCapacityPotentialRicciFlowProof
open scoped ContDiff

noncomputable section
namespace MMPCheck

open private scalarD_smooth compact_product scalarD_parts from ScalarPlane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Test operator for twice the coefficient ddᶜ(v,w). -/
def currentTranspose (v w : E) (η : E → ℝ) (z : E) : ℝ :=
  scalarD (Complex.I • v) (scalarD w η) z - scalarD (Complex.I • w) (scalarD v η) z

theorem current_transpose_plane (v : E) (η : E → ℝ) (z : E) :
    currentTranspose v (Complex.I • v) η z = scalarPlane v (Complex.I • v) η z := by
  simp only [currentTranspose, scalarPlane, smul_smul, Complex.I_mul_I, neg_one_smul,
    scalarD, map_neg, sub_neg_eq_add, add_comm]

theorem current_transpose_zero_off (v w : E) {η : E → ℝ} {z : E} (hz : z ∉ tsupport η) :
    currentTranspose v w η z = 0 := by
  have h (u : E) : z ∉ tsupport (scalarD u η) :=
    fun hu => hz (tsupport_fderiv_apply_subset ℝ u hu)
  change fderiv ℝ (scalarD w η) z (Complex.I • v) -
    fderiv ℝ (scalarD v η) z (Complex.I • w) = 0
  rw [fderiv_of_notMem_tsupport ℝ (h w), fderiv_of_notMem_tsupport ℝ (h v)]
  simp

theorem current_transpose_smooth {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (v w : E) :
    ContDiff ℝ ∞ (currentTranspose v w η) :=
  (scalarD_smooth (scalarD_smooth hη w) (Complex.I • v)).sub
    (scalarD_smooth (scalarD_smooth hη v) (Complex.I • w))

private theorem current_mixed_derivative {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v w z : E) :
    scalarD v (scalarD w f) z = fderiv ℝ (fderiv ℝ f) z v w := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by simp)
  unfold scalarD
  rw [fderiv_clm_apply (hd.differentiable one_ne_zero z) (differentiableAt_const w)]
  simp

/-- Symmetry exchanges the two derivatives in each summand of the transpose. -/
theorem current_transpose_ddc {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (v w z : E) :
    currentTranspose v w η z = 2 * modelDdc η z v w := by
  have hs := (hη.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
  rw [currentTranspose, current_mixed_derivative hη, current_mixed_derivative hη,
    hs (Complex.I • v) w, hs (Complex.I • w) v, modelDdc]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f η : E → ℝ}

/-- Integrate by parts twice. The outer derivative on the test becomes
the inner derivative on the function, and the two minus signs cancel. -/
theorem current_transpose_parts (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    (hk : HasCompactSupport η) (v w : E) :
    (∫ z, f z * currentTranspose v w η z ∂μ) =
      ∫ z, (scalarD w (scalarD (Complex.I • v) f) z -
        scalarD v (scalarD (Complex.I • w) f) z) * η z ∂μ := by
  have h (u a : E) :
      (∫ z, f z * scalarD u (scalarD a η) z ∂μ) =
        ∫ z, scalarD a (scalarD u f) z * η z ∂μ := by
    rw [scalarD_parts hf (scalarD_smooth hη a) (hk.fderiv_apply ℝ a),
      scalarD_parts (scalarD_smooth hf u) hη hk, neg_neg]
  have hl (u a : E) : Integrable (fun z => f z * scalarD u (scalarD a η) z) μ :=
    compact_product hf (scalarD_smooth (scalarD_smooth hη a) u)
      ((hk.fderiv_apply ℝ a).fderiv_apply ℝ u)
  have hr (u a : E) : Integrable (fun z => scalarD a (scalarD u f) z * η z) μ :=
    compact_product (scalarD_smooth (scalarD_smooth hf u) a) hη hk
  simp only [currentTranspose, mul_sub, sub_mul]
  rw [integral_sub (hl (Complex.I • v) w) (hl (Complex.I • w) v),
    integral_sub (hr (Complex.I • v) w) (hr (Complex.I • w) v), h, h]

/-- The weak pairing agrees with the smooth model coefficient. -/
theorem current_transpose_parts_ddc (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    (hk : HasCompactSupport η) (v w : E) :
    (∫ z, f z * currentTranspose v w η z ∂μ) =
      ∫ z, (2 * modelDdc f z v w) * η z ∂μ := by
  rw [current_transpose_parts hf hη hk]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only
  rw [current_mixed_derivative hf, current_mixed_derivative hf, modelDdc]
  ring

end MMPCheck
end
