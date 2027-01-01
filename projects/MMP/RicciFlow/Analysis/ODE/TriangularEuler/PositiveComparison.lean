/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.TriangularEuler.Operator

/-! # Green comparison from positive-interval data alone

Canonical extension and original-local congruence transfer the actual operator
estimate to the positive half-interval. No negative-side equation is assumed.
-/
noncomputable section
open Set
namespace TriangularEuler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual Green difference is bounded by the norm of the original
positive-interval inputs, including when the interval collapses. -/
theorem norm_green_IccExtend_sub_le {r : ℝ} (hr : 0 ≤ r)
    (F G : C(Icc (0 : ℝ) r, E × E × E)) {s : ℝ} (hs : s ∈ Icc 0 r) :
    ‖green (IccExtend hr F) s - green (IccExtend hr G) s‖ ≤ r * ‖F - G‖ := by
  let f : C(Icc (-r) r, E × E × E) :=
    ⟨fun t => IccExtend hr F t, F.continuous.Icc_extend'.comp continuous_subtype_val⟩
  let g : C(Icc (-r) r, E × E × E) :=
    ⟨fun t => IccExtend hr G t, G.continuous.Icc_extend'.comp continuous_subtype_val⟩
  have hnorm : ‖f - g‖ ≤ ‖F - G‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    exact (F - G).norm_coe_le_norm (projIcc 0 r hr t)
  let t : Icc (-r) r := ⟨s, ⟨(neg_nonpos.mpr hr).trans hs.1, hs.2⟩⟩
  have hf : greenCLM hr f t = green (IccExtend hr F) s :=
    greenCLM_apply_restrict hr F.continuous.Icc_extend'.continuousOn t
  have hg : greenCLM hr g t = green (IccExtend hr G) s :=
    greenCLM_apply_restrict hr G.continuous.Icc_extend'.continuousOn t
  rw [← hf, ← hg]
  exact ((greenCLM hr f - greenCLM hr g).norm_coe_le_norm t).trans
    ((norm_greenCLM_sub_le (E := E) hr f g).trans (mul_le_mul_of_nonneg_left hnorm hr))

/-- Actual original-local forcing differences control Green differences;
values and equations outside the positive interval are irrelevant. -/
theorem norm_green_sub_le_nonneg {r M : ℝ} (hr : 0 ≤ r)
    {F G : ℝ → E × E × E} (hF : ContinuousOn F (Icc 0 r))
    (hG : ContinuousOn G (Icc 0 r)) (hbound : ∀ t ∈ Icc 0 r, ‖F t - G t‖ ≤ M)
    {s : ℝ} (hs : s ∈ Icc 0 r) : ‖green F s - green G s‖ ≤ r * M := by
  let f : C(Icc (0 : ℝ) r, E × E × E) :=
    ⟨(Icc 0 r).domRestrict F, continuousOn_iff_continuous_domRestrict.mp hF⟩
  let g : C(Icc (0 : ℝ) r, E × E × E) :=
    ⟨(Icc 0 r).domRestrict G, continuousOn_iff_continuous_domRestrict.mp hG⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbound 0 ⟨le_rfl, hr⟩)
  have hfg : ‖f - g‖ ≤ M := (ContinuousMap.norm_le _ hM).mpr (fun t => hbound t t.property)
  have hf : green (IccExtend hr f) s = green F s :=
    green_congrOn_Icc le_rfl hr (fun t ht => IccExtend_of_mem hr _ ht) hs
  have hg : green (IccExtend hr g) s = green G s :=
    green_congrOn_Icc le_rfl hr (fun t ht => IccExtend_of_mem hr _ ht) hs
  rw [← hf, ← hg]
  exact (norm_green_IccExtend_sub_le hr f g hs).trans (mul_le_mul_of_nonneg_left hfg hr)

/-- Positive-interval integral solutions agree under the actual forcing
contraction estimate. No completeness or negative-side equation is needed. -/
theorem eqOn_of_green_contraction {r L : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L) (hsmall : r * L < 1)
    {Y Z F G : ℝ → E × E × E} (hY : ContinuousOn Y (Icc 0 r))
    (hZ : ContinuousOn Z (Icc 0 r)) (hF : ContinuousOn F (Icc 0 r))
    (hG : ContinuousOn G (Icc 0 r)) (hYe : EqOn Y (green F) (Icc 0 r))
    (hZe : EqOn Z (green G) (Icc 0 r))
    (hLip : ∀ t ∈ Icc 0 r, ‖F t - G t‖ ≤ L * ‖Y t - Z t‖) :
    EqOn Y Z (Icc 0 r) := by
  let y : C(Icc (0 : ℝ) r, E × E × E) :=
    ⟨(Icc 0 r).domRestrict Y, continuousOn_iff_continuous_domRestrict.mp hY⟩
  let z : C(Icc (0 : ℝ) r, E × E × E) :=
    ⟨(Icc 0 r).domRestrict Z, continuousOn_iff_continuous_domRestrict.mp hZ⟩
  have hb (t : ℝ) (ht : t ∈ Icc 0 r) : ‖F t - G t‖ ≤ L * ‖y - z‖ :=
    (hLip t ht).trans (mul_le_mul_of_nonneg_left ((y - z).norm_coe_le_norm ⟨t, ht⟩) hL)
  have he : ‖y - z‖ ≤ (r * L) * ‖y - z‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    change ‖Y t - Z t‖ ≤ _
    rw [hYe t.property, hZe t.property]
    simpa only [mul_assoc] using norm_green_sub_le_nonneg hr hF hG hb t.property
  have hz : ‖y - z‖ = 0 := by nlinarith [norm_nonneg (y - z)]
  have hyz : y = z := sub_eq_zero.mp (norm_eq_zero.mp hz)
  intro t ht
  exact congrArg (fun w : C(Icc (0 : ℝ) r, E × E × E) => w ⟨t, ht⟩) hyz

end TriangularEuler
