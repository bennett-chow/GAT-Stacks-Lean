/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Indicator

/-!
# Quantitative finite smooth extension by zero

Actual input-jet decay at points outside an open set constructs C^m regularity
of the local zero extension and proves its actual exterior jets are zero.
No regularity of the boundary, completeness, or finite-dimensionality is needed.
The internal derivative induction uses a common universe; linear isometries to
universe lifts give the public results for arbitrary domain and target universes.
The positive-side bounds remain genuine producer hypotheses; this module does
not establish those bounds for an evolving Gaussian or construct a heat kernel.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Asymptotics
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis
section SameUniverse
universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem continuousAt_of_norm_le_rpow {f : E → F} {x : E} {a C : ℝ}
    (ha : 0 < a) (hx : f x = 0)
    (hb : ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ C * ‖y - x‖ ^ a) : ContinuousAt f x := by
  have hr : Tendsto (fun y : E => ‖y - x‖) (𝓝 x) (𝓝 0) := by
    simpa using (((continuous_id : Continuous (fun y : E => y)).sub
      (continuous_const (y := x))).continuousAt (x := x)).norm.tendsto
  have ht := (hr.rpow_const_nhds_zero ha).const_mul C
  simp only [mul_zero] at ht
  rw [ContinuousAt, hx, tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hb ht

private theorem hasFDerivAt_zero_of_norm_le_rpow {f : E → F} {x : E} {a C : ℝ}
    (ha : 1 < a) (hx : f x = 0)
    (hb : ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ C * ‖y - x‖ ^ a) :
    HasFDerivAt f (0 : E →L[ℝ] F) x := by
  rw [hasFDerivAt_iff_isLittleO]
  simp only [hx, sub_zero, zero_apply]
  apply IsLittleO.of_bound
  intro c hc
  have hr : Tendsto (fun y : E => ‖y - x‖) (𝓝 x) (𝓝 0) := by
    simpa using (((continuous_id : Continuous (fun y : E => y)).sub
      (continuous_const (y := x))).continuousAt (x := x)).norm.tendsto
  have ht := (hr.rpow_const_nhds_zero (show 0 < a - 1 by linarith)).const_mul C
  simp only [mul_zero] at ht
  filter_upwards [hb, ht.eventually (gt_mem_nhds hc)] with y hy hsmall
  calc
    ‖f y‖ ≤ C * ‖y - x‖ ^ a := hy
    _ = (C * ‖y - x‖ ^ (a - 1)) * ‖y - x‖ := by
      rw [mul_assoc, ← Real.rpow_add_one' (norm_nonneg _) (by linarith : a - 1 + 1 ≠ 0)]
      rw [sub_add_cancel]
    _ ≤ c * ‖y - x‖ := mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem indicator_bound {s : Set E} {f : E → F} {x : E} {a C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ᶠ y in 𝓝 x, y ∈ s → ‖f y‖ ≤ C * ‖y - x‖ ^ a) :
    ∀ᶠ y in 𝓝 x, ‖s.indicator f y‖ ≤ C * ‖y - x‖ ^ a := by
  filter_upwards [hb] with y hy
  by_cases hyS : y ∈ s
  · simpa only [indicator_of_mem hyS] using hy hyS
  · simp only [indicator_of_notMem hyS, norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _)

/-- An actual input-jet decay criterion for finite smooth extension by zero.
The bound is local at points outside the open set, including its boundary.
At interior exterior points its implication is automatic on a small neighborhood. -/
private theorem contDiffOn_indicator_of_jet_decay_sameUniverse {U s : Set E} (hU : IsOpen U)
    (hs : IsOpen s) {m : ℕ}
    {f : E → F} (hf : ContDiffOn ℝ m f (U ∩ s)) {a : ℝ} (ha : (m : ℝ) < a)
    (hbound : ∀ x ∈ U, x ∉ s → ∀ k : ℕ, k ≤ m → ∃ C ≥ 0,
      ∀ᶠ y in 𝓝 x, y ∈ U ∩ s →
        ‖iteratedFDeriv ℝ k f y‖ ≤ C * ‖y - x‖ ^ (a - k)) :
    ContDiffOn ℝ m (s.indicator f) U := by
  induction m generalizing F f a with
  | zero =>
    simp only [Nat.cast_zero, contDiffOn_zero]
    intro x hxU
    apply ContinuousAt.continuousWithinAt
    by_cases hx : x ∈ s
    · apply (hf.continuousOn.continuousAt
        ((hU.inter hs).mem_nhds ⟨hxU, hx⟩)).congr_of_eventuallyEq
      filter_upwards [hs.mem_nhds hx] with y hy
      exact indicator_of_mem hy f
    · obtain ⟨C, hC, hb⟩ := hbound x hxU hx 0 le_rfl
      simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at hb
      exact continuousAt_of_norm_le_rpow (by simpa using ha) (indicator_of_notMem hx f)
        (indicator_bound hC (by
          filter_upwards [hb, hU.mem_nhds hxU] with y hy hyU hys
          exact hy ⟨hyU, hys⟩))
  | succ m ih =>
    have hdf : ContDiffOn ℝ m (fderiv ℝ f) (U ∩ s) :=
      hf.fderiv_of_isOpen (hU.inter hs) (by simp)
    have hnext : ContDiffOn ℝ m (s.indicator (fderiv ℝ f)) U := by
      apply ih hdf (a := a - 1) (by exact_mod_cast (show (m : ℝ) < a - 1 by
        exact (lt_sub_iff_add_lt).mpr (by simpa only [Nat.cast_add, Nat.cast_one] using ha)))
      intro x hxU hx k hk
      obtain ⟨C, hC, hb⟩ := hbound x hxU hx (k + 1) (by omega)
      refine ⟨C, hC, ?_⟩
      filter_upwards [hb] with y hy hys
      rw [norm_iteratedFDeriv_fderiv]
      rw [show a - 1 - (k : ℝ) = a - ((k + 1 : ℕ) : ℝ) by push_cast; ring]
      exact hy hys
    rw [Nat.cast_add, Nat.cast_one,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn]
    refine ⟨by simp, s.indicator (fderiv ℝ f), hnext, ?_⟩
    intro x hxU
    apply HasFDerivAt.hasFDerivWithinAt
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      apply ((hf.contDiffAt ((hU.inter hs).mem_nhds ⟨hxU, hx⟩)).differentiableAt
        (by simp)).hasFDerivAt.congr_of_eventuallyEq
      filter_upwards [hs.mem_nhds hx] with y hy
      exact indicator_of_mem hy f
    · rw [indicator_of_notMem hx]
      obtain ⟨C, hC, hb⟩ := hbound x hxU hx 0 (Nat.zero_le _)
      simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at hb
      exact hasFDerivAt_zero_of_norm_le_rpow
        (lt_of_le_of_lt (by norm_num) ha) (indicator_of_notMem hx f) (indicator_bound hC (by
          filter_upwards [hb, hU.mem_nhds hxU] with y hy hyU hys
          exact hy ⟨hyU, hys⟩))


end SameUniverse

section GeneralUniverse
universe uE uF
variable {E : Type uE} {F : Type uF} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An actual input-jet decay criterion for finite smooth extension by zero.
The domain and codomain may lie in different universes. -/
theorem contDiffOn_indicator_of_jet_decay {U s : Set E} (hU : IsOpen U)
    (hs : IsOpen s) {m : ℕ}
    {f : E → F} (hf : ContDiffOn ℝ m f (U ∩ s)) {a : ℝ} (ha : (m : ℝ) < a)
    (hbound : ∀ x ∈ U, x ∉ s → ∀ k : ℕ, k ≤ m → ∃ C ≥ 0,
      ∀ᶠ y in 𝓝 x, y ∈ U ∩ s →
        ‖iteratedFDeriv ℝ k f y‖ ≤ C * ‖y - x‖ ^ (a - k)) :
    ContDiffOn ℝ m (s.indicator f) U := by
  let Eu : Type max uE uF := ULift.{uF, uE} E
  let Fu : Type max uE uF := ULift.{uE, uF} F
  let e : Eu ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ulift ℝ E
  let l : Fu ≃ₗᵢ[ℝ] F := LinearIsometryEquiv.ulift ℝ F
  let fu : Eu → Fu := l.symm ∘ f ∘ e
  let Uu := e ⁻¹' U
  let su := e ⁻¹' s
  have hfu : ContDiffOn ℝ m fu (Uu ∩ su) := by
    simpa only [fu, Uu, su, preimage_inter, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_coe] using
      l.symm.contDiff.comp_contDiffOn (hf.comp_continuousLinearMap (e : Eu →L[ℝ] E))
  have hnorm (k : ℕ) (y : Eu) : ‖iteratedFDeriv ℝ k fu y‖ =
      ‖iteratedFDeriv ℝ k f (e y)‖ := by
    rw [l.symm.norm_iteratedFDeriv_comp_left, e.norm_iteratedFDeriv_comp_right]
  have hreg := contDiffOn_indicator_of_jet_decay_sameUniverse
    (hU.preimage e.continuous) (hs.preimage e.continuous) hfu ha (by
      intro x hx hxS k hk
      obtain ⟨C, hC, hb⟩ := hbound (e x) hx hxS k hk
      refine ⟨C, hC, ?_⟩
      filter_upwards [e.continuous.continuousAt.eventually hb] with y hy hys
      rw [hnorm]
      have hn : ‖e y - e x‖ = ‖y - x‖ := by rw [← map_sub, e.norm_map]
      simpa only [hn] using hy hys)
  have hback := l.contDiff.comp_contDiffOn
    (hreg.comp e.symm.contDiff.contDiffOn (fun x hx => by
      change e (e.symm x) ∈ U
      simpa only [e.apply_symm_apply] using hx))
  apply hback.congr
  intro x hx
  change s.indicator f x = l ((e ⁻¹' s).indicator fu (e.symm x))
  by_cases hxS : x ∈ s
  · rw [indicator_of_mem hxS, indicator_of_mem (show e.symm x ∈ e ⁻¹' s by simpa using hxS)]
    simp [fu]
  · rw [indicator_of_notMem hxS,
      indicator_of_notMem (show e.symm x ∉ e ⁻¹' s by simpa using hxS)]
    simp

/-- Every actual jet of the extension through the selected order is zero off the open set. -/
theorem iteratedFDeriv_indicator_eq_zero_of_jet_decay {U s : Set E} (hU : IsOpen U)
    (hs : IsOpen s) {m : ℕ} {f : E → F} (hf : ContDiffOn ℝ m f (U ∩ s))
    {a : ℝ} (ha : (m : ℝ) < a)
    (hbound : ∀ x ∈ U, x ∉ s → ∀ k : ℕ, k ≤ m → ∃ C ≥ 0,
      ∀ᶠ y in 𝓝 x, y ∈ U ∩ s →
        ‖iteratedFDeriv ℝ k f y‖ ≤ C * ‖y - x‖ ^ (a - k))
    {x : E} (hxU : x ∈ U) (hxs : x ∉ s) {k : ℕ} (hk : k ≤ m) :
    iteratedFDeriv ℝ k (s.indicator f) x = 0 := by
  have heq (y : E) (hy : y ∈ s) :
      iteratedFDeriv ℝ k (s.indicator f) y = iteratedFDeriv ℝ k f y := by
    have hh : s.indicator f =ᶠ[𝓝 y] f := by
      filter_upwards [hs.mem_nhds hy] with z hz
      exact indicator_of_mem hz f
    exact (hh.iteratedFDeriv ℝ k).eq_of_nhds
  by_cases hxc : x ∈ closure s
  · have hne : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxc
    have hreg := contDiffOn_indicator_of_jet_decay hU hs hf ha hbound
    have hcont := (hreg.contDiffAt (hU.mem_nhds hxU)).continuousAt_iteratedFDeriv
      (show (k : ℕ∞ω) ≤ m by exact_mod_cast hk)
    have hactual := hcont.norm.tendsto.mono_left (inf_le_left : 𝓝[s] x ≤ 𝓝 x)
    obtain ⟨C, hC, hb⟩ := hbound x hxU hxs k hk
    have hr : Tendsto (fun y : E => ‖y - x‖) (𝓝[s] x) (𝓝 0) := by
      have hh : Tendsto (fun y : E => ‖y - x‖) (𝓝 x) (𝓝 0) := by
        simpa using (((continuous_id : Continuous (fun y : E => y)).sub
          (continuous_const (y := x))).continuousAt (x := x)).norm.tendsto
      exact hh.mono_left inf_le_left
    have hrate := (hr.rpow_const_nhds_zero (show 0 < a - k by
      exact sub_pos.mpr (lt_of_le_of_lt (by exact_mod_cast hk) ha))).const_mul C
    simp only [mul_zero] at hrate
    have hlim : Tendsto (fun y => ‖iteratedFDeriv ℝ k (s.indicator f) y‖)
        (𝓝[s] x) (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hrate
      filter_upwards [hb.filter_mono inf_le_left,
        (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hxU).filter_mono inf_le_left,
        self_mem_nhdsWithin] with y hy hyU hys
      rw [heq y hys]
      exact hy ⟨hyU, hys⟩
    exact norm_eq_zero.mp (tendsto_nhds_unique' hne hactual hlim)
  · have hh : s.indicator f =ᶠ[𝓝 x] (fun _ => (0 : F)) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxc] with y hy
      exact indicator_of_notMem (fun hys => hy (subset_closure hys)) f
    rw [(hh.iteratedFDeriv ℝ k).eq_of_nhds]
    simp

end GeneralUniverse
end DifferentialGeometry.Analysis
