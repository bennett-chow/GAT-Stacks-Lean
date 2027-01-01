/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MinimalConjugateRows
import Mathlib

/-! # Terminal traces with a moving compactly supported test -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- A uniformly compactly supported jointly continuous test may move in the
parameter while measures converge on the frozen terminal test. Only a uniform
upper mass bound is needed; equality of masses is not required. -/
theorem moving_compact_test_tendsto
    {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {L : Filter A} {a : A}
    (ha : Tendsto id L (𝓝 a)) (ν : A → Measure X)
    (hm : ∀ᶠ t in L, ν t univ ≤ 1) (ψ : A → X → ℝ)
    (hψ : Continuous (Function.uncurry ψ)) {K : Set X} (hK : IsCompact K)
    (hsupp : ∀ t, Function.support (ψ t) ⊆ K) {c : ℝ}
    (hfixed : Tendsto (fun t => ∫ x, ψ a x ∂ν t) L (𝓝 c)) :
    Tendsto (fun t => ∫ x, ψ t x ∂ν t) L (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/2 := half_pos hε
  have hu : ∀ᶠ t in 𝓝 a, ∀ x ∈ K, |ψ t x - ψ a x| < ε/2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have hc : ContinuousAt (fun z : A × X => ψ z.1 z.2 - ψ a z.2) (a,x) :=
      (hψ.continuousAt.sub ((hψ.comp (continuous_const.prodMk continuous_id)).comp
        continuous_snd).continuousAt)
    simpa only [Function.comp_apply] using
      (continuous_abs.continuousAt.comp hc).eventually (gt_mem_nhds (by
          simpa only [Function.comp_apply, sub_self, abs_zero] using he))
  filter_upwards [ha.eventually hu, hm,
    hfixed.eventually (Metric.ball_mem_nhds c he)] with t ht hmass hf
  let : IsFiniteMeasure (ν t) := ⟨lt_of_le_of_lt hmass (by simp)⟩
  have hc (s : A) : Continuous (ψ s) := hψ.comp (continuous_const.prodMk continuous_id)
  have hi (s : A) : Integrable (ψ s) (ν t) :=
    (hc s).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK (hsupp s))
  have hb : ∀ x, ‖ψ t x - ψ a x‖ ≤ ε/2 := by
    intro x
    by_cases hx : x ∈ K
    · exact (ht x hx).le
    · have hz (s : A) : ψ s x = 0 := by
        by_contra hn
        exact hx (hsupp s hn)
      simp [hz, he.le]
  have hmreal : (ν t).real univ ≤ 1 := by
    exact (ENNReal.toReal_mono (by simp) hmass).trans_eq (by simp)
  have hd : ‖(∫ x, ψ t x ∂ν t) - ∫ x, ψ a x ∂ν t‖ ≤ ε/2 := by
    rw [← integral_sub (hi t) (hi a)]
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ hb)).trans
      (mul_le_of_le_one_right he.le hmreal)
  have hf' : dist (∫ x, ψ a x ∂ν t) c < ε/2 := hf
  calc
    dist (∫ x, ψ t x ∂ν t) c ≤
        dist (∫ x, ψ t x ∂ν t) (∫ x, ψ a x ∂ν t) +
          dist (∫ x, ψ a x ∂ν t) c := dist_triangle _ _ _
    _ < ε/2+ε/2 := add_lt_add_of_le_of_lt (by simpa [dist_eq_norm] using hd) hf'
    _ = ε := add_halves ε

end RicciFlow.VolumeDichotomy
