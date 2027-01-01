/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Joint continuity from actual observation bounds

A common bound on input differences upgrades fixed-input continuity to
continuity for arbitrary continuous families of actual input observations.
Uniform positive-gap convergence supplies continuity on a closed time triangle.
No operator-norm convergence or completion of compatible jets is asserted.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis
variable {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- Uniform control of actual input differences and fixed-input continuity
imply continuity of the joint action for continuous observation families. -/
theorem continuousOn_action_of_observation_bound
    {A P : Type*} [TopologicalSpace A] [TopologicalSpace P]
    {S : Set A} {T : Set P} (f : P → F) (U : A → P → G) {C : ℝ}
    (hf : ContinuousOn f T)
    (hU : ∀ p ∈ T, ContinuousOn (fun a => U a p) S)
    (hbound : ∀ a ∈ S, ∀ p ∈ T, ∀ q ∈ T,
      ‖U a p - U a q‖ ≤ C * ‖f p - f q‖) :
    ContinuousOn (fun z : A × P => U z.1 z.2) (S ×ˢ T) := by
  intro z hz
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hf' : Tendsto (fun w : A × P => f w.2) (𝓝[S ×ˢ T] z) (𝓝 (f z.2)) :=
    (hf z.2 hz.2).comp continuousWithinAt_snd (fun _ hw => hw.2)
  have hU' : Tendsto (fun w : A × P => U w.1 z.2) (𝓝[S ×ˢ T] z) (𝓝 (U z.1 z.2)) :=
    (hU z.2 hz.2 z.1 hz.1).comp continuousWithinAt_fst (fun _ hw => hw.1)
  have hzero : Tendsto (fun w : A × P =>
      C * ‖f w.2 - f z.2‖ + ‖U w.1 z.2 - U z.1 z.2‖)
      (𝓝[S ×ˢ T] z) (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero, add_zero] using
      (((tendsto_const_nhds (x := C)).mul
        (hf'.sub (tendsto_const_nhds (x := f z.2))).norm).add
        (hU'.sub (tendsto_const_nhds (x := U z.1 z.2))).norm)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (norm_sub_le_norm_sub_add_norm_sub _ (U w.1 z.2) _).trans
    (add_le_add (hbound w.1 hw.1 w.2 hw.2 z.2 hz.2) le_rfl)

/-- Actual continuity off the diagonal and a uniform strong diagonal limit
make the identity extension continuous on the whole closed time triangle. -/
theorem continuousOn_timeTriangle_of_uniform_diagonal_limit
    {J K : Set ℝ} (hJ : IsOpen J) (hKJ : K ⊆ J)
    (U : (ℝ × ℝ) → F) (v : F)
    (hpos : ContinuousOn U {p : ℝ × ℝ | p.1 ∈ J ∧ p.2 ∈ J ∧ p.1 < p.2})
    (hdiag : ∀ s ∈ K, U (s, s) = v)
    (hlim : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ K, ∀ t ∈ K,
      0 < t - s → t - s < δ → ‖U (s, t) - v‖ < ε) :
    ContinuousOn U {p : ℝ × ℝ | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≤ p.2} := by
  intro p hp
  rcases eq_or_lt_of_le hp.2.2 with heq | hlt
  · have hv : U p = v := by
      have hh := hdiag p.1 hp.1
      change U (p.1, p.2) = v
      rw [← heq]
      exact hh
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hsmall⟩ := hlim ε hε
    have hgap : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.2 - q.1 < δ := by
      have hc : Continuous (fun q : ℝ × ℝ => q.2 - q.1) := continuous_snd.sub continuous_fst
      apply hc.continuousAt.eventually_lt_const
      simpa only [heq, sub_self] using hδ
    filter_upwards [self_mem_nhdsWithin, hgap.filter_mono nhdsWithin_le_nhds] with q hq hg
    rw [hv, dist_eq_norm]
    rcases eq_or_lt_of_le hq.2.2 with hqe | hql
    · have hqv : U q = v := by
        have hh := hdiag q.1 hq.1
        change U (q.1, q.2) = v
        rw [← hqe]
        exact hh
      simpa only [hqv, sub_self, norm_zero] using hε
    · exact hsmall q.1 hq.1 q.2 hq.2.1 (sub_pos.mpr hql) hg
  · have ho : IsOpen {p : ℝ × ℝ | p.1 ∈ J ∧ p.2 ∈ J ∧ p.1 < p.2} :=
      (hJ.preimage continuous_fst).inter
        ((hJ.preimage continuous_snd).inter (isOpen_lt continuous_fst continuous_snd))
    exact (hpos.continuousAt (ho.mem_nhds ⟨hKJ hp.1, hKJ hp.2.1, hlt⟩)).continuousWithinAt

/-- A compact time set inside an open domain has a common positive forward collar. -/
theorem exists_uniform_positive_time_increment {K J : Set ℝ}
    (hK : IsCompact K) (hJ : IsOpen J) (hKJ : K ⊆ J) :
    ∃ h₀ > 0, ∀ h ∈ Icc (0 : ℝ) h₀, ∀ s ∈ K, s ∈ J ∧ s + h ∈ J := by
  obtain ⟨h₀, hh₀, hthick⟩ := hK.exists_cthickening_subset_open hJ hKJ
  refine ⟨h₀, hh₀, ?_⟩
  intro h hh s hs
  refine ⟨hKJ hs, hthick ?_⟩
  apply Metric.mem_cthickening_of_dist_le (s + h) s h₀ K hs
  simpa only [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hh.1] using hh.2

/-- A uniform eventual assertion on the positive closed-interval subtype gives
one ordinary positive delta, uniformly in an arbitrary parameter set. -/
theorem exists_delta_of_eventually_pos_Icc {P : Type*} {h₀ : ℝ} (hh₀ : 0 < h₀)
    (G : ℝ → P → Prop)
    (hG : ∀ᶠ h : Icc (0 : ℝ) h₀ in
      𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, le_rfl, hh₀.le⟩, ∀ p, G h.val p) :
    ∃ δ > 0, ∀ h > 0, h < δ → ∀ p, G h p := by
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhdsWithin_iff.mp hG
  refine ⟨min δ h₀, lt_min hδ hh₀, ?_⟩
  intro h hp hlt p
  let q : Icc (0 : ℝ) h₀ := ⟨h, hp.le, (lt_min_iff.mp hlt).2.le⟩
  have hball : q ∈ Metric.ball (⟨0, le_rfl, hh₀.le⟩ : Icc (0 : ℝ) h₀) δ := by
    change |h - 0| < δ
    simpa only [sub_zero, abs_of_pos hp] using (lt_min_iff.mp hlt).1
  exact hsmall ⟨hball, hp⟩ p

end RicciFlow.Analysis
