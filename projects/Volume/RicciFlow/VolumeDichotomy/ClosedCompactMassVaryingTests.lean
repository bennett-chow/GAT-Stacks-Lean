/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedHeatSeedFiniteCover

/-! # Varying compact tests on the embeddings used for compact-mass convergence -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- The compact-mass comparison also transports varying signed tests whose
supports stay in one compact set and whose values converge locally uniformly.
Every integral is taken on the original space through the prescribed embedding. -/
theorem closedKernel_varying_extended_tests_of_compact_mass
    {X Y Z : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (e : ℕ → X → Y) (a : X → Z) (he : ∀ i, MeasurableEmbedding (e i))
    (ha : MeasurableEmbedding a) (ν : ℕ → Measure Y) (μ : Measure Z) [IsProbabilityMeasure μ]
    (prob : ∀ᶠ i in atTop, IsProbabilityMeasure (ν i))
    (masses : ∀ C : Set X, IsCompact C →
      Tendsto (fun i => (ν i).real (e i '' C)) atTop (𝓝 (μ.real (a '' C))))
    (f : ℕ → X → ℝ) (g : X → ℝ) (C : Set X) (hc : IsCompact C)
    (reg : ∀ᶠ i in atTop, Continuous (f i)) (zero : ∀ᶠ i in atTop, ∀ x ∉ C, f i x = 0)
    (conv : TendstoLocallyUniformly f g atTop) :
    Tendsto (fun i => ∫ y, (e i).extend (f i) 0 y ∂ν i) atTop (𝓝 (∫ z, a.extend g 0 z ∂μ)) := by
  have cg := conv.continuous reg.frequently
  have vanish (x : X) (hx : x ∉ C) : g x = 0 :=
    tendsto_nhds_unique (conv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x))
      (tendsto_const_nhds.congr' (zero.mono fun i hi => (hi x hx).symm))
  have compact : HasCompactSupport g := HasCompactSupport.intro' hc hc.isClosed vanish
  have fixed := closedKernel_extended_seed_integral_of_compact_mass e a he ha ν μ prob
    masses g cg compact
  let F i := (e i).extend (f i) 0
  let G i := (e i).extend g 0
  have diff : Tendsto (fun i => ∫ y, F i y - G i y ∂ν i) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε pos
    have near := Metric.tendstoUniformlyOn_iff.mp
      (tendstoLocallyUniformly_iff_forall_isCompact.mp conv C hc) (ε/2) (half_pos pos)
    filter_upwards [prob,near,zero] with i pi ni zi
    let : IsProbabilityMeasure (ν i) := pi
    have cap (y : Y) : ‖F i y - G i y‖ ≤ ε/2 := by
      by_cases hit : y ∈ range (e i)
      · obtain ⟨x,rfl⟩ := hit
        simp only [F,G,(he i).injective.extend_apply,Real.norm_eq_abs]
        by_cases hx : x ∈ C
        · simpa only [Real.dist_eq,abs_sub_comm] using (ni x hx).le
        · simpa only [zi x hx,vanish x hx,sub_self,abs_zero] using (half_pos pos).le
      · simpa only [F,G,extend_apply' _ _ _ hit,sub_self,norm_zero] using (half_pos pos).le
    have hb := norm_integral_le_of_norm_le_const (μ := ν i) (Eventually.of_forall cap)
    rw [probReal_univ,mul_one] at hb
    simpa only [dist_zero_right] using hb.trans_lt (half_lt_self pos)
  have combined := diff.add fixed
  rw [zero_add] at combined
  apply combined.congr'
  filter_upwards [prob,reg,zero] with i pi fi zi
  let : IsProbabilityMeasure (ν i) := pi
  have fs := closedKernel_integrable_extended_compact_seed _ (he i) _ fi
    (HasCompactSupport.intro' hc hc.isClosed zi) (ν i)
  have gs := closedKernel_integrable_extended_compact_seed _ (he i) _ cg compact (ν i)
  rw [integral_sub fs gs,sub_add_cancel]

end RicciFlow.VolumeDichotomy
