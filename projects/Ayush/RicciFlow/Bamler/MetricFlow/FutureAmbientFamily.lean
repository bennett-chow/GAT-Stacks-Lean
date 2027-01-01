/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.AmbientFamily
import RicciFlow.Bamler.MetricFlow.FutureMomentLimits
import RicciFlow.Bamler.MetricFlow.FutureTerminalBounds
import RicciFlow.Bamler.MetricFlow.KernelAmbientVanishingCost
import RicciFlow.MeasureTheory.WassersteinOne.KernelAmbientCost
import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Analysis.SpecificLimits.Basic
/-! # One pairwise ambient family before all future terminal probabilities
The decreasing times approach a genuinely missing time. A reference conjugate
flow selects the geometry; every finite-variance future terminal probability
has vanishing pair costs in that same geometry. No support hypothesis appears.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
/-- Decreasing old times approaching a missing time produce one family of
reference good sets and actual ordered pairwise ambients, with vanishing
exceptional mass and gluing error. -/
theorem ConjugateHeatFlow.exists_ambient_family_of_antitone_missing_time
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (ν : F.ConjugateHeatFlow)
    (hfin : ∀ t, metricVariance (ν.probability t : Measure (F.Slice t))
      (ν.probability t) ≠ ∞)
    {s : ℕ → I} (hs : Antitone s) {a : ℝ} (haI : a ∉ I)
    (ht : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 a)) :
    ∃ δ : ℕ × ℕ → ℝ, (∀ p, 0 < δ p) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∃ W : ∀ p : ℕ × ℕ, Set (F.Slice (s (min p.1 p.2))),
        (∀ p, IsClosed (W p) ∧
          (ν.probability (s (min p.1 p.2)) : Measure (F.Slice (s (min p.1 p.2))))
            (W p)ᶜ ≤ ENNReal.ofReal (δ p)) ∧
        ∃ e : ∀ p : ℕ × ℕ,
            Metric.CommonEmbedding (F.Slice (s (max p.1 p.2))) (F.Slice (s (min p.1 p.2))),
          ∀ p x y, y ∈ W p → ENNReal.ofReal (dist ((e p).left x) ((e p).right y)) ≤
            wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
              (F.kernelProbability (s (max p.1 p.2)) (s (min p.1 p.2))
                (hs min_le_max) y) + ENNReal.ofReal (δ p) := by
  obtain ⟨_, _, _, _, _, hm⟩ :=
    ν.exists_tendsto_variance_mean_of_antitone F hF ν hfin hs ht
  have hmin : Tendsto (fun p : ℕ × ℕ => min p.1 p.2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    exact eventually_atTop.mpr ⟨(N, N), fun p hp => le_min hp.1 hp.2⟩
  have hmax : Tendsto (fun p : ℕ × ℕ => max p.1 p.2) atTop atTop :=
    tendsto_atTop_mono (fun p => min_le_max) hmin
  have ha : ∀ n, a < (s n : ℝ) := by
    intro n
    have hn := (show Antitone (fun n => (s n : ℝ)) from hs).le_of_tendsto ht n
    exact lt_of_le_of_ne hn (fun he => haI (he ▸ (s n).property))
  have hacc : ∀ δ : ℝ, 0 < δ → ∃ T : I, a < T ∧ (T : ℝ) < a + δ := by
    intro δ hδ
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (by linarith : a < a + δ))).exists
    exact ⟨s n, ha n, hn⟩
  let lo (p : ℕ × ℕ) := s (max p.1 p.2)
  let hi (p : ℕ × ℕ) := s (min p.1 p.2)
  have horder (p : ℕ × ℕ) : lo p ≤ hi p := hs min_le_max
  have hmass : ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 → ∃ b : Ioo (0 : ℝ) 1,
      ∀ᶠ p : ℕ × ℕ in atTop, ENNReal.ofReal (b : ℝ) ≤
        Compactness.massDistribution (ν.probability (hi p)) 1 ζ := by
    intro ζ hζ hζ1
    exact ν.eventually_massDistribution_pos_of_right_accumulation
      F hF hζ hζ1 hacc hfin atTop hi (ht.comp hmin)
  have htime : Tendsto (fun p : ℕ × ℕ => (hi p : ℝ) - lo p) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using (ht.comp hmin).sub (ht.comp hmax)
  have hmean : Tendsto (fun p : ℕ × ℕ =>
      (metricMeanDistance (ν.probability (hi p) : Measure (F.Slice (hi p)))
        (ν.probability (hi p))).toReal -
      (metricMeanDistance (ν.probability (lo p) : Measure (F.Slice (lo p)))
        (ν.probability (lo p))).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using (hm.comp hmin).sub (hm.comp hmax)
  apply ν.exists_ambient_family_of_mass_bound F hF atTop lo hi horder
    (Eventually.of_forall fun p =>
      metricMeanDistance_ne_top_of_metricVariance_ne_top _ _ (hfin (hi p)))
    hmass htime hmean
    (fun p => ENNReal.ofReal (1 / (p.1 + 1 : ℝ)))
    (fun p => (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  have hfst : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat.comp hfst)
end Bamler.MetricFlow
namespace Bamler.MetricFlow
/-- One pairwise ambient family is chosen before every strictly future terminal
time and finite-variance terminal probability. Any probability sequence equal
to its backward evolution once the slice time is below that terminal time has
vanishing pair costs. Values before entering that backward domain are arbitrary. -/
theorem ConjugateHeatFlow.exists_future_ambient_for_terminal_probabilities
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (ν : F.ConjugateHeatFlow)
    (hfin : ∀ t, metricVariance (ν.probability t : Measure (F.Slice t))
      (ν.probability t) ≠ ∞)
    {s : ℕ → I} (hs : Antitone s) {a : ℝ} (haI : a ∉ I)
    (ht : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 a)) :
    ∃ e : ∀ p : ℕ × ℕ,
        Metric.CommonEmbedding (F.Slice (s (max p.1 p.2))) (F.Slice (s (min p.1 p.2))),
      ∀ (T : I), a < (T : ℝ) → ∀ μT : ProbabilityMeasure (F.Slice T),
        metricVariance (μT : Measure (F.Slice T)) μT ≠ ∞ →
        ∀ μ : ∀ n, ProbabilityMeasure (F.Slice (s n)),
        (∀ n (hn : s n ≤ T), (μ n : Measure (F.Slice (s n))) =
          F.kernel (s n) T hn ∘ₘ (μT : Measure (F.Slice T))) →
        Tendsto (fun p : ℕ × ℕ => (e p).cost (μ (max p.1 p.2)) (μ (min p.1 p.2)))
          atTop (𝓝 0) := by
  obtain ⟨δ, _, hδ, W, hW, e, he⟩ :=
    ν.exists_ambient_family_of_antitone_missing_time F hF hfin hs haI ht
  refine ⟨e, fun T haT μT hμT μ hrep => ?_⟩
  have hmin : Tendsto (fun p : ℕ × ℕ => min p.1 p.2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    exact eventually_atTop.mpr ⟨(N, N), fun p hp => le_min hp.1 hp.2⟩
  have hmax : Tendsto (fun p : ℕ × ℕ => max p.1 p.2) atTop atTop :=
    tendsto_atTop_mono (fun p => min_le_max) hmin
  let lo (p : ℕ × ℕ) := s (max p.1 p.2)
  let hi (p : ℕ × ℕ) := s (min p.1 p.2)
  have horder (p : ℕ × ℕ) : lo p ≤ hi p := hs min_le_max
  have htHi : Tendsto (fun p : ℕ × ℕ => (hi p : ℝ)) atTop (𝓝 a) := ht.comp hmin
  obtain ⟨V, hV⟩ := F.eventually_variance_le_of_future_representation hF T μT hμT
    atTop hi (fun p => μ (min p.1 p.2)) (fun p hp => hrep _ hp) haT htHi
  have hν : Tendsto (fun p : ℕ × ℕ =>
      (ν.probability (hi p) : Measure (F.Slice (hi p))) (W p)ᶜ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal hδ) (fun _ => bot_le) (fun p => (hW p).2)
  have hμ := F.tendsto_event_zero_of_future_representation ν T μT atTop hi
    (fun p => μ (min p.1 p.2)) (fun p hp => hrep _ hp) haT htHi
    (fun p => (W p)ᶜ) (fun p => (hW p).1.measurableSet.compl) hν
  have htime : Tendsto (fun p : ℕ × ℕ => (hi p : ℝ) - lo p) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using (ht.comp hmin).sub (ht.comp hmax)
  have hcost := F.tendsto_kernel_ambient_cost_of_vanishing_bad_mass hF atTop lo hi horder
    (fun p => μ (min p.1 p.2)) hV htime δ hδ W hμ e he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcost
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [htHi.eventually (gt_mem_nhds haT)] with p hp
  have hhi : hi p ≤ T := hp.le
  have hlo : lo p ≤ T := (horder p).trans hhi
  have hback : (μ (max p.1 p.2) : Measure (F.Slice (lo p))) =
      F.kernel (lo p) (hi p) (horder p) ∘ₘ
        (μ (min p.1 p.2) : Measure (F.Slice (hi p))) := by
    rw [hrep _ hlo, hrep _ hhi, Measure.comp_assoc, F.kernel_comp]
  exact wassersteinOnePrimal_map_le_kernel_cost
    (μ (max p.1 p.2)) (μ (min p.1 p.2)) (F.kernel (lo p) (hi p) (horder p)) hback
    (e p).isometry_left (e p).isometry_right
end Bamler.MetricFlow
