/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedMeasuredMarking
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedFutureRadius
import RicciFlow.Bamler.MetricFlow.TimeContinuityCriteria
import RicciFlow.Bamler.MetricFlow.SingletonConjugateFlow
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientUniverse

/-! # A measured diagonal from retained future times to an exceptional reference time -/
noncomputable section
open Set Filter MeasureTheory ProbabilityMeasure TopologicalSpace Metric Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u
namespace BryantBlueprint.SteadyTranslation

/-- Choose true physical samples through two measured limits while retaining every
prescribed finite family of eventual geometric observations. Neither the physical
nor the limiting correspondence is required to retain the reference time. -/
theorem exists_future_cost_diagonal (X : ℕ → ℕ → Type u) [∀ k n, MetricSpace (X k n)]
    [∀ k n, MeasurableSpace (X k n)] [∀ k n, BorelSpace (X k n)]
    (Y : ℕ → Type u) [∀ k, MetricSpace (Y k)] [∀ k, MeasurableSpace (Y k)] [∀ k, BorelSpace (Y k)]
    {Z : Type u} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : ∀ k n, ProbabilityMeasure (X k n)) (ν : ∀ k, ProbabilityMeasure (Y k))
    (ν₀ : ProbabilityMeasure Z)
    (hinner : ∀ k, Tendsto (fun n => gromovWassersteinOne (μ k n) (ν k)) atTop (𝓝 0))
    (hfuture : Tendsto (fun k => gromovWassersteinOne (ν k) ν₀) atTop (𝓝 0))
    (P : ℕ → ℕ → ℕ → Prop) (hP : ∀ m, ∀ᶠ k in atTop, ∀ᶠ n in atTop, P m k n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ n : ℕ → ℕ, (∀ k, k ≤ n k ∧ P k (σ k) (n k)) ∧
      ∃ e : ∀ k, CommonEmbedding (X (σ k) (n k)) Z,
        Tendsto (fun k => (e k).cost (μ (σ k) (n k)) ν₀) atTop (𝓝 0) := by
  let δ (m : ℕ) := ENNReal.ofReal (1 / ((m : ℝ)+1))
  have hδ (m : ℕ) : 0 < δ m := ENNReal.ofReal_pos.mpr (Nat.one_div_pos_of_nat (n := m))
  have hδ₀ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose L hL using fun m => eventually_atTop.mp
    ((hfuture.eventually_lt_const (hδ m)).and (hP m))
  let σ : ℕ → ℕ := Nat.rec (L 0) (fun k p => max (p+1) (L (k+1)))
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun k =>
    (Nat.lt_succ_self (σ k)).trans_le (le_max_left _ _)
  have hbound (m : ℕ) : L m ≤ σ m := by
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have hf (k : ℕ) := hL k (σ k) (hbound k)
  choose n hn hdata hcost using fun k =>
    ((eventually_ge_atTop k).and ((hf k).2.and ((hinner (σ k)).eventually_lt_const (hδ k)))).exists
  choose e he using fun k => (gromovWassersteinOne_lt_iff _ _).mp
    ((gromovWassersteinOne_triangle (μ (σ k) (n k)) (ν (σ k)) ν₀).trans_lt
      (ENNReal.add_lt_add (hcost k) (hf k).1))
  refine ⟨σ,hσ,n,fun k => ⟨hn k,hdata k⟩,e,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hδ₀.add hδ₀) (fun _ => bot_le) (fun k => (he k).le)

end BryantBlueprint.SteadyTranslation

namespace BryantBlueprint.PhysicalSourceSlabs
open Bamler.SmoothFlow
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
local notation "V" => ofConjugateHeatFlowSupport μ

set_option maxHeartbeats 850000 in
-- The closed-future restriction of the supported flow uses dependent slice carriers.
include D in
/-- The actual terminal-pole laws on future slices converge in Gromov–Wasserstein
distance to the law on a possibly exceptional time of the same physical tangent. -/
theorem RadiusAtlas.tendsto_future_slice_cost (s : (V).times)
    (hf : (V).flow.IsFutureContinuousAt s) (t : ℕ → (V).times) (hst : ∀ n, s ≤ t n)
    (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 (s : ℝ))) :
    Tendsto (fun n => gromovWassersteinOne ((V).conjugate.probability (t n))
      ((V).conjugate.probability s)) atTop (𝓝 0) := by
  let T : (V).times := ⟨0, mem_Iic.mpr le_rfl⟩
  let : Subsingleton ((V).flow.Slice T) := R.terminal.2
  have hfin (v : (V).times) : metricVariance (((V).conjugate.probability v).toMeasure)
      ((V).conjugate.probability v).toMeasure ≠ ∞ := by
    rw [(V).conjugate.probability_eq_kernel_of_subsingleton T p v v.2]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.pow_ne_top (edist_ne_top p p),ENNReal.ofReal_ne_top⟩)
      (D.setting.hConcentrated none v T v.2 p p)
  let J := (V).times ∩ Ici (s : ℝ)
  let hJI : J ⊆ (V).times := inter_subset_left
  let ν := (V).conjugate.restrict (V).flow hJI
  let s' : J := ⟨s,s.2,show (s : ℝ) ≤ s from le_rfl⟩
  let t' (n : ℕ) : J := ⟨t n,(t n).2,hst n⟩
  have hfin' (v : J) : metricVariance (ν.probability v).toMeasure (ν.probability v).toMeasure ≠ ∞ :=
    hfin _
  have hmean := hf J Subset.rfl s'.2 ν hfin'
  have hlim := ν.tendsto_gromovWassersteinOne_of_continuousAt_mean ((V).flow.restrict hJI)
    ((D.setting.hConcentrated none).restrict _ hJI) s' hfin' hmean
  exact hlim.comp (show Tendsto t' atTop (𝓝 s') from tendsto_subtype_rng.mpr ht)

end BryantBlueprint.PhysicalSourceSlabs
