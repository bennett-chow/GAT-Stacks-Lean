/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceZeroDimMassPos
import RicciFlow.Bamler.MetricFlow.Lemma923MapSliceExamples
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationShrink
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationUnconditional

/-!
# Lemma 9.23 in dimension `0`: examples for the mass input

Non-vacuity and use of `SmoothConvergenceZeroDimMassPos` (Bamler, *Compactness theory of the space
of super Ricci flows*, Inventiones 2023, Section 9.4, proof of Lemma 9.23, Claim 9.23.3 for
`n = 0`), with the conclusions used.

- **`pointRealization`.** The `0`-dimensional realization of `Lemma923MapRealizationExamples`
  satisfies `Realization.MassPos` by `Realization.massPos_of_dim_eq_zero`, from the dimension of
  its charts alone. Air's `Lemma923Map.Examples.pointRealization_massPos` proves the same
  proposition directly from the slices being `PUnit`. The pinned form
  `massPos_of_exists_regularChart_dim_eq_zero` applies through the chart `onePointChart` at the
  base point, and `exists_limitMap_of_dim_eq_zero` gives its limit maps.
- **An abstract consumer.** For every realization whose charts have dimension `0`: the limit maps
  exist on a nonempty countable dense set of good times and are injective; every restriction to a
  further subsequence and every shrinking to a smaller window and neighbourhood has limit maps too.
- **The witness.** For the dimension `n` and subsequence `φ₀` of `Witness.exists_dim_realization`:
  if `n = 0`, every realization along `φ₀` has limit maps
  (`exists_limitMap_of_idx_mem_range_dim_eq_zero`, fed by the chart data of dimension `0`), not
  only the realization that `Witness.exists_dim_realization` returns (for which
  `Witness.exists_dim_realization_limitMap` states it).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.ZeroDimMassPosExamples

open Lemma923Map

/-! ### `pointRealization` -/

section Point

open Lemma923Map.Examples

/-- **`MassPos` for `pointRealization` from dimension `0` alone** (`massPos_of_dim_eq_zero`; its
charts `onePointChart` have dimension `0` by definition). -/
example : pointRealization.MassPos :=
  pointRealization.massPos_of_dim_eq_zero fun _ => rfl

/-- **The pinned form on `pointRealization`**: the chart `onePointChart` of dimension `0` passes
through the base point `x_k`, so `massPos_of_exists_regularChart_dim_eq_zero` applies. -/
example : pointRealization.MassPos :=
  pointRealization.massPos_of_exists_regularChart_dim_eq_zero <| Eventually.of_forall fun k =>
    let ⟨_, hb⟩ := pointRealization.base k
    ⟨onePointChart, rfl, _, hb⟩

/-- **The limit maps of `pointRealization` exist** (`exists_limitMap_of_dim_eq_zero`). -/
example : Nonempty (LimitMap pointRealization) :=
  pointRealization.exists_limitMap_of_dim_eq_zero fun _ => rfl

/-- **The limit maps of `pointRealization` along the identity subsequence**
(`exists_limitMap_of_idx_mem_range_dim_eq_zero` with `φ₀ = id`, the chart `onePointChart` through
the base point). -/
example : Nonempty (LimitMap pointRealization) :=
  pointRealization.exists_limitMap_of_idx_mem_range_dim_eq_zero (φ₀ := id)
    (fun j => let ⟨_, hb⟩ := pointRealization.base j; ⟨onePointChart, rfl, _, hb⟩)
    (Eventually.of_forall fun k => ⟨k, rfl⟩)

end Point

/-! ### An abstract consumer -/

section Abstract

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}

/-- **Limit maps of a `0`-dimensional realization**: on a nonempty countable dense set of good
times, each injective (they are embeddings). The set is nonempty because its closure contains the
window, which contains `t(x_∞)`. -/
example {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime} (D : Realization P C J H L τ xInf xs)
    (hdim : ∀ k, (D.chart k).dim = 0) :
    ∃ Φ : LimitMap D, Φ.Q.Countable ∧ Φ.Q.Nonempty ∧
      ∀ w (hw : w ∈ Φ.Q), Function.Injective (Φ.map w hw) := by
  obtain ⟨Φ⟩ := D.exists_limitMap_of_dim_eq_zero hdim
  refine ⟨Φ, Φ.countable_Q, ?_, fun w hw => (Φ.isEmbedding w hw).injective⟩
  by_contra hQ
  have h0 := Φ.dense D.time_mem
  rw [not_nonempty_iff_eq_empty.1 hQ, closure_empty] at h0
  exact h0

/-- **Restrictions of a `0`-dimensional realization have limit maps**: along every further
subsequence `ρ` the charts are still `0`-dimensional. -/
example {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime} (D : Realization P C J H L τ xInf xs)
    (hdim : ∀ k, (D.chart k).dim = 0) (ρ : ℕ → ℕ) (hρ : StrictMono ρ) :
    Nonempty (LimitMap (D.restrict ρ hρ)) :=
  (D.restrict ρ hρ).exists_limitMap_of_dim_eq_zero fun k => hdim (ρ k)

/-- **Shrinkings of a `0`-dimensional realization have limit maps**: on every smaller window
`(lo', hi') ∋ t(x_∞)` and open neighbourhood `space'` of the centre, the charts are those of `D`.
The mass input is proved for the shrunken realization directly; no transfer of `MassPos` along the
shrinking is needed. -/
example {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime} (D : Realization P C J H L τ xInf xs)
    (hdim : ∀ k, (D.chart k).dim = 0) (lo' hi' : ℝ) (hlo : D.lo ≤ lo') (hhi : hi' ≤ D.hi)
    (hT : (xInf.time : ℝ) ∈ Ioo lo' hi') (space' : Set L.domain) (hopen : IsOpen space')
    (hsub : space' ⊆ D.space) (hc : (⟨L.center, L.center_mem⟩ : L.domain) ∈ space') :
    Nonempty (LimitMap (D.shrink lo' hi' hlo hhi hT space' hopen hsub hc)) :=
  (D.shrink lo' hi' hlo hhi hT space' hopen hsub hc).exists_limitMap_of_dim_eq_zero hdim

variable {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P}

/-- **What an answer `n = 0` of `Witness.exists_dim_realization` covers.** In the setting of
Section 9.4, for a witness `w` with `t(x_∞) < sup I^∞`, take the dimension `n` and the subsequence
`φ₀` of the chart data of `Witness.exists_dim_realization`. If `n = 0`, every realization of the
witness points along `φ₀` (its subsequence takes values in `φ₀`) has limit maps: the chart data
put the points `x_{φ₀ j}` on regular charts of dimension `0`. -/
example (hS : Setting P C J H) (w : Witness C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ n : ℕ, ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧
      (n = 0 → ∀ D : Realization P C J H L τ xInf w.point, (∀ k, D.idx k ∈ range φ₀) →
        Nonempty (LimitMap D)) := by
  obtain ⟨n, ⟨_, _, -, -, φ₀, hφ₀, hch⟩, -⟩ := w.exists_dim_realization hS hlt
  refine ⟨n, φ₀, hφ₀, fun hn D hidx =>
    D.exists_limitMap_of_idx_mem_range_dim_eq_zero (fun j => ?_) (Eventually.of_forall hidx)⟩
  obtain ⟨ψ, hψ, _, _, hpt, -⟩ := hch j
  exact ⟨ψ, hψ.trans hn, _, hpt⟩

end Abstract

end Bamler.MetricFlow.SmoothConvergence.ZeroDimMassPosExamples

end
