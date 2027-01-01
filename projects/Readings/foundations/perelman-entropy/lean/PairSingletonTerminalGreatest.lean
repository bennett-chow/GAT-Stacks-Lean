/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairSingletonTerminalExtension

/-!
# Journal Remark 5.9 at the greatest time

Journal Remark 5.9 (p. 1192) concerns the greatest time `t_max = max I`. The one-point extension
theorems of `PairSingletonTerminalExtension` take a hypothesis that every actual time of the
pair precedes the new time `a`. When `a` is the greatest element of `I` and the pair lives over
`I \ {a}`, this hypothesis is automatic (`MetricFlowPair.lt_of_mem_times_of_isGreatest`). The
wrappers below state the source case directly with `IsGreatest I a`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

universe u

namespace Bamler.MetricFlowPair

open MetricFlow

variable {I : Set ℝ} {a : ℝ}

/-- Every actual time of a pair over `I \ {a}` precedes the greatest time `a` of `I`. -/
theorem lt_of_mem_times_of_isGreatest (ha : IsGreatest I a) (Q : MetricFlowPair.{u} (I \ {a}))
    {t : ℝ} (ht : t ∈ Q.times) : t < a :=
  lt_of_le_of_ne (ha.2 (Q.subset ht).1) (Q.subset ht).2

/-- The time set is recovered from its greatest time and the remaining times. -/
private theorem subset_insert_sdiff (I : Set ℝ) (a : ℝ) : I ⊆ insert a (I \ {a}) := fun t ht => by
  by_cases h : t = a
  · exact Or.inl h
  · exact Or.inr ⟨ht, h⟩

/-- **Journal Remark 5.9, one-point extension at the greatest time.** A metric flow pair `Q`
over `I \ {a}`, where `a = max I`, extends to a pair over `I` with a singleton slice at `a`,
whose restriction to `I \ {a}` is almost-always isometric to `Q`, preserving variances. The
extension is `H`-concentrated exactly when `Q` is and `Var(μ_t) ≤ H (a - t)` for every actual
time `t`. -/
theorem exists_singletonExtension_of_isGreatest (ha : IsGreatest I a)
    (Q : MetricFlowPair.{u} (I \ {a})) :
    ∃ P : MetricFlowPair.{u} I, P.times = insert a Q.times ∧ P.HasSingletonSlice a ∧
      (∃ φ : AEIsometry Q (P.restrict (sdiff_subset : I \ {a} ⊆ I)), φ.times = Q.times) ∧
      (∀ (t : ℝ) (ht : t ∈ Q.times) (htP : t ∈ P.times),
        P.conjugate.variance ⟨t, htP⟩ = Q.conjugate.variance ⟨t, ht⟩) ∧
      ∀ H : ℝ≥0, P.flow.IsHConcentrated H ↔ Q.flow.IsHConcentrated H ∧
        ∀ t : Q.times, Q.conjugate.variance t ≤ ENNReal.ofReal ((H : ℝ) * (a - t)) :=
  exists_singletonExtension Q a (fun _ ht => lt_of_mem_times_of_isGreatest ha Q ht) sdiff_subset
    (subset_insert_sdiff I a) ha.1

/-- **Journal Remark 5.9 with condition (5.2) at the greatest time.** If `Q` over `I \ {a}`,
with `a = max I`, is `H`-concentrated, `a` is an actual left limit time of `Q`, and
`lim_{t ↗ a} Var(μ_t) = 0`, then the one-point extension is `H`-concentrated. -/
theorem exists_concentrated_singletonExtension_of_isGreatest (ha : IsGreatest I a)
    (Q : MetricFlowPair.{u} (I \ {a})) {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H)
    [NeBot (comap (Subtype.val : Q.times → ℝ) (𝓝[<] a))]
    (hlim : Tendsto (fun t : Q.times => Q.conjugate.variance t)
      (comap Subtype.val (𝓝[<] a)) (𝓝 0)) :
    ∃ P : MetricFlowPair.{u} I, P.times = insert a Q.times ∧ P.HasSingletonSlice a ∧
      (∃ φ : AEIsometry Q (P.restrict (sdiff_subset : I \ {a} ⊆ I)), φ.times = Q.times) ∧
      P.flow.IsHConcentrated H :=
  exists_concentrated_singletonExtension Q a (fun _ ht => lt_of_mem_times_of_isGreatest ha Q ht)
    sdiff_subset (subset_insert_sdiff I a) ha.1 hH hlim

/-- **Journal Remark 5.9, conflation at the greatest time.** Any two metric flow pairs over
`I \ {a}`, with `a = max I`, have one-point extensions over `I` with singleton slices at `a`,
and the F-distance of the extensions, retaining `a` or not, is the F-distance of the original
pairs. -/
theorem exists_singletonExtensions_fDistance_of_isGreatest (ha : IsGreatest I a)
    (Q₁ Q₂ : MetricFlowPair.{u} (I \ {a})) :
    ∃ P₁ P₂ : MetricFlowPair.{u} I, P₁.HasSingletonSlice a ∧ P₂.HasSingletonSlice a ∧
      fDistance P₁ P₂ {a} = fDistance Q₁ Q₂ ∅ ∧ fDistance P₁ P₂ ∅ = fDistance Q₁ Q₂ ∅ :=
  exists_singletonExtensions_fDistance ha.1 Q₁ Q₂
    (fun _ ht => lt_of_mem_times_of_isGreatest ha Q₁ ht)
    (fun _ ht => lt_of_mem_times_of_isGreatest ha Q₂ ht)

end Bamler.MetricFlowPair
