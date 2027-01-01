/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.WindowTowerFlow
import RicciFlow.Bamler.MetricFlow.PairSingletonSlice

/-! # The distinguished measure and concentration of the glued metric flow -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Bamler.MetricFlow.MeasuredWindowTower
universe u
variable (T : MeasuredWindowTower.{u})

/-- The law in the same earliest carrying stage as the underlying fiber. -/
def probability (s : T.domain) : ProbabilityMeasure (T.Fiber s) :=
  (T.law (T.first s)).probability ⟨s, T.mem_first s⟩

theorem map_probability (s : T.domain) {n : ℕ} (hs : s.val ∈ T.times n) :
    (T.probability s : Measure (T.Fiber s)).map (T.identify s hs) =
      ((T.law n).probability ⟨s, hs⟩ : Measure ((T.flow n).Slice _)) :=
  T.between_law (T.first_le s hs) _

/-- The time-window identifications preserve the full conjugate flow. -/
def globalLaw : T.globalFlow.ConjugateHeatFlow where
  probability := T.probability
  reproduction s t hst := by
    let n := max (T.first s) (T.first t)
    have hs : s.val ∈ T.times n := T.increasing (le_max_left _ _) (T.mem_first s)
    have ht : t.val ∈ T.times n := T.increasing (le_max_right _ _) (T.mem_first t)
    apply (T.identify s hs).toHomeomorph.toMeasurableEquiv.measurableEmbedding.map_injective
    exact ((T.map_probability s hs).trans ((T.law n).reproduction ⟨s, hs⟩ ⟨t, ht⟩ hst)).trans
      (((T.map_kernel_comp s t hst hs ht _).trans (congrArg
        (fun ν => (T.flow n).kernel ⟨s, hs⟩ ⟨t, ht⟩ hst ∘ₘ ν) (T.map_probability t ht))).symm)

/-- The glued flow restricts, on the entire actual stage, to the original metric flow. -/
def stageIsometry (n : ℕ) : FlowIsometry
    (T.globalFlow.restrict (subset_iUnion T.times n)) (T.flow n) where
  slice t := T.identify ⟨t, mem_iUnion_of_mem n t.2⟩ t.2
  map_kernel s t hst x := T.map_kernel _ _ hst s.2 t.2 x

theorem global_concentrated {H : ℝ≥0} (hc : ∀ n, (T.flow n).IsHConcentrated H) :
    T.globalFlow.IsHConcentrated H := by
  intro s t hst x y
  let n := max (T.first s) (T.first t)
  have hs : s.val ∈ T.times n := T.increasing (le_max_left _ _) (T.mem_first s)
  have ht : t.val ∈ T.times n := T.increasing (le_max_right _ _) (T.mem_first t)
  exact ((T.stageIsometry n).isHConcentrated_iff H).mpr (hc n) ⟨s, hs⟩ ⟨t, ht⟩ hst x y

/-- A full-support measured representative on any ambient interval exhausted
up to a null set. -/
def pair {I : Set ℝ} (hI : T.domain ⊆ I) (hv : volume (I \ T.domain) = 0) :
    MetricFlowPair.{u} I where
  times := T.domain
  subset := hI
  null_compl := hv
  flow := T.globalFlow
  conjugate := T.globalLaw
  fullSupport s := T.full (T.first s) ⟨s, T.mem_first s⟩

end Bamler.MetricFlow.MeasuredWindowTower
