/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
import RicciFlow.MeasureTheory.Measure.CouplingMap

/-! # Transporting compact-window comparisons to the physical source

Only times embedded in the original correspondence and present in the new
source need embeddings. A source may therefore acquire a terminal slice
and lose its left endpoint. On a compact window eventually contained in the
new domains one retains the same exceptional sets and comparison radii.
-/

noncomputable section
open Set Filter MeasureTheory Bamler Function
open scoped ENNReal NNReal Topology
universe u v w
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I J : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)}
  {G : ∀ i, MetricFlow.{u} (J i)} {A : Set ℝ} (C : Correspondence.{u, v} F A)

/-- Actual slice isometries and their intertwining equations for backward
kernels on the shared embedded time sets. -/
structure SliceTransport (G : ∀ i, MetricFlow.{u} (J i)) where
  e : ∀ i (t : ↥(C.times i ∩ J i)),
    (F i).Slice ⟨t, C.subset_domain i t.2.1⟩ ≃ᵢ (G i).Slice ⟨t, t.2.2⟩
  kernel : ∀ i (s t : ↥(C.times i ∩ J i)) (h : s ≤ t) x,
    ((F i).kernel ⟨s, C.subset_domain i s.2.1⟩ ⟨t, C.subset_domain i t.2.1⟩ h x).map (e i s) =
      (G i).kernel ⟨s, s.2.2⟩ ⟨t, t.2.2⟩ h (e i t x)

namespace SliceTransport
variable {C} (T : C.SliceTransport G)

/-- Use the same ambient spaces and precompose the embeddings by the
inverse physical slice maps. No endpoint extension of an embedding is needed. -/
def correspondence : Correspondence.{u, v} G A where
  Space := C.Space
  metric := C.metric
  times i := C.times i ∩ J i
  subset_domain _ := inter_subset_right
  subset_ambient i := inter_subset_left.trans (C.subset_ambient i)
  embedding i t := C.embedding i ⟨t, t.2.1⟩ ∘ (T.e i t).symm
  isometry_embedding i t := (C.isometry_embedding i ⟨t, t.2.1⟩).comp (T.e i t).symm.isometry

private theorem embedded_kernel (i : ι) (s t : ↥(C.times i ∩ J i)) (h : s ≤ t)
    (x : (F i).Slice ⟨t, C.subset_domain i t.2.1⟩) :
    (((G i).kernelProbability ⟨s, s.2.2⟩ ⟨t, t.2.2⟩ h (T.e i t x)).map
        (T.correspondence.embedding i s)) =
      (((F i).kernelProbability ⟨s, C.subset_domain i s.2.1⟩ ⟨t, C.subset_domain i t.2.1⟩ h x).map
        (C.embedding i ⟨s, s.2.1⟩)) := by
  apply Subtype.ext
  change ((G i).kernel _ _ h (T.e i t x)).map (T.correspondence.embedding i s) =
    ((F i).kernel _ _ h x).map (C.embedding i ⟨s, s.2.1⟩)
  rw [← T.kernel i s t h x, Measure.map_map (T.correspondence.measurable_embedding i s)
    (T.e i s).continuous.measurable]
  congr 1
  funext z
  exact congrArg (C.embedding i ⟨s, s.2.1⟩) ((T.e i s).symm_apply_apply z)

private abbrev oldTime {i j : ι} (t : T.correspondence.commonTimes i j) : C.commonTimes i j :=
  ⟨t, t.2.1.1, t.2.2.1⟩

private theorem cost (i j : ι) (s t : T.correspondence.commonTimes i j) (h : s ≤ t)
    (z : (F i).Slice (C.leftTime i j (T.oldTime t)) ×
      (F j).Slice (C.rightTime i j (T.oldTime t))) :
    T.correspondence.kernelTransportCost i j s t h
        (T.e i ⟨t, t.2.1⟩ z.1, T.e j ⟨t, t.2.2⟩ z.2) =
      C.kernelTransportCost i j (T.oldTime s) (T.oldTime t) h z := by
  exact congrArg₂ ProbabilityMeasure.wassersteinOnePrimal
    (T.embedded_kernel i ⟨s, s.2.1⟩ ⟨t, t.2.1⟩ h z.1)
    (T.embedded_kernel j ⟨s, s.2.2⟩ ⟨t, t.2.2⟩ h z.2)

variable (μ : ∀ i, (F i).ConjugateHeatFlow) (ν : ∀ i, (G i).ConjugateHeatFlow)
  (hμ : ∀ i (t : ↥(C.times i ∩ J i)),
    ((μ i).probability ⟨t, C.subset_domain i t.2.1⟩).toMeasure.map (T.e i t) =
      ((ν i).probability ⟨t, t.2.2⟩).toMeasure)

/-- On a window contained in both new domains, each original comparison
gives an actual comparison in the new common correspondence at the same radius. -/
def comparison {i j : ι} {L Z : Set ℝ} (hi : C.times i ∩ L ⊆ J i)
    (hj : C.times j ∩ L ⊆ J j) {r : ℝ}
    (B : (C.restrictTime (inter_subset_left : A ∩ L ⊆ A)).AdmissibleComparison
      i j (μ i) (μ j) Z r) :
    (T.correspondence.restrictTime (inter_subset_left : A ∩ L ⊆ A)).AdmissibleComparison
      i j (ν i) (ν j) Z r := by
  let U := (A ∩ L) \ B.exceptional
  let ti (s : U) : ↥(C.times i ∩ J i) := ⟨s, (B.defined s.2).1.1, hi ⟨(B.defined s.2).1.1, s.2.1.2⟩⟩
  let tj (s : U) : ↥(C.times j ∩ J j) := ⟨s, (B.defined s.2).2.1, hj ⟨(B.defined s.2).2.1, s.2.1.2⟩⟩
  have hd : U ⊆ (T.correspondence.restrictTime
      (inter_subset_left : A ∩ L ⊆ A)).commonTimes i j :=
    fun t ht => ⟨⟨(ti ⟨t, ht⟩).2, ht.1⟩, ⟨(tj ⟨t, ht⟩).2, ht.1⟩⟩
  refine {
    positive := B.positive
    exceptional := B.exceptional
    measurable_exceptional := B.measurable_exceptional
    exceptional_subset := B.exceptional_subset
    retained := B.retained
    defined := hd
    coupling := fun t => (B.coupling t).map (Prod.map (T.e i (ti t)) (T.e j (tj t)))
    isCoupling := ?_
    volume_le := B.volume_le
    kernel_cost_le := ?_ }
  · intro t
    have h := (B.isCoupling t).map (T.e i (ti t)).continuous.measurable
      (T.e j (tj t)).continuous.measurable
    rw [hμ i (ti t), hμ j (tj t)] at h
    exact h
  · intro s t hst
    let sr : T.correspondence.commonTimes i j := ⟨s, (ti s).2, (tj s).2⟩
    let tr : T.correspondence.commonTimes i j := ⟨t, (ti t).2, (tj t).2⟩
    change (∫⁻ z, T.correspondence.kernelTransportCost i j sr tr hst z
      ∂(B.coupling t).map (Prod.map (T.e i (ti t)) (T.e j (tj t)))) ≤ _
    rw [lintegral_map (T.correspondence.measurable_kernelTransportCost i j sr tr hst)
      ((T.e i (ti t)).continuous.measurable.prodMap (T.e j (tj t)).continuous.measurable)]
    exact (lintegral_congr (fun z => T.cost i j sr tr hst z)).le.trans (B.kernel_cost_le s t hst)

include hμ in
/-- The true infimum over comparisons cannot increase on such a window. -/
theorem fDistanceWithin_le {i j : ι} {L Z : Set ℝ} (hi : C.times i ∩ L ⊆ J i)
    (hj : C.times j ∩ L ⊆ J j) :
    (T.correspondence.restrictTime (inter_subset_left : A ∩ L ⊆ A)).fDistanceWithin
        i j (ν i) (ν j) Z ≤
      (C.restrictTime (inter_subset_left : A ∩ L ⊆ A)).fDistanceWithin i j (μ i) (μ j) Z :=
  le_fDistanceWithin fun _ B => fDistanceWithin_le_of_comparison (T.comparison μ ν hμ hi hj B)

end SliceTransport
namespace SliceTransport
variable {I₀ J₀ : Option ℕ → Set ℝ} {P : ∀ i, MetricFlowPair.{u} (I₀ i)}
  {G₀ : ∀ i, MetricFlow.{u} (J₀ i)}
  {C₀ : Correspondence.{u, v} (fun i => (P i).flow) A}

/-- The compact-window distance hypothesis of Bamler III on the full source
flow (including its terminal slice) follows from the original pair limit.
Each finite window need only survive the moving left truncation eventually. -/
theorem tendsto_fDistanceWithin_on_compacts (T : C₀.SliceTransport G₀)
    (ν : ∀ i, (G₀ i).ConjugateHeatFlow)
    (hμ : ∀ i (t : ↥(C₀.times i ∩ J₀ i)),
      ((P i).conjugate.probability ⟨t, C₀.subset_domain i t.2.1⟩).toMeasure.map (T.e i t) =
        ((ν i).probability ⟨t, t.2.2⟩).toMeasure)
    (hc : MetricFlowPair.ConvergesWithinOnCompacts P C₀ ∅)
    (h₀ : C₀.times none ⊆ J₀ none)
    (hwin : ∀ a b, Icc a b ⊆ I₀ none → ∀ᶠ n in atTop, Icc a b ⊆ J₀ (some n)) :
    ∀ a b, Icc a b ⊆ I₀ none →
      Tendsto (fun n => (T.correspondence.restrictTime
        (inter_subset_left : A ∩ Icc a b ⊆ A)).fDistanceWithin (some n) none
          (ν (some n)) (ν none) ∅) atTop (𝓝 0) := by
  intro a b hab
  have hold := (hc a b hab).2.2
  simp only [empty_inter] at hold
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hold
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hwin a b hab] with n hn
  exact T.fDistanceWithin_le (fun i => (P i).conjugate) ν hμ
    (inter_subset_right.trans hn) (inter_subset_left.trans h₀)

end SliceTransport
end Bamler.MetricFlow.Correspondence
