/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMaximalCharacteristicTransportOnSurvivingCharts
import Mathlib.Topology.Compactness.Lindelof

/-! # Local transport on the source time slice gives domination on the surviving domain -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [MeasurableSpace M]


/-- Local transport laws near each survivor of the embedded source slice suffice for
the maximal-flow domination in the cutoff-loss estimate. The source measure may be
singular in spacetime, and no mass of the nonsurviving set is prescribed. -/
theorem maximal_characteristic_transport_le_of_local_slice_laws
    (Z : (p : M) → TangentSpace I p)
    (smooth : ContMDiff I I.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle I M)))
    (μ ν : Measure M) (r : ℝ)
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (e : X → M) (me : MeasurableEmbedding e) (source : ∀ᵐ z ∂μ, z ∈ range e)
    (localLaw : ∀ x : X, r ∈ maximalIntegralCurveInterval Z (e x) →
      ∃ U : Opens X, x ∈ U ∧ (∀ y : U, r ∈ maximalIntegralCurveInterval Z (e y.val)) ∧
        ∃ j : U → M, MeasurableEmbedding j ∧ (∀ y, maximalIntegralCurve Z (e y.val) r = j y) ∧
          (μ.comap (e ∘ (Subtype.val : U → X))).map j = ν.restrict (range j)) :
    (μ.restrict {z | r ∈ maximalIntegralCurveInterval Z z}).map
      (fun z => maximalIntegralCurve Z z r) ≤ ν := by
  classical
  let D := {x : X | r ∈ maximalIntegralCurveInterval Z (e x)}
  by_cases hd : D.Nonempty
  · choose U atPoint survive j mj endpoint law using fun x : D => localLaw x.val x.property
    obtain ⟨T, count, cover⟩ := (HereditarilyLindelofSpace.isLindelof D).elim_countable_subcover
      (fun x : D => (U x : Set X)) (fun x => (U x).isOpen)
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, atPoint ⟨x, hx⟩⟩)
    obtain ⟨x, hx⟩ := hd
    obtain ⟨b, hb⟩ := mem_iUnion.mp (cover hx)
    obtain ⟨ib, _⟩ := mem_iUnion.mp hb
    let : Nonempty T := ⟨⟨b, ib⟩⟩
    let : Countable T := count.to_subtype
    obtain ⟨index, onto⟩ := exists_surjective_nat T
    let patch (n : ℕ) := U (index n).val
    let src (n : ℕ) := e ∘ (Subtype.val : patch n → X)
    let dst (n : ℕ) := j (index n).val
    have entire : ∀ᵐ z ∂μ, r ∈ maximalIntegralCurveInterval Z z → z ∈ ⋃ n, range (src n) := by
      filter_upwards [source] with z hz
      obtain ⟨y, rfl⟩ := hz
      intro hy
      obtain ⟨v, hv⟩ := mem_iUnion.mp (cover hy)
      obtain ⟨iv, mem⟩ := mem_iUnion.mp hv
      obtain ⟨n, en⟩ := onto ⟨v, iv⟩
      have vp : y ∈ patch n := by change y ∈ U (index n).val; rw [en]; exact mem
      exact mem_iUnion.mpr ⟨n, ⟨y, vp⟩, rfl⟩
    rw [maximal_characteristic_restricted_transport_of_chart_laws Z smooth μ ν r src dst
      (fun n => me.comp (MeasurableEmbedding.subtype_coe (patch n).isOpen.measurableSet))
      (fun n => mj (index n).val) (fun n => survive (index n).val) entire
      (fun n => endpoint (index n).val) (fun n => law (index n).val)]
    exact Measure.restrict_le_self
  · have empty : {z | r ∈ maximalIntegralCurveInterval Z z}ᶜ ∈ ae μ := by
      filter_upwards [source] with z hz
      obtain ⟨x, rfl⟩ := hz
      exact fun alive => hd ⟨x, alive⟩
    rw [Measure.restrict_eq_zero.mpr (compl_mem_ae_iff.mp empty), Measure.map_zero]
    exact bot_le

end RicciFlow.VolumeDichotomy
