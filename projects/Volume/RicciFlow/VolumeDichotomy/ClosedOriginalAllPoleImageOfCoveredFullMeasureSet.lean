/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularKernelCore

/-! # Full-measure physical trajectories in the metric slice and every later heat law -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- A conull set on an embedded physical clock fiber gives a dense set in the
complete metric slice and has full transition mass for every later pole. The
property on the fiber may already quantify over all real trajectory times. -/
theorem closedSlice_dense_and_all_kernel_ae_of_embedded_full_measure
    {I : Set ℝ} (Q : MetricFlowPair I) (s : Q.times)
    {V X : Type*} [MeasurableSpace V] [MeasurableSpace X]
    (native : V → Q.flow.Slice s) (e : V → X) (hn : MeasurableEmbedding native)
    (he : MeasurableEmbedding e) (m : Measure X) [IsProbabilityMeasure m]
    (push : (((Q.conjugate.probability s : Measure _).comap native).map e) = m)
    (D : Set X) (conull : ∀ᵐ x ∂m, x ∈ D) :
    let S := native '' (e ⁻¹' D)
    Dense S ∧ (∀ᵐ x ∂(Q.conjugate.probability s : Measure _), x ∈ S) ∧
      ∀ (t : Q.times) (st : s < t) (p : Q.flow.Slice t),
        ∀ᵐ x ∂Q.flow.kernel s t st.le p, x ∈ S := by
  intro S
  let μ : Measure (Q.flow.Slice s) := Q.conjugate.probability s
  let : IsProbabilityMeasure μ := (Q.conjugate.probability s).property
  let : μ.IsOpenPosMeasure :=
    (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr (Q.fullSupport s)
  have mass := congrArg (fun ν : Measure X => ν univ) push
  rw [he.map_apply,preimage_univ,hn.comap_apply,image_univ,measure_univ] at mass
  have all : range native ∈ ae μ :=
    (mem_ae_iff_prob_eq_one (μ := μ) hn.measurableSet_range).mpr mass
  have property : ∀ᵐ x ∂μ.comap native, e x ∈ D := by
    apply he.ae_map_iff.mp
    exact push.symm ▸ conull
  have hit : ∀ᵐ x ∂(μ.comap native).map native, x ∈ S :=
    hn.ae_map_iff.mpr (property.mono fun x hx => ⟨x,hx,rfl⟩)
  rw [hn.map_comap,Measure.restrict_eq_self_of_ae_mem (s := range native) all] at hit
  exact ⟨μ.dense_of_ae hit,hit,fun t st p => hit.filter_mono
    (original_kernel_absolutelyContinuous_conjugate Q.flow Q.conjugate s t st p).ae_le⟩

end RicciFlow.VolumeDichotomy
