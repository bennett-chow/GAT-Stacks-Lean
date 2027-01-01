/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.Bamler.MetricFlow.FlowIsometryTopology

/-! # Transporting correspondences along flow isometries

A family of flow isometries into the flows of a correspondence gives a
correspondence for the source flows in the same ambient realization. Point
generated kernel flows are transported by the same isometries on arbitrary
restricted time sets.
-/

set_option autoImplicit false
noncomputable section

open Set

universe u v w

namespace Bamler.MetricFlow

namespace Correspondence

/-- Transport a correspondence backward along a family of flow isometries,
retaining its ambient slices, metric, time sets, and inclusion data. -/
def transportFlowIsometry
    {ι : Type w} {I : ι → Set ℝ} {F G : ∀ i, MetricFlow.{u} (I i)}
    {A : Set ℝ} (C : Correspondence.{u, v} F A)
    (e : ∀ i, FlowIsometry (G i) (F i)) : Correspondence.{u, v} G A where
  Space := C.Space
  metric := C.metric
  times := C.times
  subset_domain := C.subset_domain
  subset_ambient := C.subset_ambient
  embedding i t :=
    C.embedding i t ∘ (e i).slice ⟨t, C.subset_domain i t.2⟩
  isometry_embedding i t :=
    (C.isometry_embedding i t).comp ((e i).slice _).isometry

/-- Transport along flow isometries retains the specified embedding times. -/
@[simp] theorem transportFlowIsometry_times
    {ι : Type w} {I : ι → Set ℝ} {F G : ∀ i, MetricFlow.{u} (I i)}
    {A : Set ℝ} (C : Correspondence.{u, v} F A)
    (e : ∀ i, FlowIsometry (G i) (F i)) (i : ι) :
    (C.transportFlowIsometry e).times i = C.times i := rfl

/-- The transported embedding is the original embedding composed with the
supplied slice isometry at the identical dependent time. -/
@[simp] theorem transportFlowIsometry_embedding
    {ι : Type w} {I : ι → Set ℝ} {F G : ∀ i, MetricFlow.{u} (I i)}
    {A : Set ℝ} (C : Correspondence.{u, v} F A)
    (e : ∀ i, FlowIsometry (G i) (F i)) (i : ι) (t : C.times i) :
    (C.transportFlowIsometry e).embedding i t =
      C.embedding i t ∘ (e i).slice ⟨t, C.subset_domain i t.2⟩ := rfl

end Correspondence

namespace FlowIsometry

/-- A flow isometry sends the backward kernel flow of a point to the backward
kernel flow of its image on every admitted restricted time set. -/
theorem map_kernelFlowFrom
    {I : Set ℝ} {G F : MetricFlow.{u} I} (e : FlowIsometry G F)
    (T : I) (x : G.Slice T) {S : Set ℝ} (hS : S ⊆ I)
    (hle : ∀ s ∈ S, s ≤ T) :
    (e.restrict hS).mapConjugateHeatFlow (kernelFlowFrom G T x hS hle) =
      kernelFlowFrom F T (e.slice T x) hS hle := by
  apply ConjugateHeatFlow.ext _
  intro s
  exact e.map_kernelProbability ⟨s, hS s.2⟩ T (hle s s.2) x

end FlowIsometry

end Bamler.MetricFlow

end
