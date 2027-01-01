/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.Pullback
import DifferentialGeometry.Topology.StandardModel

/-!
# Receiving a standard Euclidean-model provider on arbitrary manifold models

A genuine standard-model copy transports the manifold, metric, full curvature,
actual distance and extended volume together. The resulting provider has the
receiver's general finite-dimensional model and the same universal constants.
The curvature-volume provider is an explicit premise here; Theorems supplies it.
-/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry RicciFlow.Geometry.Flow
open scoped Manifold ContDiff
universe u v w
namespace RicciFlow.Pseudolocality

/-- The additional closed provider target on the standard Euclidean model. -/
def StandardClosedCurvatureVolumePseudolocality (n : ℕ) : Prop :=
  ∃ ε δ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ < 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M]
      (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)
      (p : M) (a T r : ℝ), 0 < T → 0 < r →
      IsRicciFlowOn g (Icc a (a + T)) →
      InitialCurvatureVolume (g a) p r δ → CurvatureVolumeEstimate g p a T r ε

/-- The additional complete provider target on the standard Euclidean model. -/
def StandardCompleteCurvatureVolumePseudolocality (n : ℕ) : Prop :=
  ∃ ε δ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ < 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)
      (p : M) (a T r : ℝ), 0 < T → 0 < r →
      IsRicciFlowOn g (Icc a (a + T)) →
      (∀ t ∈ Icc a (a + T), RiemannianMetricComplete (g t)) →
      UniformCurvatureBound g (Icc a (a + T)) →
      InitialCurvatureVolume (g a) p r δ → CurvatureVolumeEstimate g p a T r ε

/-- A standard-model closed provider yields the full general-model contract,
without changing dimension, time domain, radius, constants or curvature norm. -/
theorem closedCurvatureVolumePseudolocality_of_standard {n : ℕ}
    (h : StandardClosedCurvatureVolumePseudolocality.{u} n) :
    ClosedCurvatureVolumePseudolocality.{u,v,w} n := by
  obtain ⟨ε, δ, hε, hε1, hδ, hδ1, hsolve⟩ := h
  refine ⟨ε, δ, hε, hε1, hδ, hδ1, ?_⟩
  intro E _ _ _ H _ I _ M _ _ _ _ _ _ hdim g p a T r hT hr hg hi
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa only [finrank_euclideanSpace_fin] using hdim)
  let c := Geometry.Topology.standardModelCopy (I := I) (M := M) e
  let : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  let : ConnectedSpace c.Q :=
    c.equiv.toHomeomorph.surjective.connectedSpace c.equiv.toHomeomorph.continuous
  let ĝ := fun t => Diffeomorph.pullbackMetricCross (g t) c.equiv.symm
  have hg' : IsRicciFlowOn ĝ (Icc a (a + T)) :=
    isRicciFlowOn_pullbackCross (by linarith) hg c.equiv.symm
  have hi' : InitialCurvatureVolume (ĝ a) (c.equiv p) r δ := by
    apply (initialCurvatureVolume_pullbackCross_iff (g a) c.equiv.symm (c.equiv p) r δ).mpr
    simpa only [c.equiv.symm_apply_apply] using hi
  have hb := hsolve c.Q ĝ (c.equiv p) a T r hT hr hg' hi'
  have hh := (curvatureVolumeEstimate_pullbackCross_iff g c.equiv.symm
    (c.equiv p) a T r ε).mp hb
  simpa only [c.equiv.symm_apply_apply] using hh

/-- The complete standard-model provider transports completeness and the same
flow-dependent global cap, retaining universal constants independent of that cap. -/
theorem completeCurvatureVolumePseudolocality_of_standard {n : ℕ}
    (h : StandardCompleteCurvatureVolumePseudolocality.{u} n) :
    CompleteCurvatureVolumePseudolocality.{u,v,w} n := by
  obtain ⟨ε, δ, hε, hε1, hδ, hδ1, hsolve⟩ := h
  refine ⟨ε, δ, hε, hε1, hδ, hδ1, ?_⟩
  intro E _ _ _ H _ I _ M _ _ _ _ _ _ hdim g p a T r hT hr hg hc hb hi
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa only [finrank_euclideanSpace_fin] using hdim)
  let c := Geometry.Topology.standardModelCopy (I := I) (M := M) e
  let : ConnectedSpace c.Q :=
    c.equiv.toHomeomorph.surjective.connectedSpace c.equiv.toHomeomorph.continuous
  let ĝ := fun t => Diffeomorph.pullbackMetricCross (g t) c.equiv.symm
  have hg' : IsRicciFlowOn ĝ (Icc a (a + T)) :=
    isRicciFlowOn_pullbackCross (by linarith) hg c.equiv.symm
  have hi' : InitialCurvatureVolume (ĝ a) (c.equiv p) r δ := by
    apply (initialCurvatureVolume_pullbackCross_iff (g a) c.equiv.symm (c.equiv p) r δ).mpr
    simpa only [c.equiv.symm_apply_apply] using hi
  have hc' : ∀ t ∈ Icc a (a + T), RiemannianMetricComplete (ĝ t) :=
    fun t ht => RiemannianMetricComplete.pullbackCross (g t) c.equiv.symm (hc t ht)
  have hb' : UniformCurvatureBound ĝ (Icc a (a + T)) := hb.pullbackCross c.equiv.symm
  have he := hsolve c.Q ĝ (c.equiv p) a T r hT hr hg' hc' hb' hi'
  have hh := (curvatureVolumeEstimate_pullbackCross_iff g c.equiv.symm
    (c.equiv p) a T r ε).mp he
  simpa only [c.equiv.symm_apply_apply] using hh

end RicciFlow.Pseudolocality
