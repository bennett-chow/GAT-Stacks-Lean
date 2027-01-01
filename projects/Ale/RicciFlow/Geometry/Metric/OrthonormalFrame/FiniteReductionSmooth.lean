/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReduction
import DifferentialGeometry.Topology.Manifold.CoveringAtlas

/-! # Smooth tautological frames on the actual finite coframe reduction

The existing principal reduction is an actual finite covering. Its canonical
covering manifold structure makes the projection a local diffeomorphism.
In each local trivialization the subgroup coordinate is locally constant, so
the tautological frame is a smooth frame along the projection.
-/

noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology
namespace FiberBundle.SmoothCoframeAtlas
open DifferentialGeometry.Topology.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {ι : Type*} (A : SmoothCoframeAtlas I F V ι) (K : Subgroup (F ≃ₗᵢ[ℝ] F)) [Finite K]
  (hK : ∀ i j x, x ∈ A.domain i → x ∈ A.domain j →
    (A.coframe i x).symm.trans (A.coframe j x) ∈ K)

/-- The actual tautological orthonormal frame is smooth along the finite
covering projection, for its canonical covering manifold structure. -/
theorem contMDiff_reductionFrame (w : F) :
    letI := coveringChartedSpace (H := H)
      (A.reductionCore_isCoveringMap K hK).isLocalHomeomorph
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun z : (A.reductionCore K hK).TotalSpace =>
        (⟨z.1, (A.reductionCoframe K hK z.1 z.2).symm w⟩ : TotalSpace F V)) := by
  let hp := (A.reductionCore_isCoveringMap K hK).isLocalHomeomorph
  let := coveringChartedSpace (H := H) hp
  have hproj := covering_projection_contMDiff hp I
  intro z
  obtain ⟨i, hi⟩ := A.exists_mem z.1
  let t := (A.reductionCore K hK).localTriv i
  have ht : ContinuousAt (fun y => (t y).2) z :=
    (t.continuousAt (by exact hi)).snd
  have hconst : ∀ᶠ y in 𝓝 z, (t y).2 = (t z).2 :=
    ht ((isOpen_discrete {((t z).2)}).mem_nhds (by simp))
  have hnear : ∀ᶠ y in 𝓝 z, y.1 ∈ A.domain i :=
    hproj.continuous.continuousAt ((A.isOpen_domain i).mem_nhds hi)
  let u := (((t z).2 : K) : F ≃ₗᵢ[ℝ] F).symm w
  have hs := ((A.smooth i u).contMDiffAt ((A.isOpen_domain i).mem_nhds hi)).comp z
    hproj.contMDiffAt
  apply hs.congr_of_eventuallyEq
  filter_upwards [hconst, hnear] with y hy hyi
  apply congrArg (TotalSpace.mk y.1)
  rw [A.reductionCoframe_eq_local K hK i hyi]
  simp only [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply]
  change (A.coframe i y.1).symm (((t y).2 : F ≃ₗᵢ[ℝ] F).symm w) = _
  rw [hy]

end FiberBundle.SmoothCoframeAtlas
