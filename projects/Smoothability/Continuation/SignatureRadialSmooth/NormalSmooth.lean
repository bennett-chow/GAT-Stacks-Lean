import Continuation.SignatureRadialSmooth.RadialFamily

/-! Smoothness near the center of the original C1 normal-chart producer. -/
noncomputable section
open Bundle Manifold Set Filter Metric Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

/-- The original chosen normal chart is smooth on an open neighborhood of its center. -/
theorem exists_normalChartAt_contMDiffOn_infty (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ (normalChartAt g p).source ∧
      ContMDiffOn I 𝓘(ℝ, E) ∞ (normalChartAt g p) U := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let A : E ≃L[ℝ] TangentSpace I p := (tangentSpaceCastModel I p).symm
  have hExp : IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞ (expMap g p) (A 0) := by
    rw [map_zero]
    exact expMap_isLocalDiffeomorphAt_zero g p
  obtain ⟨φ, h0, hφ⟩ := (A.toDiffeomorph.isLocalDiffeomorph 0).comp I M hExp
  have hc : ContinuousAt (normalChartAt g p) p :=
    (normalChartAt_contMDiffOn g p).continuousOn.continuousAt
      ((normalChartAt_open_source g p).mem_nhds (normalChartAt_source g p))
  have hnc0 : normalChartAt g p p ∈ φ.source := by
    rw [normalChartAt_centre]
    exact h0
  have hn : {y : M | y ∈ (normalChartAt g p).source ∧ normalChartAt g p y ∈ φ.source} ∈ 𝓝 p :=
    inter_mem ((normalChartAt_open_source g p).mem_nhds (normalChartAt_source g p))
      (hc.preimage_mem_nhds (φ.open_source.mem_nhds hnc0))
  obtain ⟨U, hU, ho, hp⟩ := mem_nhds_iff.mp hn
  have heq (y : M) (hy : y ∈ U) : φ (normalChartAt g p y) = y := by
    have h := hφ (hU hy).2
    change expMap g p (A (normalChartAt g p y)) = φ (normalChartAt g p y) at h
    rw [← h]
    have hinv := normalChartAt_symm_apply g p ((normalChartAt g p).map_source (hU hy).1)
    exact hinv.symm.trans (normalChartAt_left_inv g p (hU hy).1)
  have ht (y : M) (hy : y ∈ U) : y ∈ φ.target := by
    rw [← heq y hy]
    exact φ.map_source (hU hy).2
  refine ⟨U, ho, hp, fun y hy => (hU hy).1, ?_⟩
  apply (φ.contMDiffOn_invFun.mono ht).congr
  intro y hy
  have h := φ.left_inv (hU hy).2
  rw [heq y hy] at h
  exact h.symm

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
