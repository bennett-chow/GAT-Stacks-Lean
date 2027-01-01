import Continuation.SignatureGeodesicComparison.All

/-! A partial diffeomorphism for the unchanged original exponential in the original model. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

theorem exists_exp_pd_chart (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1,
      (0 : E) ∈ Φ.source ∧
      (∀ v ∈ Φ.source,
        Φ v = (expMap g p (show TangentSpace I p from v) : M)) ∧
      Φ.target ⊆ (chartAt H p).source := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let A : E ≃L[ℝ] TangentSpace I p := (tangentSpaceCastModel I p).symm
  have hExp : IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞ (expMap g p) (A 0) := by
    rw [map_zero]
    exact expMap_isLocalDiffeomorphAt_zero g p
  obtain ⟨φ, h0, hφ⟩ := (A.toDiffeomorph.isLocalDiffeomorph 0).comp I M hExp
  let φ₁ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1 :=
    { toPartialEquiv := φ.toPartialEquiv
      open_source := φ.open_source
      open_target := φ.open_target
      contMDiffOn_toFun := φ.contMDiffOn_toFun.of_le (by simp)
      contMDiffOn_invFun := φ.contMDiffOn_invFun.of_le (by simp) }
  let ψ : PartialDiffeomorph I I M M 1 :=
    { toPartialEquiv := PartialEquiv.ofSet (chartAt H p).source
      open_source := (chartAt H p).open_source
      open_target := (chartAt H p).open_source
      contMDiffOn_toFun := contMDiffOn_id
      contMDiffOn_invFun := contMDiffOn_id }
  refine ⟨φ₁.trans ψ, ?_, ?_, ?_⟩
  · change (0 : E) ∈ φ.source ∧ φ 0 ∈ (chartAt H p).source
    refine ⟨h0, ?_⟩
    rw [← hφ h0]
    change expMap g p (A 0) ∈ (chartAt H p).source
    rw [map_zero, expMap_zero]
    exact mem_chart_source H p
  · intro v hv
    exact (hφ hv.1).symm
  · intro q hq
    exact hq.1

end DifferentialGeometry.Geometry.Riemannian.Exponential
