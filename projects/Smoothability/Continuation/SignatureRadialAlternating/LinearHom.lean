import Continuation.SignatureRadialAlternating.AlternatingSection

/-! Smoothness of the original radial linear map as an actual Hom section. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)
/-- The canonical radial transport is a smooth Hom section on one open
neighborhood of its center. Its domain fiber is the fixed tangent space there. -/
theorem radialTransportLinearMapAt_contMDiffOn
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ radialTransportSectionDomain g p ∧
      ContMDiffOn I (I.prod 𝓘(ℝ, TangentSpace I p →L[ℝ] E)) ∞
        (fun y => (⟨y, (radialTransportLinearMapAt g p y).toContinuousLinearMap⟩ :
          TotalSpace (TangentSpace I p →L[ℝ] E)
            (fun y : M => TangentSpace I p →L[ℝ] TangentSpace I y))) U := by
  obtain ⟨U, ho, hp, hD, hs⟩ := exists_radialTransportSection_contMDiffOn_neighborhood g p
  refine ⟨U, ho, hp, hD, fun q hq => ?_⟩
  have hv (v : TangentSpace I p) : ContMDiffAt I I.tangent ∞
      (T% (fun y => (radialTransportLinearMapAt g p y).toContinuousLinearMap v)) q :=
    (hs v).contMDiffAt (ho.mem_nhds hq)
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_clm_of_pointwise
  intro v
  have hc := (contMDiffAt_totalSpace.mp (hv v)).2
  apply hc.congr_of_eventuallyEq
  filter_upwards [(trivializationAt E (TangentSpace I) q).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) q)] with y hy
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  simpa using (trivializationAt E (TangentSpace I) q).continuousLinearMapAt_apply_of_mem
    ℝ hy ((radialTransportLinearMapAt g p y).toContinuousLinearMap v)


end DifferentialGeometry.Geometry.Riemannian.Variation
