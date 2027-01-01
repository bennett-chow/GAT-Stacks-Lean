import Continuation.SignatureGeodesicComparison.Regularity
import Smoothability.Topology.DiagonalExponential

/-! Joint regularity on the original exponential domain. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The domain of the original exponential is open in the actual tangent bundle. -/
theorem isOpen_expDomain_tangentBundle (g : SmoothRiemannianMetric I M) :
    IsOpen {z : TangentBundle I M | z.2 ∈ expDomain g z.proj} := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  simpa only [expDomain_eq_native] using
    (TauCeti.Manifold.isOpen_setOfPred_mem_expDomain (I := I) (M := M))

/-- Smoothness is joint in center and tangent vector, on the whole original domain. -/
theorem expMap_contMDiffOn_tangentBundle (g : SmoothRiemannianMetric I M) :
    ContMDiffOn I.tangent I ∞ (fun z : TangentBundle I M => expMap g z.proj z.2)
      {z | z.2 ∈ expDomain g z.proj} := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  simpa only [expMap_eq_riemannianExp, expDomain_eq_native] using
    (TauCeti.Manifold.contMDiffOn_riemannianExp_tangentBundle (I := I) (M := M))

/-- The original exponential retaining its center is locally diffeomorphic at every zero
vector. This requires neither compactness nor geodesic completeness. -/
theorem isLocalDiffeomorphAt_expMap_prodMk_proj (g : SmoothRiemannianMetric I M) (c : M) :
    IsLocalDiffeomorphAt I.tangent (I.prod I) ∞
      (fun z : TangentBundle I M => (z.proj, expMap g z.proj z.2))
      (zeroSection E (TangentSpace I) c) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  simpa only [expMap_eq_riemannianExp] using
    (Smoothability.isLocalDiffeomorphAt_riemannianExp_prodMk_proj (I := I) c)

end DifferentialGeometry.Geometry.Riemannian.Exponential
