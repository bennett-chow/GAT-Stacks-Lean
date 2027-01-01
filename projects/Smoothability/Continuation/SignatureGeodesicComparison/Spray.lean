import Continuation.SignatureGeodesicComparison.ChristoffelMap
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Smoothness

/-! The original geodesic field is the spray of the same metric. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def geodesicVectorField (g : SmoothRiemannianMetric I M)
    (p : TangentBundle I M) : TangentSpace I.tangent p :=
  (p.2, - chartChristoffelContraction (I := I) g p.proj p.2 p.2
      (extChartAt I p.proj p.proj))

@[simp] lemma geodesicVectorField_def
    (g : SmoothRiemannianMetric I M) (p : TangentBundle I M) :
    geodesicVectorField (I := I) g p =
      (p.2, - chartChristoffelContraction (I := I) g p.proj p.2 p.2
          (extChartAt I p.proj p.proj)) := rfl

@[simp] lemma geodesicVectorField_fst
    (g : SmoothRiemannianMetric I M) (p : TangentBundle I M) :
    (geodesicVectorField (I := I) g p).1 = p.2 := rfl

@[simp] lemma geodesicVectorField_snd
    (g : SmoothRiemannianMetric I M) (p : TangentBundle I M) :
    (geodesicVectorField (I := I) g p).2 =
      - chartChristoffelContraction (I := I) g p.proj p.2 p.2
          (extChartAt I p.proj p.proj) := rfl

lemma geodesicVectorField_zero_section
    (g : SmoothRiemannianMetric I M) (α : M) :
    geodesicVectorField (I := I) g (⟨α, (0 : E)⟩ : TangentBundle I M) =
      ((0 : E), (0 : E)) := by
  change (((0 : E), - chartChristoffelContraction (I := I) g α (0 : E) (0 : E) _)
    : E × E) = ((0 : E), (0 : E))
  rw [chartChristoffelContraction_zero_left]
  simp


/-- Equality with the native spray, retaining the original chart-defined field. -/
theorem geodesicVectorField_eq_geodesicSpray [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    geodesicVectorField g = TauCeti.Manifold.geodesicSpray I M := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  funext p
  have h := christoffelMap_LeviCivita_at_center g p.proj
    (by rw [(isOpen_extChartAt_target p.proj).interior_eq]
        exact mem_extChartAt_target p.proj) (p.2 : E) (p.2 : E)
  rw [geodesicVectorField_def, TauCeti.Manifold.geodesicSpray_apply]
  exact (congrArg (fun a : E => ((p.2 : E), -a)) h).symm

theorem contMDiff_geodesicVectorField [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) :
    ContMDiff I.tangent I.tangent.tangent ∞
      (fun p : TangentBundle I M =>
        (⟨p, geodesicVectorField (I := I) g p⟩ :
          TangentBundle I.tangent (TangentBundle I M))) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [geodesicVectorField_eq_geodesicSpray g]
  exact TauCeti.Manifold.contMDiff_infty_geodesicSpray

end DifferentialGeometry.Geometry.Riemannian.Geodesic
