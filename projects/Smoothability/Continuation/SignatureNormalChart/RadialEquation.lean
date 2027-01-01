import Continuation.SignatureNormalChart.Equation
import Continuation.SignatureNormalChart.DomainRadius

/-! The original radial geodesic existence and rescaling inputs are actual theorems. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian
open Geodesic Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [ChartedSpace H M] [IsManifold I ∞ M] in
lemma gauss_t2Space_base (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space (TangentBundle I M)] : T2Space M :=
  T2Space.of_injective_continuous
    (f := zeroSection E (TangentSpace I : M → Type _))
    (fun _ _ h => congrArg TotalSpace.proj h) (Trivialization.continuous_zeroSection ℝ)

variable [I.Boundaryless] [T2Space (TangentBundle I M)]

theorem radial_maximalGeodesic_hasGeodesicEquationAt_of_small
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ {v : TangentSpace I p}, @norm E _ v < ρ →
        ∀ t ∈ Ioo (-1 : ℝ) 2,
          Geodesic.HasGeodesicEquationAt g (fun s : ℝ => maximalGeodesic g p v s) t := by
  let : T2Space M := gauss_t2Space_base I
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, hdom⟩ := exists_model_radius_geodesic_interval g p
  refine ⟨ρ, hρ, fun {v} hv t ht => ?_⟩
  have ht' : t ∈ TauCeti.Manifold.geodesicInterval I M p v := by
    rw [← maximalGeodesicInterval_eq_geodesicInterval g p v]
    exact hdom v hv ⟨ht.1.le, ht.2.le⟩
  rw [maximalGeodesic_eq_native g p v]
  exact hasGeodesicEquationAt_of_native g TauCeti.Manifold.isOpen_geodesicInterval ht'
    (TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic p v).isGeodesicCurveOn

namespace Exponential

theorem maximalGeodesic_rescale_at_one_of_small
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ {v : TangentSpace I p}, @norm E _ v < ρ →
        ∀ t ∈ Icc (0 : ℝ) 1,
          maximalGeodesic g p (t • v) 1 = maximalGeodesic g p v t := by
  refine ⟨1, by norm_num, fun {v} _ t _ => ?_⟩
  exact expMap_smul_eq_maximalGeodesic g p v t

end Exponential
end DifferentialGeometry.Geometry.Riemannian
