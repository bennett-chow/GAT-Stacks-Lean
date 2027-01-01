import Continuation.SignatureGeodesicComparison.All

/-! Original exponential-domain control in the original model-space norm. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Membership in the original geodesic interval is membership of the scaled vector
in the original exponential domain, including zero and negative times. -/
theorem mem_maximalGeodesicInterval_iff_smul_mem_expDomain
    (g : SmoothRiemannianMetric I M) {p : M} {v : TangentSpace I p} {t : ℝ} :
    t ∈ maximalGeodesicInterval g p v ↔ t • v ∈ expDomain g p := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [maximalGeodesicInterval_eq_geodesicInterval, expDomain_eq_native]
  exact TauCeti.Manifold.mem_geodesicInterval_iff_smul_mem_expDomain

/-- One positive original-model radius guarantees existence on the whole radial time interval. -/
theorem exists_model_radius_geodesic_interval [T2Space (TangentBundle I M)]
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ v : TangentSpace I p, @norm E _ v < ρ →
      Icc (-1 : ℝ) 2 ⊆ maximalGeodesicInterval g p v := by
  let A : E ≃L[ℝ] TangentSpace I p := (tangentSpaceCastModel I p).symm
  have ho : IsOpen (A ⁻¹' expDomain g p) := (expDomain_isOpen g p).preimage A.continuous
  have h0 : (0 : E) ∈ A ⁻¹' expDomain g p := by
    simpa only [mem_preimage, map_zero] using zero_mem_expDomain g p
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h0)
  refine ⟨r / 3, by positivity, fun v hv t ht => ?_⟩
  rw [mem_maximalGeodesicInterval_iff_smul_mem_expDomain]
  let w : E := v
  change ‖w‖ < r / 3 at hv
  have htn : ‖t‖ ≤ (2 : ℝ) := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have hvn : ‖t • w‖ < r := by
    rw [norm_smul]
    calc
      ‖t‖ * ‖w‖ ≤ 2 * ‖w‖ := mul_le_mul_of_nonneg_right htn (norm_nonneg _)
      _ < r := by linarith
  exact hball (a := t • w) (by simpa only [Metric.mem_ball, dist_zero_right] using hvn)

end DifferentialGeometry.Geometry.Riemannian.Exponential
