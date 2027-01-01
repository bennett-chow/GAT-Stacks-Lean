import Continuation.SignatureGeodesicComparison.Exponential

/-! Smoothness and radial scaling for the unchanged original exponential map. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem t2Space_base_of_tangent [T2Space (TangentBundle I M)] : T2Space M :=
  T2Space.of_injective_continuous
    (f := zeroSection E (TangentSpace I : M → Type _))
    (fun _ _ h => congrArg TotalSpace.proj h) (Trivialization.continuous_zeroSection ℝ)

variable [I.Boundaryless] [T2Space (TangentBundle I M)]

theorem expMap_zero (g : SmoothRiemannianMetric I M) (p : M) :
    expMap g p (0 : TangentSpace I p) = p := by
  let : T2Space M := t2Space_base_of_tangent (I := I)
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [expMap_eq_riemannianExp g p, TauCeti.Manifold.riemannianExp_zero]

/-- The original exponential domain is open. -/
theorem expDomain_isOpen (g : SmoothRiemannianMetric I M) (p : M) :
    IsOpen (expDomain g p) := by
  let : T2Space M := t2Space_base_of_tangent (I := I)
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [expDomain_eq_native g p]
  exact TauCeti.Manifold.isOpen_expDomain p

/-- Smoothness on the whole original domain, for the actual tangent-space topology. -/
theorem expMap_contMDiffOn_domain (g : SmoothRiemannianMetric I M) (p : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ContMDiffOn 𝓘(ℝ, TangentSpace I p) I ∞ (expMap g p) (expDomain g p) := by
  let : T2Space M := t2Space_base_of_tangent (I := I)
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [expMap_eq_riemannianExp g p, expDomain_eq_native g p]
  exact TauCeti.Manifold.contMDiffOn_riemannianExp (I := I) (M := M) p

/-- The original exponential along a ray is the original maximal geodesic, everywhere. -/
theorem expMap_smul_eq_maximalGeodesic (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) (t : ℝ) :
    expMap g p (t • v) = maximalGeodesic g p v t := by
  let : T2Space M := t2Space_base_of_tangent (I := I)
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [expMap_eq_riemannianExp, maximalGeodesic_eq_native,
    TauCeti.Manifold.riemannianExp_smul]

theorem expMap_contMDiffAt_infty_of_norm_lt
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : E, ‖w‖ < δ →
      ContMDiffAt 𝓘(ℝ, E) I ∞
        (fun u : E => (expMap (I := I) g p (show TangentSpace I p from u) : M))
        w := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let A : E ≃L[ℝ] TangentSpace I p := (tangentSpaceCastModel I p).symm
  have ho : IsOpen (A ⁻¹' expDomain g p) := (expDomain_isOpen g p).preimage A.continuous
  have h0 : (0 : E) ∈ A ⁻¹' expDomain g p := by
    simpa only [mem_preimage, map_zero] using zero_mem_expDomain g p
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h0)
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have hd : A w ∈ expDomain g p :=
    hball (a := w) (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
  have hs := (expMap_contMDiffOn_domain g p (A w) hd).contMDiffAt
    ((expDomain_isOpen g p).mem_nhds hd)
  exact hs.comp w A.toContinuousLinearMap.contMDiff.contMDiffAt

/-- The unchanged exponential is a local diffeomorphism at the zero tangent vector. -/
theorem expMap_isLocalDiffeomorphAt_zero
    (g : SmoothRiemannianMetric I M) (p : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞ (expMap g p) 0 := by
  let : T2Space M := t2Space_base_of_tangent (I := I)
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [expMap_eq_riemannianExp g p]
  exact TauCeti.Manifold.isLocalDiffeomorphAt_riemannianExp_zero (I := I) (M := M) p

end DifferentialGeometry.Geometry.Riemannian.Exponential
