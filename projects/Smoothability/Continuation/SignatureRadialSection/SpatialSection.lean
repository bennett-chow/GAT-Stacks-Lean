import Continuation.SignatureChartTransport.All

/-! The original spatial radial extension and its original domain. -/
noncomputable section
open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open Exponential NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space (TangentBundle I M)] in
private lemma tangentModelSymm_coe_norm (p : M) (v : E) :
    @norm E _ ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm v) =
      ‖v‖ := by
  rw [tangentSpaceModelContinuousLinearEquiv_symm_apply]

noncomputable def radialTransportSection (g : SmoothRiemannianMetric I M) (p : M)
    (η₀ : TangentSpace I p) : ∀ y : M, TangentSpace I y := by
  classical
  exact fun y =>
    if h : y ∈ (normalChartAt (I := I) g p).source ∧
        ‖normalChartAt (I := I) g p y‖ < radialRadius (I := I) g p then
      let v : TangentSpace I p := (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm
        (normalChartAt (I := I) g p y)
      let hv : @norm E _ v < radialRadius (I := I) g p := by
        rw [tangentModelSymm_coe_norm (I := I)]
        exact h.2
      (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
        (tangentSpaceModelContinuousLinearEquiv (I := I)
          (expMap (I := I) g p ((1 : ℝ) • v))
          (radialParallelTransportSection g p hv η₀ 1))
    else 0

noncomputable def radialTransportSectionDomain (g : SmoothRiemannianMetric I M) (p : M) : Set M :=
  {y : M | y ∈ (normalChartAt (I := I) g p).source ∧
    ‖normalChartAt (I := I) g p y‖ < radialRadius (I := I) g p}

lemma radialTransportSectionDomain_isOpen (g : SmoothRiemannianMetric I M) (p : M) :
    IsOpen (radialTransportSectionDomain (I := I) g p) := by
  classical
  unfold radialTransportSectionDomain
  have hcont : ContinuousOn (normalChartAt (I := I) g p) (normalChartAt (I := I) g p).source :=
    (normalChartAt_contMDiffOn (I := I) g p).continuousOn
  have hopen1 : IsOpen ((normalChartAt (I := I) g p).source ∩
      (normalChartAt (I := I) g p) ⁻¹' (ball (0 : E) (radialRadius (I := I) g p))) :=
    hcont.isOpen_inter_preimage (normalChartAt (I := I) g p).open_source isOpen_ball
  convert hopen1 using 1
  ext y
  simp [mem_ball, dist_zero_right]

lemma mem_radialTransportSectionDomain_self (g : SmoothRiemannianMetric I M) (p : M) :
    p ∈ radialTransportSectionDomain (I := I) g p := by
  classical
  unfold radialTransportSectionDomain
  refine ⟨normalChartAt_source (I := I) g p, ?_⟩
  rw [normalChartAt_centre (I := I) g p]
  simpa using (radialRadius_pos (I := I) g p)

end DifferentialGeometry.Geometry.Riemannian.Variation
