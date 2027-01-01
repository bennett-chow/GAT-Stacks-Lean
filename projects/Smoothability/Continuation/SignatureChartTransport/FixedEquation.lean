import Continuation.SignatureChartTransport.ConnectionForm
import Continuation.DiracAlongCurve.AlongCurve

/-! The native parallel equation is the original fixed-chart ODE. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Geodesic DifferentialGeometry.Tensor.Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem curve_velocity_fixed_chart (α : M) (γ : ℝ → M) (t : ℝ)
    (hx : γ t ∈ (chartAt H α).source) (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) :
    mfderiv 𝓘(ℝ) I γ t ((NormedSpace.fromTangentSpace t).symm 1) =
      (trivializationAt E (TangentSpace I) α).symmL ℝ (γ t)
        (deriv (chartCurve (I := I) α γ) t) := by
  let e := trivializationAt E (TangentSpace I) α
  have hc : e.continuousLinearMapAt ℝ (γ t)
      (mfderiv 𝓘(ℝ) I γ t ((NormedSpace.fromTangentSpace t).symm 1)) =
        deriv (chartCurve (I := I) α γ) t := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := I)
      (x₀ := α) (x := γ t) hx]
    change ((mfderiv I 𝓘(ℝ, E) (extChartAt I α) (γ t)).comp
      (mfderiv 𝓘(ℝ) I γ t)) ((NormedSpace.fromTangentSpace t).symm 1) = _
    rw [← mfderiv_comp t (mdifferentiableAt_extChartAt (I := I) hx) hγ,
      mfderiv_eq_fderiv]
    rfl
  rw [← hc]
  exact (e.symmL_continuousLinearMapAt
    (by simpa only [e, trivializationAt_baseSet_eq_chartAt_source] using hx) _).symm

/-- Actual parallelism gives the original fixed-chart differential equation, including
one-sided derivatives at closed interval endpoints. -/
theorem hasDerivWithinAt_fixed_chart_of_parallel
    (g : SmoothRiemannianMetric I M) (α : M) {γ : ℝ → M}
    {V : ∀ t, TangentSpace I (γ t)} {J : Set ℝ} {t : ℝ}
    (hx : γ t ∈ (chartAt H α).source)
    (hy : extChartAt I α (γ t) ∈ interior ((extChartAt I α).target : Set E))
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) (hJ : UniqueDiffWithinAt ℝ J t)
    (hV : MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun s => (⟨γ s, V s⟩ : TangentBundle I M)) J t)
    (hp : (LeviCivita g).derivAlongWithin γ V J t = 0) :
    HasDerivWithinAt
      (fun s => (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ (γ s) (V s))
      (-chartChristoffelContraction g α (deriv (chartCurve (I := I) α γ) t)
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ (γ t) (V t))
        (chartCurve (I := I) α γ t)) J t := by
  let e := trivializationAt E (TangentSpace I) α
  have he : γ t ∈ e.baseSet := by
    simpa only [e, trivializationAt_baseSet_eq_chartAt_source] using hx
  have h := (LeviCivita g).hasDerivWithinAt_coord e he hV
  rw [hp, map_zero, zero_sub,
    mfderivWithin_eq_mfderiv hJ.uniqueMDiffWithinAt hγ,
    curve_velocity_fixed_chart α γ t hx hγ,
    LeviCivita_connectionForm_in_chart g α (γ t) he hy] at h
  exact h

/-- A solution of the original fixed-chart ODE is a differentiable native parallel
section, including derivatives within a closed parameter interval. -/
theorem mdifferentiableWithinAt_and_parallel_of_fixed_chart_ode
    (g : SmoothRiemannianMetric I M) (α : M) {γ : ℝ → M}
    {V : ∀ t, TangentSpace I (γ t)} {J : Set ℝ} {t : ℝ}
    (hx : γ t ∈ (chartAt H α).source)
    (hy : extChartAt I α (γ t) ∈ interior ((extChartAt I α).target : Set E))
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) (hJ : UniqueDiffWithinAt ℝ J t)
    (hode : HasDerivWithinAt
      (fun s => (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ (γ s) (V s))
      (-chartChristoffelContraction g α (deriv (chartCurve (I := I) α γ) t)
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ (γ t) (V t))
        (chartCurve (I := I) α γ t)) J t) :
    MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun s => (⟨γ s, V s⟩ : TangentBundle I M)) J t ∧
      (LeviCivita g).derivAlongWithin γ V J t = 0 := by
  let e := trivializationAt E (TangentSpace I) α
  have he : γ t ∈ e.baseSet := by
    simpa only [e, trivializationAt_baseSet_eq_chartAt_source] using hx
  have hV : MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun s => (⟨γ s, V s⟩ : TangentBundle I M)) J t := by
    apply (e.mdifferentiableWithinAt_totalSpace_iff I
      (fun s => (⟨γ s, V s⟩ : TangentBundle I M)) (e.mem_source.mpr he)).mpr
    refine ⟨hγ.mdifferentiableWithinAt, ?_⟩
    have hc : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ, E)
        (fun s => e.continuousLinearMapAt ℝ (γ s) (V s)) J t :=
      mdifferentiableWithinAt_iff_differentiableWithinAt.mpr hode.differentiableWithinAt
    apply hc.congr_of_eventuallyEq
    · filter_upwards [hγ.continuousAt.continuousWithinAt.preimage_mem_nhdsWithin
        (e.open_baseSet.mem_nhds he)] with s hs
      exact (e.continuousLinearMapAt_apply_of_mem ℝ hs (V s)).symm
    · exact (e.continuousLinearMapAt_apply_of_mem ℝ he (V t)).symm
  refine ⟨hV, ?_⟩
  rw [(LeviCivita g).derivAlongWithin_eq e he hV, hode.derivWithin hJ,
    mfderivWithin_eq_mfderiv hJ.uniqueMDiffWithinAt hγ,
    curve_velocity_fixed_chart α γ t hx hγ,
    LeviCivita_connectionForm_in_chart g α (γ t) he hy]
  simp only [e, chartCurve_def, neg_add_cancel, map_zero]

end DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
