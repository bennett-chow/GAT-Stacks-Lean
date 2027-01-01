/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.FlowEnergyBound
import RicciFlow.Analysis.ODE.DensityTransport
import RicciFlow.Analysis.Calculus.QuadraticSpeedLimit

/-! The actual quadratic transport speed of a smooth density curve equals
the gradient velocity energy at a time when its velocity is a gradient. -/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A smooth continuity-equation curve has the exact two-sided transport
speed given by its gradient velocity at the base time. The distance is the
actual infimum over quadratic Riemannian coupling costs. -/
theorem tendsto_riemannianWassersteinTwo_div_abs_of_gradient_continuity
    (g : SmoothRiemannianMetric I M) (ρ : ℝ → C^∞⟮I, M; ℝ⟯)
    (X : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (ν : ℝ → ProbabilityMeasure M) (t₀ T : ℝ) (hT : 0 < T)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M)))
    (hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2) (Ioo (t₀ - T) (t₀ + T) ×ˢ univ))
    (hρ0 : ∀ r ∈ Ioo (t₀ - T) (t₀ + T), ∀ x, 0 ≤ ρ r x)
    (hν : ∀ r ∈ Ioo (t₀ - T) (t₀ + T), (ν r : Measure M) =
      (riemannianVolumeMeasure (I := I) (M := M) g).withDensity
        (fun x => ENNReal.ofReal (ρ r x)))
    (hρeq : ∀ r ∈ Ioo (t₀ - T) (t₀ + T), ∀ x, deriv (fun s => ρ s x) r +
      divergenceG g (smoothSmul (ρ r) (ρ r).contMDiff (X r)) x = 0)
    (φ : C^∞⟮I, M; ℝ⟯) (hgrad : ∀ x, X t₀ x = gradFun g φ x) :
    Tendsto (fun h => (riemannianWassersteinTwo g (ν t₀) (ν (t₀ + h))).toReal / |h|)
      (𝓝[≠] 0) (𝓝 (Real.sqrt
        (∫ x, g.inner x (gradFun g φ x) (gradFun g φ x) ∂(ν t₀ : Measure M)))) := by
  let A := ∫ x, g.inner x (gradFun g φ x) (gradFun g φ x) ∂(ν t₀ : Measure M)
  have hA : 0 ≤ A := integral_nonneg (fun x => metric_inner_self_nonneg g x _)
  let D (h : ℝ) := (riemannianWassersteinTwo g (ν t₀) (ν (t₀ + h))).toReal
  let F (h : ℝ) := ∫ x, φ x ∂(ν (t₀ + h) : Measure M)
  have ht₀ : t₀ ∈ Ioo (t₀ - T) (t₀ + T) := ⟨by linarith, by linarith⟩
  have hshift : Tendsto (fun h : ℝ => t₀ + h) (𝓝 0) (𝓝 t₀) := by
    have hc : Continuous (fun h : ℝ => t₀ + h) := continuous_const.add continuous_id
    simpa only [add_zero] using hc.tendsto (0 : ℝ)
  have hint (r : ℝ) (hr : r ∈ Ioo (t₀ - T) (t₀ + T)) (v : M → ℝ) :
      (∫ x, v x ∂(ν r : Measure M)) =
        ∫ x, v x * ρ r x ∂riemannianVolumeMeasure (I := I) (M := M) g := by
    rw [hν r hr, integral_withDensity_eq_integral_toReal_smul
      (ρ r).contMDiff.continuous.measurable.ennreal_ofReal (by simp)]
    simp only [ENNReal.toReal_ofReal (hρ0 r hr _), smul_eq_mul, mul_comm]
  have hderiv := RicciFlow.Analysis.ODE.hasDerivAt_integral_continuity_pairing
    g ρ X isOpen_Ioo hρ ht₀ (hρeq t₀ ht₀) φ
  have henergy : (∫ x, tangentSectionAction
      (smoothSmul (ρ t₀) (ρ t₀).contMDiff (X t₀)) φ x
        ∂riemannianVolumeMeasure (I := I) (M := M) g) = A := by
    rw [show A = _ from hint t₀ ht₀
      (fun x => g.inner x (gradFun g φ x) (gradFun g φ x))]
    apply integral_congr_ae
    filter_upwards [] with x
    change (mfderiv I 𝓘(ℝ, ℝ) φ x) (ρ t₀ x • X t₀ x) = _
    rw [map_smul, hgrad]
    change ρ t₀ x * (show ℝ from (mfderiv I 𝓘(ℝ, ℝ) φ x) (gradFun g φ x)) = _
    rw [← DifferentialGeometry.Geometry.Connection.gradFun_metricDual g φ x (gradFun g φ x)]
    ring
  rw [henergy] at hderiv
  have hd : HasDerivAt (fun r => ∫ x, φ x ∂(ν r : Measure M)) A t₀ := by
    apply hderiv.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with r hr
    exact hint r hr φ
  have hF : HasDerivAt F A 0 := by
    have hd' : HasDerivAt (fun r => ∫ x, φ x ∂(ν r : Measure M)) A (t₀ + 0) := by
      simpa only [add_zero] using hd
    have hh : HasDerivAt F (A * 1) 0 :=
      hd'.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add t₀)
    simpa only [mul_one] using hh
  obtain ⟨Φ, hinit, hΦ, _, hflow, hpush⟩ :=
    RicciFlow.Analysis.ODE.exists_transport_flow_of_continuity_equation
      g ρ X ν t₀ T hT hX hρ hρ0 hν hρeq
  have hupper (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ h in 𝓝 0, D h ^ 2 ≤ h ^ 2 * (A + ε) := by
    have hu := eventually_riemannianWassersteinTwo_flow_sq_le_energy g (ν t₀)
      Φ (fun r x => X r x) hX isOpen_Ioo hΦ hflow ht₀ hinit hε
    have hu' : ∀ᶠ r in 𝓝 t₀,
        (riemannianWassersteinTwo g (ν t₀) (ν r)).toReal ^ 2 ≤ (r - t₀) ^ 2 * (A + ε) := by
      filter_upwards [hu, isOpen_Ioo.mem_nhds ht₀] with r hr hri
      simpa only [hpush r hri, hgrad] using hr
    have hh := hshift.eventually hu'
    simpa only [add_sub_cancel_left] using hh
  obtain ⟨C, hC, htest⟩ := exists_gradient_test_bound_riemannianWassersteinTwo g φ
  apply RicciFlow.Analysis.Calculus.tendsto_distance_div_abs_of_quadratic_test
    D F hA hC (fun _ => ENNReal.toReal_nonneg) hF hupper
  exact Eventually.of_forall (fun h => by
    simpa only [F, add_zero] using htest (ν t₀) (ν (t₀ + h)))

end RicciFlow.Geometry
