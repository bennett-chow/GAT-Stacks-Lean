/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedExteriorScalarCutoffBasic

/-! # Gaussian integrated derivative costs of the actual exterior test -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem exteriorScalarCutoff_scalar_density_integrable
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (F : ℝ) (l : ℕ) (T : ℝ) :
    Integrable (fun x => exteriorScalarCutoffScalarDensity g f h F l x *
      gaussianWeight (f : M → ℝ) T x) (riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by
  let ξ := scalarTailExteriorCutoff f l
  let η := signedPotentialCutoff f F
  have hc : Continuous (exteriorScalarCutoffScalarDensity g f h F l) := by
    have hS := (metricScalar_smooth g).continuous
    have hd := (contDiff_infty_iff_deriv.mp hh).2.continuous
    have hχ := exteriorScalarCutoffProfile_smooth.continuous
    have hχd := (contDiff_infty_iff_deriv.mp exteriorScalarCutoffProfile_smooth).2.continuous
    exact ((ξ.contMDiff.continuous.mul η.contMDiff.continuous).abs.mul
      (((hh.continuous.comp hS).abs.mul (hχd.comp hS).abs).add
        ((hχ.comp hS).abs.mul (hd.comp hS).abs))).mul
      (normGradSqFun_continuous g (metricScalar_smooth g)).sqrt
  have hψ := gaussianRadialSmoothTest_compactSupport hn hdim gaussianExhaustionCutoff
    gaussianExhaustionCutoff.contDiff (fun _ hs => gaussianExhaustionCutoff_vanishes hs)
    (1:ℝ) (show (0:ℝ) < (l + 1 : ℕ) by positivity)
  have hξ : HasCompactSupport (ξ : M → ℝ) := by
    apply HasCompactSupport.of_support_subset_isCompact hψ
    intro x hx
    apply subset_tsupport
    exact mul_ne_zero hx (Real.exp_pos _).ne'
  have hs : HasCompactSupport (exteriorScalarCutoffScalarDensity g f h F l) := by
    apply HasCompactSupport.of_support_subset_isCompact hξ
    intro x hx
    by_contra hhx
    have hz : ξ x = 0 := image_eq_zero_of_notMem_tsupport hhx
    apply hx
    change |ξ x * η x| *_ * _ = 0
    rw [hz,zero_mul,abs_zero,zero_mul,zero_mul]
  exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (hc.mul (gaussianSmoothWeight f T).contMDiff.continuous) hs.mul_right

/-- A single fixed coefficient K, such as a bound for X + c|dw|, pays the
potential derivative terms by K H(C_inner + r_l(T)). The scalar - gradient terms
remain explicit for the scalar - cutoff and favorable - slope absorption. -/
theorem actual_exterior_scalar_test_integrated_gradient_bound
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (hLW : LiWangMomentStatement g f) {m : ℝ} (hm : 0 < m)
    (hfloor : ∀ x, m ≤ metricScalarAt g x)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (F : ℝ) :
    ∃ H C : ℝ, 0 ≤ H ∧ 0 ≤ C ∧
      (∀ T ≥ (4:ℝ),
        let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
        let G := gaussianWeight (f : M → ℝ) T
        let r := fun l => ∫ x,
          Real.sqrt (normGradSqFun g (scalarTailExteriorCutoff f l) x) * G x ∂μ
        Tendsto r atTop (𝓝 0) ∧ ∀ l : ℕ, ∀ K : ℝ, 0 ≤ K →
          Integrable (fun x => K * Real.sqrt
            (normGradSqFun g (exteriorScalarCutoffTest g f h hh F l) x) * G x) μ ∧
          (∫ x, K * Real.sqrt (normGradSqFun g (exteriorScalarCutoffTest g f h hh F l) x)*
            G x ∂μ) ≤ K * H * (C + r l) + K * (∫ x,
              exteriorScalarCutoffScalarDensity g f h F l x * G x ∂μ)) := by
  obtain ⟨H,hH,hvalue⟩ := exists_exteriorScalarCutoff_value_bound g h hh.continuous m hfloor
  obtain ⟨C,hC,hinner⟩ := signedPotentialCutoff_gradient_uniform_integral hn hdim F
  refine ⟨H,C,hH,hC,?_⟩
  intro T hT μ G r
  obtain ⟨houter,hlim⟩ := scalarTailExteriorCutoff_gradient_integral_tendsto_zero
    hn hLW hm hfloor (by linarith : (1:ℝ) ≤ T)
  refine ⟨hlim,?_⟩
  intro l K hK
  let N := fun x => Real.sqrt (normGradSqFun g (exteriorScalarCutoffTest g f h hh F l) x)
  let I := fun x => Real.sqrt (normGradSqFun g (signedPotentialCutoff f F) x) * G x
  let O := fun x => Real.sqrt (normGradSqFun g (scalarTailExteriorCutoff f l) x) * G x
  let D := fun x => exteriorScalarCutoffScalarDensity g f h F l x * G x
  have hIi : Integrable I μ := (hinner T hT).1
  have hOi : Integrable O μ := houter l
  have hDi : Integrable D μ := exteriorScalarCutoff_scalar_density_integrable g f hn hdim h hh F l T
  have hsum : Integrable (fun x => I x + O x) μ := hIi.add hOi
  have hmi : Integrable (fun x => H * (I x + O x)) μ := hsum.const_mul H
  have hmajor : Integrable (fun x => H * (I x + O x) + D x) μ := hmi.add hDi
  have hbound (x : M) : N x * G x ≤ H * (I x + O x) + D x := by
    have hp := exteriorScalarCutoffTest_gradient_bound g f h hh F l x hH (hvalue x)
    have hg := mul_le_mul_of_nonneg_right hp
      (show 0 ≤ G x from (Real.exp_pos _).le)
    convert hg using 1
    dsimp only [N,I,O,D]
    ring
  have hNi : Integrable (fun x => N x * G x) μ := by
    apply hmajor.mono'
    · exact (((normGradSqFun_continuous g
        (exteriorScalarCutoffTest g f h hh F l).contMDiff).sqrt).mul
          (gaussianSmoothWeight f T).contMDiff.continuous).aestronglyMeasurable
    · filter_upwards with x
      have hnn : 0 ≤ N x * G x := mul_nonneg (Real.sqrt_nonneg _)
        (show 0 ≤ G x from (Real.exp_pos _).le)
      rw [Real.norm_eq_abs,abs_of_nonneg hnn]
      exact hbound x
  have hint := integral_mono hNi hmajor hbound
  rw [integral_add hmi hDi,integral_const_mul,
    integral_add hIi hOi] at hint
  have hIc : (∫ x, I x ∂μ) ≤ C := (hinner T hT).2
  have hbase : (∫ x, N x * G x ∂μ) ≤ H * (C + r l) + (∫ x, D x ∂μ) := by
    have hm' : H * ((∫ x, I x ∂μ) + (∫ x, O x ∂μ)) ≤ H * (C + r l) :=
      mul_le_mul_of_nonneg_left (add_le_add hIc le_rfl) hH
    exact hint.trans (add_le_add hm' le_rfl)
  refine ⟨?_,?_⟩
  · simpa only [mul_assoc] using hNi.const_mul K
  · have hk := mul_le_mul_of_nonneg_left hbase hK
    rw [← integral_const_mul] at hk
    simpa only [mul_add,mul_assoc,N,D] using hk

/-- After the outer radius is chosen, the potential derivative cost is one
fixed O(1) constant, uniformly in temperature. The two scalar-gradient costs
remain available to the scalar-cutoff and slope absorption estimates. -/
theorem actual_exterior_scalar_test_eventual_gradient_bound
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (hLW : LiWangMomentStatement g f) {m : ℝ} (hm : 0 < m)
    (hfloor : ∀ x, m ≤ metricScalarAt g x)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (F : ℝ) :
    ∃ H C : ℝ, 0 ≤ H ∧ 0 ≤ C ∧ ∀ T ≥ (4:ℝ), ∀ K : ℝ, 0 ≤ K →
      let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
      let G := gaussianWeight (f : M → ℝ) T
      ∀ᶠ l : ℕ in atTop,
        (∫ x, K * Real.sqrt (normGradSqFun g
          (exteriorScalarCutoffTest g f h hh F l) x) * G x ∂μ) ≤
          K * H * (C + 1) +
            K * ∫ x, exteriorScalarCutoffScalarDensity g f h F l x * G x ∂μ := by
  obtain ⟨H,C,hH,hC,hbound⟩ := actual_exterior_scalar_test_integrated_gradient_bound
    hn hdim hLW hm hfloor h hh F
  refine ⟨H,C,hH,hC,?_⟩
  intro T hT K hK μ G
  obtain ⟨hlim,hestimate⟩ := hbound T hT
  have hsmall := hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [hsmall] with l hl
  have hb := (hestimate l K hK).2
  have hs : C + (∫ x, Real.sqrt (normGradSqFun g
      (scalarTailExteriorCutoff f l) x) * G x ∂μ) ≤ C + 1 := add_le_add le_rfl hl.le
  have hc := mul_le_mul_of_nonneg_left hs (mul_nonneg hK hH)
  exact hb.trans (add_le_add hc le_rfl)

end RicciFlow.VolumeDichotomy
