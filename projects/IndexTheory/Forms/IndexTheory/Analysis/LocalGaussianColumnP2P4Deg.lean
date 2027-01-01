import IndexTheory.Analysis.LocalGaussianColumnParametrixDeg
import IndexTheory.Geometry.BranchEnergyChartBound
import IndexTheory.Analysis.BranchGaussianBanachApproximation
import IndexTheory.Geometry.MetricFormCauchySchwarz
import IndexTheory.Geometry.MetricFormPairingParameter
import DifferentialGeometry.Analysis.Integration.Measure.ChartIntegral
import DifferentialGeometry.Analysis.Integration.Measure.Chart.Density
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Topology.UrysohnsLemma

/-!
# Local Gaussian-column parametrix: column bounds (P2) and weak initial condition (P4')

For the cut-off Gaussian column `P p a s` of `exists_local_gaussianColumn_residual_boundDeg`
(centre `p`, input `a`, time `s`): the integral of its fibre norm against any cutoff over the centre
variable, and its integral over the evaluation variable, are bounded uniformly for `0 < s ≤ 1`;
and its pairing with any smooth form tends to the value of that form against the centre value as
`s → 0⁺`.
-/

noncomputable section

namespace IndexTheory


section ChartGaussianCutoff
open Manifold MeasureTheory Set Filter Topology DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold

/-- A continuous function times a function continuous on an open set containing the closed support
of the first one is continuous. -/
theorem continuous_mul_of_continuousOn_of_tsupport_subset {X : Type*} [TopologicalSpace X]
    {ψ F : X → ℝ} {V : Set X} (hV : IsOpen V) (hψ : Continuous ψ) (hF : ContinuousOn F V)
    (hs : tsupport ψ ⊆ V) : Continuous (fun x => ψ x * F x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ V
  · exact hψ.continuousAt.mul (hF.continuousAt (hV.mem_nhds hx))
  · have hxs : x ∉ tsupport ψ := fun h => hx (hs h)
    have hev : (fun _ : X => (0 : ℝ)) =ᶠ[𝓝 x] fun y => ψ y * F y := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxs] with y hy
      simp only [Pi.zero_apply] at hy
      rw [hy, zero_mul]
    exact continuousAt_const.congr hev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

private local instance cgMeasE : MeasurableSpace E := borel E
private local instance cgBorelE : BorelSpace E := ⟨rfl⟩
private local instance cgMeasM : MeasurableSpace M := borel M
private local instance cgBorelM : BorelSpace M := ⟨rfl⟩

/-- The real Gaussian `exp(-b ‖v − w‖²)` is integrable on a finite-dimensional inner product space
for the volume measure. -/
private theorem integrable_rexp_neg_mul_sq_norm_sub_P4 {b : ℝ} (hb : 0 < b) (w : E) :
    Integrable (fun v : E => Real.exp (-b * ‖v - w‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (b : ℂ))
    (by simpa using hb) 0 0).norm
  have h' : Integrable (fun v : E => Real.exp (-b * ‖v‖ ^ 2)) := by
    refine h.congr (Eventually.of_forall fun v => ?_)
    simp only [zero_mul, add_zero, Complex.norm_exp]
    congr 1
    simp [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  exact h'.comp_sub_right w

/-- The Gaussian integral `∫ exp(-b ‖v − w‖²) dv = (π/b)^{n/2}`. -/
private theorem integral_rexp_neg_mul_sq_norm_sub_P4 {b : ℝ} (hb : 0 < b) (w : E) :
    ∫ v : E, Real.exp (-b * ‖v - w‖ ^ 2) = (Real.pi / b) ^ (Module.finrank ℝ E / 2 : ℝ) := by
  rw [integral_sub_right_eq_self (fun v : E => Real.exp (-b * ‖v‖ ^ 2)) w]
  exact GaussianFourier.integral_rexp_neg_mul_sq_norm hb

/-- **Chart Gaussian bound for cutoffs.** For a compact set `Kc` in the domain of the chart
`κ = extChartAt I c` and `c₁ > 0` there is one constant bounding
`∫ ψ(x) (4πt)^{-n/2} exp(-c₁ ‖κ x − z‖² / (2t)) dvol(x)` for all cutoffs `0 ≤ ψ ≤ 1` supported in
`Kc`, all centres `z ∈ E` and all `t > 0`. -/
theorem exists_chart_gaussian_cutoff_integral_bound
    (g : SmoothRiemannianMetric I M) (c : M) {Kc : Set M} (hKc : IsCompact Kc)
    (hKcs : Kc ⊆ (chartAt H c).source) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : M → ℝ, Continuous ψ → (∀ p, 0 ≤ ψ p ∧ ψ p ≤ 1) → tsupport ψ ⊆ Kc →
      ∀ z : E, ∀ t : ℝ, 0 < t →
        ∫ x, ψ x * ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-(c₁ / (2 * t)) * ‖extChartAt I c x - z‖ ^ 2))
          ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ C := by
  classical
  have hbase : (trivializationAt E (TangentSpace I) c).baseSet = (chartAt H c).source := by
    rw [TangentBundle.trivializationAt_baseSet]
  have hdc : ContinuousOn (chartDensity g c) Kc :=
    ((chartDensity_contMDiffOn g c).continuousOn).mono (by rw [hbase]; exact hKcs)
  obtain ⟨D₀, hD₀⟩ := hKc.exists_bound_of_continuousOn hdc
  let D := max D₀ 0
  let n : ℝ := Module.finrank ℝ E
  let κ := (modelHaar (E := E)).addHaarScalarFactor (volume : Measure E)
  refine ⟨D * κ * (2 * c₁) ^ (-n / 2), by positivity, ?_⟩
  intro ψ hψc hψ hψK z t ht
  have hb : 0 < c₁ / (2 * t) := by positivity
  let f : M → ℝ := fun x => ψ x * ((4 * Real.pi * t) ^ (-n / 2) *
    Real.exp (-(c₁ / (2 * t)) * ‖extChartAt I c x - z‖ ^ 2))
  have hFc : ContinuousOn (fun x => (4 * Real.pi * t) ^ (-n / 2) *
      Real.exp (-(c₁ / (2 * t)) * ‖extChartAt I c x - z‖ ^ 2)) (chartAt H c).source := by
    apply continuousOn_const.mul
    apply Real.continuous_exp.comp_continuousOn
    apply continuousOn_const.mul
    apply ContinuousOn.pow
    apply ContinuousOn.norm
    apply ContinuousOn.sub _ continuousOn_const
    exact (continuousOn_extChartAt c).mono (by rw [extChartAt_source])
  have hfc : Continuous f :=
    continuous_mul_of_continuousOn_of_tsupport_subset (chartAt H c).open_source hψc hFc
      (hψK.trans hKcs)
  have hfs : tsupport f ⊆ tsupport ψ := by
    apply closure_mono
    intro p hp
    simp only [Function.mem_support, f] at hp ⊢
    intro h0; exact hp (by rw [h0, zero_mul])
  have hfK : tsupport f ⊆ Kc := hfs.trans hψK
  have hfcs : HasCompactSupport f := hKc.of_isClosed_subset (isClosed_tsupport f) hfK
  rw [integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset g c hfcs
    (hfK.trans hKcs) hfc.aestronglyMeasurable]
  let G : E → ℝ := fun y => D * ((4 * Real.pi * t) ^ (-n / 2) *
    Real.exp (-(c₁ / (2 * t)) * ‖y - z‖ ^ 2))
  have hGi : Integrable G (volume : Measure E) :=
    ((integrable_rexp_neg_mul_sq_norm_sub_P4 hb z).const_mul _).const_mul _
  have hGi' : Integrable G (modelHaar (E := E)) := by
    rw [MeasureTheory.Measure.isAddLeftInvariant_eq_smul (modelHaar (E := E)) (volume : Measure E)]
    exact hGi.smul_measure ENNReal.coe_ne_top
  have hGnn : ∀ y, 0 ≤ G y := fun y => by positivity
  have hpt : ∀ y ∈ (extChartAt I c).target,
      chartDensity g c ((extChartAt I c).symm y) * f ((extChartAt I c).symm y) ≤ G y := by
    intro y hy
    by_cases hψ0 : ψ ((extChartAt I c).symm y) = 0
    · simp only [f, hψ0, zero_mul, mul_zero]; exact hGnn y
    · have hpK : (extChartAt I c).symm y ∈ Kc :=
        hψK (subset_tsupport ψ (by simpa [Function.mem_support] using hψ0))
      have hden : chartDensity g c ((extChartAt I c).symm y) ≤ D :=
        (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hD₀ _ hpK)) |>.trans
          (le_max_left _ _)
      have hyy : extChartAt I c ((extChartAt I c).symm y) = y := (extChartAt I c).right_inv hy
      have hψ1 := (hψ ((extChartAt I c).symm y)).2
      calc chartDensity g c ((extChartAt I c).symm y) * f ((extChartAt I c).symm y)
          ≤ D * f ((extChartAt I c).symm y) := by
            apply mul_le_mul_of_nonneg_right hden
            simp only [f]; have := (hψ ((extChartAt I c).symm y)).1; positivity
        _ ≤ G y := by
            apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
            simp only [f, hyy]
            calc ψ ((extChartAt I c).symm y) * ((4 * Real.pi * t) ^ (-n / 2) *
                  Real.exp (-(c₁ / (2 * t)) * ‖y - z‖ ^ 2))
                ≤ 1 * ((4 * Real.pi * t) ^ (-n / 2) *
                  Real.exp (-(c₁ / (2 * t)) * ‖y - z‖ ^ 2)) :=
                  mul_le_mul_of_nonneg_right hψ1 (by positivity)
              _ = _ := one_mul _
  calc ∫ y in (extChartAt I c).target,
        chartDensity g c ((extChartAt I c).symm y) * f ((extChartAt I c).symm y) ∂modelHaar
      ≤ ∫ y in (extChartAt I c).target, G y ∂modelHaar := by
        apply integral_mono_of_nonneg
        · exact ae_restrict_of_forall_mem (isOpen_extChartAt_target c).measurableSet
            (fun y hy => by
              have h1 : 0 ≤ chartDensity g c ((extChartAt I c).symm y) := Real.sqrt_nonneg _
              have h2 : 0 ≤ f ((extChartAt I c).symm y) := by
                simp only [f]; have := (hψ ((extChartAt I c).symm y)).1; positivity
              exact mul_nonneg h1 h2)
        · exact hGi'.integrableOn
        · exact ae_restrict_of_forall_mem (isOpen_extChartAt_target c).measurableSet hpt
    _ ≤ ∫ y, G y ∂modelHaar := setIntegral_le_integral hGi' (Eventually.of_forall hGnn)
    _ = D * κ * (2 * c₁) ^ (-n / 2) := by
        rw [MeasureTheory.Measure.isAddLeftInvariant_eq_smul (modelHaar (E := E))
          (volume : Measure E), integral_smul_nnreal_measure]
        simp only [G, integral_const_mul]
        rw [integral_rexp_neg_mul_sq_norm_sub_P4 hb]
        simp only [NNReal.smul_def, smul_eq_mul]
        have h4 : (0 : ℝ) < 4 * Real.pi * t := by positivity
        have hpi : (Real.pi / (c₁ / (2 * t))) = (4 * Real.pi * t) * (2 * c₁)⁻¹ := by
          field_simp; ring
        rw [hpi, Real.mul_rpow h4.le (by positivity),
          show (Module.finrank ℝ E / 2 : ℝ) = n / 2 from rfl]
        have hcancel : (4 * Real.pi * t) ^ (-n / 2) * (4 * Real.pi * t) ^ (n / 2) = 1 := by
          rw [← Real.rpow_add h4, show -n / 2 + n / 2 = 0 by ring, Real.rpow_zero]
        have hinv : ((2 * c₁)⁻¹) ^ (n / 2) = (2 * c₁) ^ (-n / 2) := by
          rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_div]
        rw [hinv]
        calc (κ : ℝ) * (D * ((4 * Real.pi * t) ^ (-n / 2) *
              ((4 * Real.pi * t) ^ (n / 2) * (2 * c₁) ^ (-n / 2))))
            = (κ : ℝ) * (D * (((4 * Real.pi * t) ^ (-n / 2) * (4 * Real.pi * t) ^ (n / 2)) *
              (2 * c₁) ^ (-n / 2))) := by ring
          _ = _ := by rw [hcancel]; ring

end ChartGaussianCutoff

section FibreNormHelpersP
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem inner_smul_right_p (g : SmoothRiemannianMetric I M) (x : M) (r : ℝ)
    (α β : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x α (r • β) = r * metricExteriorInnerAt g x α β := by
  rw [metricExteriorInnerAt_symm, metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm]

private theorem inner_sum_right_p (g : SmoothRiemannianMetric I M) (x : M) {ι : Type*}
    (s : Finset ι) (α : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)
    (β : ι → TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x α (∑ i ∈ s, β i) = ∑ i ∈ s, metricExteriorInnerAt g x α (β i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := inner_smul_right_p g x 0 α 0
    rw [zero_smul, zero_mul] at h
    exact h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, metricExteriorInnerAt_symm,
      metricExteriorInnerAt_add_left, metricExteriorInnerAt_symm g x (β a),
      metricExteriorInnerAt_symm g x (∑ i ∈ s, β i), ih]

private theorem sqrt_inner_add_le_p (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) :
    Real.sqrt (metricExteriorInnerAt g x (v + w) (v + w)) ≤
      Real.sqrt (metricExteriorInnerAt g x v v) + Real.sqrt (metricExteriorInnerAt g x w w) := by
  have ha := metricExteriorInnerAt_self_nonneg g x v
  have hb := metricExteriorInnerAt_self_nonneg g x w
  have hcs := metricExteriorInnerAt_sq_le g x v w
  have hc : metricExteriorInnerAt g x v w ≤
      Real.sqrt (metricExteriorInnerAt g x v v) * Real.sqrt (metricExteriorInnerAt g x w w) := by
    rw [← Real.sqrt_mul ha]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : metricExteriorInnerAt g x (v + w) (v + w) =
      metricExteriorInnerAt g x v v + 2 * metricExteriorInnerAt g x v w +
        metricExteriorInnerAt g x w w := by
    rw [metricExteriorInnerAt_add_left, metricExteriorInnerAt_symm g x v (v + w),
      metricExteriorInnerAt_symm g x w (v + w), metricExteriorInnerAt_add_left,
      metricExteriorInnerAt_add_left, metricExteriorInnerAt_symm g x w v]
    ring
  rw [Real.sqrt_le_left (by positivity), hexp]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

private theorem sqrt_inner_smul_p (g : SmoothRiemannianMetric I M) (x : M) (r : ℝ)
    (v : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) :
    Real.sqrt (metricExteriorInnerAt g x (r • v) (r • v)) =
      |r| * Real.sqrt (metricExteriorInnerAt g x v v) := by
  rw [metricExteriorInnerAt_smul_left, inner_smul_right_p, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

private theorem sqrt_inner_sum_le_p (g : SmoothRiemannianMetric I M) (x : M) {ι : Type*}
    (s : Finset ι) (v : ι → TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) :
    Real.sqrt (metricExteriorInnerAt g x (∑ i ∈ s, v i) (∑ i ∈ s, v i)) ≤
      ∑ i ∈ s, Real.sqrt (metricExteriorInnerAt g x (v i) (v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := sqrt_inner_smul_p g x 0 (0 : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)
    rw [zero_smul, abs_zero, zero_mul] at h
    rw [h]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (sqrt_inner_add_le_p g x _ _).trans (add_le_add (le_refl _) ih)

end FibreNormHelpersP

section LocalParametrixP2P4
open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
private abbrev p2p4TangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [p2p4TangentContinuity (I := I) (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
private local instance p2p4Complete : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance p2p4FD : FiniteDimensional ℝ (E [⋀^Fin m]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite
private local instance p2p4MeasM : MeasurableSpace M := borel M
private local instance p2p4BorelM : BorelSpace M := ⟨rfl⟩

/-- **Local Gaussian-column parametrix: (P2) and (P4').** Under the hypotheses of
`exists_local_gaussianColumn_residual_boundDeg`, after shrinking `D`, the cut-off Gaussian column
`P p a s = bundleGaussianPolynomial n (e p) (χ² • C p a ·) N s` (centre `p`) moreover satisfies:
* (P2, centres) for each radius `r` one constant bounds `∫ ψ(p) |P p a s x| dvol(p)` for all
  cutoffs `0 ≤ ψ ≤ 1` supported in `closure U`, inputs `‖a‖ ≤ r`, points `x` and `0 < s ≤ 1`;
* (P2, points) for each radius `r` one constant bounds `∫ |P p a s x| dvol(x)` for all centres in
  `closure U`, inputs `‖a‖ ≤ r` and `0 < s ≤ 1`;
* (P4', pointwise) for every centre `p ∈ closure U`, input `a` and smooth form `h`,
  `∫ ⟨h(x), P p a s x⟩ dvol(x) → ⟨h(p), C p a 0 p⟩` as `s → 0⁺`.
Here `|·|` is the exterior fibre norm. -/
theorem exists_local_gaussianColumn_parametrix_P2P4Deg_rate
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {c : M} (B : DiagonalInverseBranch g hEnorm c)
    {D : Set (M × M)} (hD : IsOpen D) (hcD : (c, c) ∈ D) (hDB : D ⊆ B.dom)
    (K : ContMDiffSection I ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))
    (C : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)
    (hC : ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    (N : ℕ)
    (hR : ∀ z ∈ D, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (s : ℝ), 0 < s →
      deriv (fun r => bundleGaussianPolynomial (Module.finrank ℝ E : ℝ)
          (branchEnergy g (B.fixed z.1)) (fun j => C z.1 a j) N r z.2) s -
        (rawBundleConnLap g ((LeviCivita g).alternating m)
            (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s) z.2 -
          K z.2 (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ)
              (branchEnergy g (B.fixed z.1)) (fun j => C z.1 a j) N s z.2)) =
        (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-branchEnergy g (B.fixed z.1) z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating m) (C z.1 a N) z.2 -
            K z.2 (C z.1 a N z.2)))
    (rate : ℕ) (hN : rate + 6 ≤ N) (hd : (Module.finrank ℝ E : ℝ) ≤ 4) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ IsCompact (closure U) ∧ (∀ p ∈ closure U, (p, p) ∈ D) ∧
      ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
        (∀ p ∈ closure U, χ =ᶠ[𝓝 p] 1) ∧ (∀ p ∈ closure U, ∀ q ∈ tsupport χ, (p, q) ∈ D) ∧
      ∃ (V : Set M) (e : M → M → ℝ), IsOpen V ∧ closure U ⊆ V ∧
        closure U ⊆ (chartAt H c).source ∧ range χ ⊆ Icc 0 1 ∧
        ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ) ∧
        (∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
          (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
          (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
            TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)))
          ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M))) ∧
        (∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ closure U, ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ‖a‖ ≤ r →
          ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
          let P := bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e p)
            (fun j y => χ y ^ 2 • C p a j y) N s
          let Rq := ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-e p q / (2 * s))) •
            ((e p q / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
                (∑ k ∈ Finset.range (N + 1), s ^ k • (χ q ^ 2 • C p a k q)) +
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • (χ q ^ 2 • C p a k q)) -
            (rawBundleConnLap g ((LeviCivita g).alternating m) P q - K q (P q))
          metricExteriorInnerAt g q Rq Rq ≤ A * s ^ (2 * rate + 4)) ∧
        (∀ r c₁ : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ closure U, ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ‖a‖ ≤ r →
          ∀ s ∈ Ioc (0 : ℝ) 1,
          let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
            rawBundleConnLap g ((LeviCivita g).alternating m) σ x - K x (σ x)
          let Rf : ∀ q : M, TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ := fun q =>
            ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
                Real.exp (-e p q / (2 * s))) •
              ((e p q / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
                  (∑ k ∈ Finset.range (N + 1), s ^ k • (χ q ^ 2 • C p a k q)) +
                ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • (χ q ^ 2 • C p a k q)) -
              L (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e p)
                (fun j y => χ y ^ 2 • C p a j y) N s) q
          let Λ₀ := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
            c₁ • σ x - L σ x
          ∀ q : M, metricExteriorInnerAt g q ((Λ₀^[2]) Rf q) ((Λ₀^[2]) Rf q) ≤ A * s ^ (2 * rate)) ∧
        let P := fun (p : M) (a : E [⋀^Fin m]→L[ℝ] ℝ) (s : ℝ) =>
          bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e p)
            (fun j y => χ y ^ 2 • C p a j y) N s
        (∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ ψ : M → ℝ, Continuous ψ → (∀ p, 0 ≤ ψ p ∧ ψ p ≤ 1) →
          tsupport ψ ⊆ closure U → ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ‖a‖ ≤ r → ∀ x : M,
          ∀ s ∈ Ioc (0 : ℝ) 1,
          ∫ p, ψ p * Real.sqrt (metricExteriorInnerAt g x (P p a s x) (P p a s x))
            ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ A) ∧
        (∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ closure U, ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ‖a‖ ≤ r →
          ∀ s ∈ Ioc (0 : ℝ) 1,
          ∫ x, Real.sqrt (metricExteriorInnerAt g x (P p a s x) (P p a s x))
            ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ A) ∧
        (∀ p ∈ closure U, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (h : DifferentialForm I M m),
          Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (P p a s x)
              ∂riemannianVolumeMeasure (I := I) (M := M) g)
            (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g p (h p) (C p a 0 p)))) := by
  classical
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  obtain ⟨D₁, hD₁, hcD₁, hD₁B, hD₁c, hbound⟩ := exists_branchEnergy_ge_chart_sq g hEnorm B
  let D' : Set (M × M) := (D ∩ D₁) ∩ (univ ×ˢ (chartAt H c).source)
  have hD' : IsOpen D' := (hD.inter hD₁).inter (isOpen_univ.prod (chartAt H c).open_source)
  have hcD' : (c, c) ∈ D' := ⟨⟨hcD, hcD₁⟩, mem_univ _, mem_chart_source H c⟩
  have hD'B : D' ⊆ B.dom := fun z hz => hDB hz.1.1
  have hD'D : D' ⊆ D := fun z hz => hz.1.1
  have hC' : ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D'} := fun j => (hC j).mono (fun z hz => hD'D hz)
  obtain ⟨U, hU, hcU, hUc, hdiag, -, χ, hχ, hχc, hχ1, hrχ, hstar, hχD, V, e, hV, hUV, he, he0,
    hediag, heχ, hβ, hres3, hiter⟩ :=
    exists_local_gaussianColumn_residual_boundDeg_rate g hEnorm B hD' hcD' hD'B K C hC' N
      (fun z hz a s hs => hR z (hD'D hz) a s hs) rate hN hd
  let κ := extChartAt I c
  let n : ℝ := Module.finrank ℝ E
  -- chart memberships
  have hUch : closure U ⊆ (chartAt H c).source := fun p hp => hD₁c (p, p) (hdiag p hp).1.2
  have hcUc : c ∈ closure U := subset_closure hcU
  have hχch : tsupport χ ⊆ (chartAt H c).source := fun q hq => (hχD c hcUc q hq).2.2
  -- quadratic energy lower bound on the compact set of pairs
  obtain ⟨c₁, hc₁, hc₁b⟩ := hbound (closure U ×ˢ tsupport χ) (hUc.prod hχc)
    (fun z hz => (hχD z.1 hz.1 z.2 hz.2).1.2)
  have hlow : ∀ p ∈ closure U, ∀ x ∈ tsupport χ, c₁ * ‖κ x - κ p‖ ^ 2 ≤ e p x := by
    intro p hp x hx
    rw [heχ p hp x hx]
    exact hc₁b (p, x) ⟨hp, hx⟩
  -- the column and its fibre size
  let β := fun (p : M) (a : E [⋀^Fin m]→L[ℝ] ℝ) (j : ℕ) (y : M) => χ y ^ 2 • C p a j y
  let P := fun (p : M) (a : E [⋀^Fin m]→L[ℝ] ℝ) (s : ℝ) =>
    bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e p) (β p a) N s
  have hPapply : ∀ p a s x, P p a s x =
      ((4 * Real.pi * s) ^ (-n / 2) * Real.exp (-e p x / (2 * s))) •
        ∑ k ∈ Finset.range (N + 1), s ^ k • β p a k x := fun _ _ _ _ => rfl
  -- coefficient bounds over a compact parameter set
  have hcoef : ∀ r : ℝ, ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ p ∈ closure U, ∀ a : E [⋀^Fin m]→L[ℝ] ℝ,
      ‖a‖ ≤ r → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
        Real.sqrt (metricExteriorInnerAt g x (∑ k ∈ Finset.range (N + 1), s ^ k • β p a k x)
          (∑ k ∈ Finset.range (N + 1), s ^ k • β p a k x)) ≤ A₀ := by
    intro r
    have hKQ : IsCompact ((closure U ×ˢ Metric.closedBall (0 : E [⋀^Fin m]→L[ℝ] ℝ) r) ×ˢ
        (univ : Set M)) := (hUc.prod (isCompact_closedBall 0 r)).prod isCompact_univ
    have hsub : (closure U ×ˢ Metric.closedBall (0 : E [⋀^Fin m]→L[ℝ] ℝ) r) ×ˢ (univ : Set M) ⊆
        (V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M) :=
      fun z hz => ⟨⟨hUV hz.1.1, mem_univ _⟩, mem_univ _⟩
    have hj : ∀ j : ℕ, ∃ Bj : ℝ, ∀ z ∈ (closure U ×ˢ Metric.closedBall
        (0 : E [⋀^Fin m]→L[ℝ] ℝ) r) ×ˢ (univ : Set M),
        ‖metricExteriorInnerAt g z.2 (β z.1.1 z.1.2 j z.2) (β z.1.1 z.1.2 j z.2)‖ ≤ Bj := by
      intro j
      have hcont := (contMDiffOn_metricExteriorInnerAt_partial (IP := I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ))
        g (α := fun (ζ : M × (E [⋀^Fin m]→L[ℝ] ℝ)) y => β ζ.1 ζ.2 j y)
        (β := fun (ζ : M × (E [⋀^Fin m]→L[ℝ] ℝ)) y => β ζ.1 ζ.2 j y) (hβ j) (hβ j)).continuousOn
      exact hKQ.exists_bound_of_continuousOn (hcont.mono hsub)
    choose Bj hBj using hj
    refine ⟨∑ k ∈ Finset.range (N + 1), Real.sqrt (max (Bj k) 0),
      Finset.sum_nonneg (fun k _ => Real.sqrt_nonneg _), ?_⟩
    intro p hp a ha s hs x
    refine (sqrt_inner_sum_le_p g x _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
    rw [sqrt_inner_smul_p]
    have hsk : |s ^ k| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hs.1.le k)]; exact pow_le_one₀ hs.1.le hs.2
    have hb := hBj k ((p, a), x) ⟨⟨hp, mem_closedBall_zero_iff.mpr ha⟩, mem_univ _⟩
    have hb' : metricExteriorInnerAt g x (β p a k x) (β p a k x) ≤ max (Bj k) 0 :=
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hb)).trans (le_max_left _ _)
    calc |s ^ k| * Real.sqrt (metricExteriorInnerAt g x (β p a k x) (β p a k x))
        ≤ 1 * Real.sqrt (max (Bj k) 0) :=
          mul_le_mul hsk (Real.sqrt_le_sqrt hb') (Real.sqrt_nonneg _) zero_le_one
      _ = _ := one_mul _
  -- pointwise Gaussian domination of the column
  have hdom : ∀ r : ℝ, ∀ A₀ : ℝ, 0 ≤ A₀ → (∀ p ∈ closure U, ∀ a : E [⋀^Fin m]→L[ℝ] ℝ,
      ‖a‖ ≤ r → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
        Real.sqrt (metricExteriorInnerAt g x (∑ k ∈ Finset.range (N + 1), s ^ k • β p a k x)
          (∑ k ∈ Finset.range (N + 1), s ^ k • β p a k x)) ≤ A₀) →
      ∀ p ∈ closure U, ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ‖a‖ ≤ r → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
        Real.sqrt (metricExteriorInnerAt g x (P p a s x) (P p a s x)) ≤
          A₀ * (if x ∈ tsupport χ then (4 * Real.pi * s) ^ (-n / 2) *
            Real.exp (-(c₁ / (2 * s)) * ‖κ x - κ p‖ ^ 2) else 0) := by
    intro r A₀ hA₀ hA p hp a ha s hs x
    have hs0 := hs.1
    rw [hPapply, sqrt_inner_smul_p]
    have hG : 0 ≤ (4 * Real.pi * s) ^ (-n / 2) * Real.exp (-e p x / (2 * s)) := by positivity
    rw [abs_of_nonneg hG]
    split_ifs with hx
    · have hel := hlow p hp x hx
      have hexp : Real.exp (-e p x / (2 * s)) ≤
          Real.exp (-(c₁ / (2 * s)) * ‖κ x - κ p‖ ^ 2) := by
        apply Real.exp_le_exp.mpr
        rw [neg_mul, neg_div, neg_le_neg_iff, div_mul_eq_mul_div,
          div_le_div_iff_of_pos_right (by positivity)]
        exact hel
      calc (4 * Real.pi * s) ^ (-n / 2) * Real.exp (-e p x / (2 * s)) *
            Real.sqrt (metricExteriorInnerAt g x (∑ k ∈ Finset.range (N + 1), s ^ k • β p a k x)
              (∑ k ∈ Finset.range (N + 1), s ^ k • β p a k x))
          ≤ ((4 * Real.pi * s) ^ (-n / 2) * Real.exp (-(c₁ / (2 * s)) * ‖κ x - κ p‖ ^ 2)) * A₀ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) (hA p hp a ha s hs x)
              (Real.sqrt_nonneg _) (by positivity)
        _ = _ := mul_comm _ _
    · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hz : ∑ k ∈ Finset.range (N + 1), s ^ k • β p a k x = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        simp only [β, hχx]
        simp
      rw [hz, mul_zero]
      have h0 := sqrt_inner_smul_p g x 0 (0 : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)
      rw [zero_smul, abs_zero, zero_mul] at h0
      rw [h0, mul_zero]
  refine ⟨U, hU, hcU, hUc, fun p hp => hD'D (hdiag p hp), χ, hχ, hχc, hχ1,
    fun p hp q hq => hD'D (hχD p hp q hq), V, e, hV, hUV, hUch, hrχ, he, hβ, hres3, hiter, ?_, ?_, ?_⟩
  · -- (P2), integration over centres
    intro r
    obtain ⟨A₀, hA₀, hA⟩ := hcoef r
    obtain ⟨Cc, hCc, hCcb⟩ := exists_chart_gaussian_cutoff_integral_bound g c hUc hUch hc₁
    refine ⟨A₀ * Cc, mul_nonneg hA₀ hCc, ?_⟩
    intro ψ hψc hψ hψU a ha x s hs
    have hs0 := hs.1
    let F : M → ℝ := fun p => ψ p * ((4 * Real.pi * s) ^ (-n / 2) *
      Real.exp (-(c₁ / (2 * s)) * ‖κ p - κ x‖ ^ 2))
    have hFc : Continuous F := by
      apply continuous_mul_of_continuousOn_of_tsupport_subset (chartAt H c).open_source hψc _
        (hψU.trans hUch)
      apply continuousOn_const.mul
      apply Real.continuous_exp.comp_continuousOn
      apply continuousOn_const.mul
      apply ContinuousOn.pow
      apply ContinuousOn.norm
      apply ContinuousOn.sub _ continuousOn_const
      exact (continuousOn_extChartAt c).mono (by rw [extChartAt_source])
    have hFs : HasCompactSupport F := by
      apply hUc.of_isClosed_subset (isClosed_tsupport F)
      refine (closure_mono ?_).trans ((closure_mono (subset_tsupport ψ)).trans ?_)
      · intro p hp
        simp only [Function.mem_support, F] at hp ⊢
        intro h0; exact hp (by rw [h0, zero_mul])
      · exact closure_minimal hψU isClosed_closure
    have hFi : Integrable F (riemannianVolumeMeasure (I := I) (M := M) g) :=
      hFc.integrable_of_hasCompactSupport hFs
    calc ∫ p, ψ p * Real.sqrt (metricExteriorInnerAt g x (P p a s x) (P p a s x))
          ∂riemannianVolumeMeasure (I := I) (M := M) g
        ≤ ∫ p, A₀ * F p ∂riemannianVolumeMeasure (I := I) (M := M) g := by
          apply integral_mono_of_nonneg
          · exact Eventually.of_forall (fun p => mul_nonneg (hψ p).1 (Real.sqrt_nonneg _))
          · exact hFi.const_mul A₀
          · refine Eventually.of_forall (fun p => ?_)
            by_cases hψ0 : ψ p = 0
            · simp only [hψ0, zero_mul, F, mul_zero]; rfl
            · have hpU : p ∈ closure U :=
                hψU (subset_tsupport ψ (by simpa [Function.mem_support] using hψ0))
              have h1 := hdom r A₀ hA₀ hA p hpU a ha s hs x
              have hψ1 := (hψ p).2
              have hψ00 := (hψ p).1
              simp only [F]
              split_ifs at h1 with hx
              · rw [norm_sub_rev] at h1
                calc ψ p * Real.sqrt (metricExteriorInnerAt g x (P p a s x) (P p a s x))
                    ≤ ψ p * (A₀ * ((4 * Real.pi * s) ^ (-n / 2) *
                        Real.exp (-(c₁ / (2 * s)) * ‖κ p - κ x‖ ^ 2))) :=
                      mul_le_mul_of_nonneg_left h1 hψ00
                  _ = _ := by ring
              · rw [mul_zero] at h1
                have h0 : Real.sqrt (metricExteriorInnerAt g x (P p a s x) (P p a s x)) = 0 :=
                  le_antisymm h1 (Real.sqrt_nonneg _)
                rw [h0, mul_zero]; positivity
      _ = A₀ * ∫ p, F p ∂riemannianVolumeMeasure (I := I) (M := M) g := integral_const_mul _ _
      _ ≤ A₀ * Cc := mul_le_mul_of_nonneg_left (hCcb ψ hψc hψ hψU (κ x) s hs0) hA₀
  · -- (P2), integration over points
    intro r
    obtain ⟨A₀, hA₀, hA⟩ := hcoef r
    obtain ⟨Kx, hKx, hχKx, hKxs⟩ := exists_compact_between hχc (chartAt H c).open_source hχch
    obtain ⟨ψ₀, hψ₀1, hψ₀0, -, hψ₀r⟩ := exists_continuous_one_zero_of_isCompact hχc
      isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hχKx)
    have hψ₀K : tsupport ψ₀ ⊆ Kx := by
      apply closure_minimal _ hKx.isClosed
      intro y hy
      by_contra hyK
      exact hy (hψ₀0 (fun h => hyK (interior_subset h)))
    obtain ⟨Cx, hCx, hCxb⟩ := exists_chart_gaussian_cutoff_integral_bound g c hKx hKxs hc₁
    refine ⟨A₀ * Cx, mul_nonneg hA₀ hCx, ?_⟩
    intro p hp a ha s hs
    have hs0 := hs.1
    let F : M → ℝ := fun x => ψ₀ x * ((4 * Real.pi * s) ^ (-n / 2) *
      Real.exp (-(c₁ / (2 * s)) * ‖κ x - κ p‖ ^ 2))
    have hFc : Continuous F := by
      apply continuous_mul_of_continuousOn_of_tsupport_subset (chartAt H c).open_source
        ψ₀.continuous _ (hψ₀K.trans hKxs)
      apply continuousOn_const.mul
      apply Real.continuous_exp.comp_continuousOn
      apply continuousOn_const.mul
      apply ContinuousOn.pow
      apply ContinuousOn.norm
      apply ContinuousOn.sub _ continuousOn_const
      exact (continuousOn_extChartAt c).mono (by rw [extChartAt_source])
    have hFs : HasCompactSupport F := by
      apply hKx.of_isClosed_subset (isClosed_tsupport F)
      refine (closure_mono ?_).trans hψ₀K
      intro y hy
      simp only [Function.mem_support, F] at hy ⊢
      intro h0; exact hy (by rw [h0, zero_mul])
    have hFi : Integrable F (riemannianVolumeMeasure (I := I) (M := M) g) :=
      hFc.integrable_of_hasCompactSupport hFs
    calc ∫ x, Real.sqrt (metricExteriorInnerAt g x (P p a s x) (P p a s x))
          ∂riemannianVolumeMeasure (I := I) (M := M) g
        ≤ ∫ x, A₀ * F x ∂riemannianVolumeMeasure (I := I) (M := M) g := by
          apply integral_mono_of_nonneg
          · exact Eventually.of_forall (fun x => Real.sqrt_nonneg _)
          · exact hFi.const_mul A₀
          · refine Eventually.of_forall (fun x => ?_)
            have h1 := hdom r A₀ hA₀ hA p hp a ha s hs x
            simp only [F]
            split_ifs at h1 with hx
            · rw [hψ₀1 hx, Pi.one_apply, one_mul]; exact h1
            · rw [mul_zero] at h1
              have h0 : Real.sqrt (metricExteriorInnerAt g x (P p a s x) (P p a s x)) = 0 :=
                le_antisymm h1 (Real.sqrt_nonneg _)
              rw [h0]
              have := (hψ₀r x).1
              positivity
      _ = A₀ * ∫ x, F x ∂riemannianVolumeMeasure (I := I) (M := M) g := integral_const_mul _ _
      _ ≤ A₀ * Cx := mul_le_mul_of_nonneg_left
          (hCxb ψ₀ ψ₀.continuous (fun x => hψ₀r x) hψ₀K (κ p) s hs0) hA₀
  · -- (P4'), pointwise weak initial condition
    intro p hp a h
    obtain ⟨V', hV', hKV', -, hsm', -⟩ :=
      exists_jointCutoffCoefficientFormsDeg hD' C hC' hχ hχc hUc hχD
    let A : ℕ → M → ℝ := fun j x =>
      metricExteriorInnerAt g x (h x) (χ x ^ (0 + 1) • C p a j x)
    have hA : ∀ k ≤ N, Continuous (A k) := by
      intro k _
      have hh : ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
          (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
          (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, h z.2⟩ :
            TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)))
          ((V' ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M)) :=
        (h.contMDiff.comp contMDiff_snd).contMDiffOn
      have hj := contMDiffOn_metricExteriorInnerAt_partial
        (IP := I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) g
        (α := fun (_ : M × (E [⋀^Fin m]→L[ℝ] ℝ)) y => h y)
        (β := fun (ζ : M × (E [⋀^Fin m]→L[ℝ] ℝ)) y => χ y ^ (0 + 1) • C ζ.1 ζ.2 k y) hh (hsm' 0 k)
      have hι : ContMDiff I ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I) ∞
          (fun x : M => ((p, a), x)) := contMDiff_const.prodMk contMDiff_id
      exact (hj.comp_contMDiff hι (fun x => ⟨⟨hKV' hp, mem_univ _⟩, mem_univ _⟩)).continuous
    have hlim := IndexTheory.Analysis.tendsto_integral_branch_gaussian_smul_polynomial
      (B.fixed p) N χ A hχ.continuous hχc (hχ1 p hp).self_of_nhds (hstar p hp) hA
    have hA0 : A 0 p = metricExteriorInnerAt g p (h p) (C p a 0 p) := by
      simp only [A, (hχ1 p hp).self_of_nhds, Pi.one_apply, one_pow, one_smul]
    rw [hA0] at hlim
    refine hlim.congr' (Eventually.of_forall (fun s => ?_))
    apply integral_congr_ae
    refine Eventually.of_forall (fun y => ?_)
    symm
    change metricExteriorInnerAt g y (h y) (P p a s y) = _
    rw [hPapply, inner_smul_right_p, inner_sum_right_p]
    simp only [inner_smul_right_p, β, A, smul_eq_mul, Finset.mul_sum]
    by_cases hy : y ∈ tsupport χ
    · rw [heχ p hp y hy]
      apply Finset.sum_congr rfl
      intro k _
      simp only [n, zero_add, pow_one]
      ring
    · have hχy : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hχy]


/-- The order-zero specialization of the rate-preserving local construction. -/
theorem exists_local_gaussianColumn_parametrix_P2P4Deg
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {c : M} (B : DiagonalInverseBranch g hEnorm c)
    {D : Set (M × M)} (hD : IsOpen D) (hcD : (c, c) ∈ D) (hDB : D ⊆ B.dom)
    (K : ContMDiffSection I ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))
    (C : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)
    (hC : ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    (N : ℕ)
    (hR : ∀ z ∈ D, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (s : ℝ), 0 < s →
      deriv (fun r => bundleGaussianPolynomial (Module.finrank ℝ E : ℝ)
          (branchEnergy g (B.fixed z.1)) (fun j => C z.1 a j) N r z.2) s -
        (rawBundleConnLap g ((LeviCivita g).alternating m)
            (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s) z.2 -
          K z.2 (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ)
              (branchEnergy g (B.fixed z.1)) (fun j => C z.1 a j) N s z.2)) =
        (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-branchEnergy g (B.fixed z.1) z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating m) (C z.1 a N) z.2 -
            K z.2 (C z.1 a N z.2)))
    (hN : 6 ≤ N) (hd : (Module.finrank ℝ E : ℝ) ≤ 4) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ IsCompact (closure U) ∧ (∀ p ∈ closure U, (p, p) ∈ D) ∧
      ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
        (∀ p ∈ closure U, χ =ᶠ[𝓝 p] 1) ∧ (∀ p ∈ closure U, ∀ q ∈ tsupport χ, (p, q) ∈ D) ∧
      ∃ (V : Set M) (e : M → M → ℝ), IsOpen V ∧ closure U ⊆ V ∧
        closure U ⊆ (chartAt H c).source ∧ range χ ⊆ Icc 0 1 ∧
        ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ) ∧
        (∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
          (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
          (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
            TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)))
          ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M))) ∧
        (∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ closure U, ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ‖a‖ ≤ r →
          ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
          let P := bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e p)
            (fun j y => χ y ^ 2 • C p a j y) N s
          let Rq := ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-e p q / (2 * s))) •
            ((e p q / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
                (∑ k ∈ Finset.range (N + 1), s ^ k • (χ q ^ 2 • C p a k q)) +
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • (χ q ^ 2 • C p a k q)) -
            (rawBundleConnLap g ((LeviCivita g).alternating m) P q - K q (P q))
          metricExteriorInnerAt g q Rq Rq ≤ A * s ^ 4) ∧
        (∀ r c₁ : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ closure U, ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ‖a‖ ≤ r →
          ∀ s ∈ Ioc (0 : ℝ) 1,
          let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
            rawBundleConnLap g ((LeviCivita g).alternating m) σ x - K x (σ x)
          let Rf : ∀ q : M, TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ := fun q =>
            ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
                Real.exp (-e p q / (2 * s))) •
              ((e p q / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
                  (∑ k ∈ Finset.range (N + 1), s ^ k • (χ q ^ 2 • C p a k q)) +
                ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • (χ q ^ 2 • C p a k q)) -
              L (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e p)
                (fun j y => χ y ^ 2 • C p a j y) N s) q
          let Λ₀ := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
            c₁ • σ x - L σ x
          ∀ q : M, metricExteriorInnerAt g q ((Λ₀^[2]) Rf q) ((Λ₀^[2]) Rf q) ≤ A) ∧
        let P := fun (p : M) (a : E [⋀^Fin m]→L[ℝ] ℝ) (s : ℝ) =>
          bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e p)
            (fun j y => χ y ^ 2 • C p a j y) N s
        (∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ ψ : M → ℝ, Continuous ψ → (∀ p, 0 ≤ ψ p ∧ ψ p ≤ 1) →
          tsupport ψ ⊆ closure U → ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ‖a‖ ≤ r → ∀ x : M,
          ∀ s ∈ Ioc (0 : ℝ) 1,
          ∫ p, ψ p * Real.sqrt (metricExteriorInnerAt g x (P p a s x) (P p a s x))
            ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ A) ∧
        (∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ closure U, ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ‖a‖ ≤ r →
          ∀ s ∈ Ioc (0 : ℝ) 1,
          ∫ x, Real.sqrt (metricExteriorInnerAt g x (P p a s x) (P p a s x))
            ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ A) ∧
        (∀ p ∈ closure U, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (h : DifferentialForm I M m),
          Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (P p a s x)
              ∂riemannianVolumeMeasure (I := I) (M := M) g)
            (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g p (h p) (C p a 0 p)))) := by
  simpa only [Nat.mul_zero, Nat.zero_add, pow_zero, mul_one] using
    exists_local_gaussianColumn_parametrix_P2P4Deg_rate g hEnorm B hD hcD hDB K C hC N hR 0 hN hd

end LocalParametrixP2P4

end IndexTheory
