/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.WeakCutoffRicciPairing
import RicciFlow.Analysis.Integration.ByParts.IntegrableWeightFlux
import RicciFlow.Analysis.Integration.Integral.CutoffUniformIntegral
import RicciFlow.Geometry.Metric.Distance.CompleteBallCutoffs
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Complete Ricci pairing by uniform first-order cutoff removal -/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Metric
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Complete moving-volume differentiation for an inhomogeneous conjugate
solution. Uniform source tails and first-order integral bounds remove one common
reference cutoff sequence. No cutoff Hessian, finite volume or global bound on
the solution itself is required. -/
theorem complete_ricci_pairing_hasDerivAt
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hflow : IsRicciFlowOn g (Icc a b)) (v h S : ℝ → M → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry v)
      (Ioo 0 (b - a) ×ˢ univ))
    (hh : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry h)
      (Ioo 0 (b - a) ×ˢ univ))
    (hS : ∀ t ∈ Ioo 0 (b - a), Continuous (S t))
    (hveq : ∀ t ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun s => v s x)
      (laplacian (LeviCivita (g (b - t))) (g (b - t)) (v t) x -
        metricScalarAt (g (b - t)) x * v t x + S t x) t)
    (hheq : ∀ t ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun s => h s x)
      (-laplacian (LeviCivita (g (b - t))) (g (b - t)) (h t) x) t)
    (q : SmoothRiemannianMetric I M) (hq : RiemannianMetricComplete q) (o : M)
    {J : Set ℝ} (hJ : IsOpen J) (hJI : J ⊆ Ioo 0 (b - a))
    {Λ H G V W : ℝ} (hΛ : 0 < Λ) (hH : 0 ≤ H) (hG : 0 ≤ G)
    (hmetric : ∀ t ∈ J, ∀ x w, q.inner x w w ≤ Λ * (g (b - t)).inner x w w)
    (hhH : ∀ t ∈ J, ∀ x, |h t x| ≤ H)
    (hhG : ∀ t ∈ J, ∀ x,
      (g (b - t)).inner x (gradientFun (g (b - t)) (h t) x)
        (gradientFun (g (b - t)) (h t) x) ≤ G ^ 2)
    (hvi : ∀ t ∈ J, Integrable (v t) (riemannianVolumeMeasure I M (g (b - t))))
    (hvV : ∀ t ∈ J, (∫ x, |v t x| ∂riemannianVolumeMeasure I M (g (b - t))) ≤ V)
    (hgi : ∀ t ∈ J, Integrable (fun x =>
      Real.sqrt ((g (b - t)).inner x (gradientFun (g (b - t)) (v t) x)
        (gradientFun (g (b - t)) (v t) x)))
      (riemannianVolumeMeasure I M (g (b - t))))
    (hgW : ∀ t ∈ J, (∫ x,
      Real.sqrt ((g (b - t)).inner x (gradientFun (g (b - t)) (v t) x)
        (gradientFun (g (b - t)) (v t) x))
      ∂riemannianVolumeMeasure I M (g (b - t))) ≤ W)
    (hSi : ∀ t ∈ J, Integrable (fun x => S t x * h t x)
      (riemannianVolumeMeasure I M (g (b - t))))
    (htail : ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R, R₀ ≤ R → ∀ t ∈ J,
      (∫ x in (riemannianClosedBallOf q o R)ᶜ, |S t x * h t x|
        ∂riemannianVolumeMeasure I M (g (b - t))) ≤ ε)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s => ∫ x, v s x * h s x ∂riemannianVolumeMeasure I M (g (b - s)))
      (∫ x, S t x * h t x ∂riemannianVolumeMeasure I M (g (b - t))) t := by
  let μ := fun t => riemannianVolumeMeasure I M (g (b - t))
  have he (j : ℕ) := RicciFlow.Geometry.Metric.exists_complete_reference_ball_cutoff q hq o
    (by positivity : 0 < (j : ℝ) + 1)
  choose χ hχ using he
  have hχl j := (hχ j).2.2.2.2.1
  have hχc j := (hχ j).2.2.2.1
  have hχm (j : ℕ) (s : ℝ) : AEStronglyMeasurable (χ j) (μ s) :=
    (Sobolev.continuous_of_chart_locallyLipschitz (hχl j)).aestronglyMeasurable
  have hχlim (x : M) : Tendsto (fun j => χ j x) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_gt (riemannianEDistOf q o x).toReal
    filter_upwards [eventually_ge_atTop N] with j hj
    symm
    apply (hχ j).2.1
    have hNj : (N : ℝ) ≤ j := by exact_mod_cast hj
    linarith only [hN, hNj]
  let A := fun j : ℕ => Real.sqrt Λ * ((j : ℝ) + 1)⁻¹
  have hA (j : ℕ) : 0 ≤ A j := by dsimp only [A]; positivity
  have hχg (j : ℕ) (s : ℝ) (hs : s ∈ J) (x : M) :
      (g (b - s)).inner x (gradientFun (g (b - s)) (χ j) x)
        (gradientFun (g (b - s)) (χ j) x) ≤ (A j) ^ 2 := by
    dsimp only [A]
    rw [mul_pow, Real.sq_sqrt hΛ.le]
    exact (hχ j).2.2.2.2.2 _ Λ hΛ (hmetric s hs) x
  have hsrc := Integration.Integral.integral_cutoff_tendstoUniformlyOn μ hSi
    (fun j s _ => hχm j s) (fun j => (hχ j).1)
    (S := fun j => riemannianClosedBallOf q o ((j : ℝ) + 1))
    (fun j => (isClosed_riemannianClosedBallOf q o _).measurableSet)
    (fun j x hx => (hχ j).2.1 x (ENNReal.toReal_le_of_le_ofReal (by positivity) hx))
    (by
      intro ε hε
      obtain ⟨R₀, hR₀, hR⟩ := htail (ε / 2) (by positivity)
      obtain ⟨N, hN⟩ := exists_nat_gt R₀
      filter_upwards [eventually_ge_atTop N] with j hj
      intro s hs
      have hNj : (N : ℝ) ≤ j := by exact_mod_cast hj
      exact (hR ((j : ℝ) + 1) (by linarith only [hN, hNj]) s hs).trans_lt
        (by linarith only [hε]))
  let B := fun j s => ∫ x, v s x * (g (b - s)).inner x
    (gradientFun (g (b - s)) (χ j) x) (gradientFun (g (b - s)) (h s) x) ∂μ s
  let C := fun j s => ∫ x, h s x * (g (b - s)).inner x
    (gradientFun (g (b - s)) (χ j) x) (gradientFun (g (b - s)) (v s) x) ∂μ s
  have hflux (j : ℕ) (s : ℝ) (hs : s ∈ J) :
      |B j s - C j s| ≤ A j * (G * V + H * W) := by
    have hB := (Integration.ByParts.integrable_weight_flux_bound (g (b - s))
      (hA j) hG (hχg j s hs) (hhG s hs) (hvi s hs)).2
    have hhs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (h s) :=
      hh.comp_contMDiff (f := fun x : M => (s, x))
        (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨hJI hs, mem_univ x⟩)
    have hC := (Integration.ByParts.integrable_weighted_gradient_pairing_and_bound
      (g (b - s)) (hA j) hH hhs.continuous.aestronglyMeasurable (hhH s hs)
      (hχg j s hs) (hgi s hs)).2
    have hB' := hB.trans (mul_le_mul_of_nonneg_left (hvV s hs) (mul_nonneg (hA j) hG))
    have hC' := hC.trans (mul_le_mul_of_nonneg_left (hgW s hs) (mul_nonneg hH (hA j)))
    exact (abs_sub _ _).trans ((add_le_add hB' hC').trans_eq (by ring))
  have hflux0 : TendstoUniformlyOn (fun j s => B j s - C j s) (fun _ => 0) atTop J := by
    have hlim : Tendsto (fun j => A j * (G * V + H * W)) atTop (𝓝 0) := by
      simpa only [one_div, mul_zero, zero_mul, A] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.sqrt Λ)).mul_const
          (G * V + H * W)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with j hj
    intro s hs
    simpa only [Real.dist_eq, zero_sub, abs_neg] using (hflux j s hs).trans_lt hj
  have hdlim := hsrc.add hflux0
  change TendstoUniformlyOn
    (fun j s => (∫ x, χ j x * (S s x * h s x) ∂μ s) + (B j s - C j s))
    (fun s => (∫ x, S s x * h s x ∂μ s) + 0) atTop J at hdlim
  simp only [add_zero] at hdlim
  apply hasDerivAt_of_tendstoUniformlyOn hJ hdlim
    (f := fun j s => ∫ x, χ j x * (v s x * h s x) ∂μ s) ?_ ?_ ht
  · apply Eventually.of_forall
    intro j s hs
    have hd := weak_cutoff_ricci_pairing_hasDerivAt g hflow v h S hv hh hS hveq hheq
      (hχl j) (hχc j) (hJI hs)
    convert hd using 1
    dsimp only [B, C, μ]
    simp only [mul_assoc]
    ring
  · intro s hs
    have hhs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (h s) :=
      hh.comp_contMDiff (f := fun x : M => (s, x))
        (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨hJI hs, mem_univ x⟩)
    apply Integration.Integral.integral_cutoff_tendsto
      ((hvi s hs).mul_bdd hhs.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hhH s hs x))
      (fun j => hχm j s) (fun j => Eventually.of_forall (hχ j).1)
      (Eventually.of_forall hχlim)

end RicciFlow.Analysis.Entropy
