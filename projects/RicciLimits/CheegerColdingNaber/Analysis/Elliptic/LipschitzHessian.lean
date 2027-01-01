/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Integration.LipschitzGreen
import CheegerColdingNaber.Analysis.Elliptic.BochnerEnergy
import CheegerColdingNaber.Geometry.Metric.GradientGramDerivative

/-! Hessian energy from compact intrinsic Lipschitz cutoffs. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem lipschitz_square (g : SmoothRiemannianMetric I M) {φ : M → ℝ}
    {L : ℝ≥0} (hφ : ∀ x y, edist (φ x) (φ y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hφ01 : ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
    ∀ x y, edist (φ x ^ 2) (φ y ^ 2) ≤ ((2 * L : ℝ≥0) : ℝ≥0∞) *
      riemannianEDistOf g x y := by
  intro x y
  have hb : |φ x ^ 2 - φ y ^ 2| ≤ 2 * |φ x - φ y| := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (hφ01 x).1 (hφ01 y).1)]
    nlinarith [abs_nonneg (φ x - φ y), (hφ01 x).2, (hφ01 y).2]
  calc
    _ = ENNReal.ofReal |φ x ^ 2 - φ y ^ 2| := by rw [edist_dist, Real.dist_eq]
    _ ≤ ENNReal.ofReal (2 * |φ x - φ y|) := ENNReal.ofReal_le_ofReal hb
    _ = 2 * edist (φ x) (φ y) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), edist_dist, Real.dist_eq]
      norm_num
    _ ≤ 2 * ((L : ℝ≥0∞) * riemannianEDistOf g x y) := mul_le_mul_right (hφ x y) _
    _ = _ := by simp only [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc]

omit [SigmaCompactSpace M] in
private theorem hessian_energy_norm (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    normSq0S g x 2 (hessTensorAt g u x) = chartHessFrobeniusSq g u x := by
  have hh : hessTensorAt g u x = hessianSec (leviCivitaConnectionOfMetric g)
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g) u hu x := by
    ext v
    have hv : v = vec2 (I := I) (v 0) (v 1) := by
      ext a
      fin_cases a <;> rfl
    rw [hv, hessTensorAt_apply, hessSec_inner_cov _ _ g
      (leviCivitaConnectionOfMetric_isLeviCivita g).1, hessFun_eq_cov_grad g hu]
    rfl
  rw [hh]
  exact hessSec_normSq g hu x

/-- A Lipschitz cutoff controls actual Hessian energy using only its first
 derivative. No smooth cutoff or Laplacian bound is required. -/
theorem integral_lipschitz_cutoff_hessian_energy_le_of_harmonic
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {u φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {L : ℝ≥0}
    (hφ : ∀ x y, edist (φ x) (φ y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hφ01 : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hφc : HasCompactSupport φ)
    {U : Set M} (hU : IsOpen U) (hφU : tsupport φ ⊆ U)
    (hharm : ∀ x ∈ U, ΔG g ⟨u, hu⟩ x = 0) {κ : ℝ}
    (hRic : ricciBoundedBelowOn g (tsupport φ) (-κ)) :
    (∫ x, φ x ^ 2 * normSq0S g x 2 (hessTensorAt g u x) ∂riemannianVolumeMeasure I M g) ≤
      4 * (L : ℝ) ^ 2 * (∫ x in tsupport φ, normGradSqFun g u x
        ∂riemannianVolumeMeasure I M g) +
      2 * κ * (∫ x, φ x ^ 2 * normGradSqFun g u x ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let e := normGradSqFun g u
  let H := fun x => normSq0S g x 2 (hessTensorAt g u x)
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e := normGradSqFun_contMDiff g hu
  have hH : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro x
    exact continuousAt_normSq_hessTensorAt_of_contMDiffOn g isOpen_univ hu.contMDiffOn (mem_univ x)
  have hφcont : Continuous φ := Analysis.Sobolev.IntrinsicLp.intrinsic_lip_cont g hφ
  have hφsqc : HasCompactSupport (fun x => φ x ^ 2) := by
    have hc : HasCompactSupport (φ * φ) := hφc.mul_right
    convert hc using 1
    ext x
    simp only [pow_two, Pi.mul_apply]
  have hHφ : Integrable (fun x => φ x ^ 2 * H x) μ :=
    ((hφcont.pow 2).mul hH).integrable_of_hasCompactSupport hφsqc.mul_right
  have hEφ : Integrable (fun x => φ x ^ 2 * e x) μ :=
    ((hφcont.pow 2).mul he.continuous).integrable_of_hasCompactSupport hφsqc.mul_right
  have hΔφ : Integrable (fun x => φ x ^ 2 * ΔG g ⟨e, he⟩ x) μ :=
    ((hφcont.pow 2).mul (Δ_g_contMDiff g ⟨e, he⟩).continuous).integrable_of_hasCompactSupport
      hφsqc.mul_right
  have hE : Integrable ((tsupport φ).indicator e) μ :=
    (he.continuous.continuousOn.integrableOn_compact hφc).integrable_indicator
      (isClosed_tsupport φ).measurableSet
  have hibp := integral_inner_gradFun_eq_neg_integral_lipschitz_test_laplacian g he
    (lipschitz_square g hφ hφ01) hφsqc
  let a := fun x => g.inner x (gradFun g (fun y => φ y ^ 2) x) (gradFun g e x)
  have ha : Integrable a μ := hibp.1
  have hpoint (x : M) : φ x ^ 2 * H x ≤
      (1 / 2 : ℝ) * (φ x ^ 2 * ΔG g ⟨e, he⟩ x) + κ * (φ x ^ 2 * e x) := by
    by_cases hx : x ∈ tsupport φ
    · have hgrad : gradFun g (ΔG g ⟨u, hu⟩) x = 0 :=
        gradFun_eq_zero_of_eventuallyEq_zero g (by
          filter_upwards [hU.mem_nhds (hφU hx)] with y hy
          exact hharm y hy)
      have hb := bochner_pointwise_concrete_metric g hu x
      rw [hgrad, map_zero, mul_zero, add_zero, ← hessian_energy_norm g hu x] at hb
      have hr := hRic x hx (gradFun g u x)
      change -κ * e x ≤ _ at hr
      have hi : H x ≤ (1 / 2 : ℝ) * ΔG g ⟨e, he⟩ x + κ * e x := by
        change ΔG g ⟨e, he⟩ x = _ at hb
        dsimp only [H]
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg (φ x))]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0),
        zero_mul, mul_zero, add_zero, le_refl]
  have hbochner : (∫ x, φ x ^ 2 * H x ∂μ) ≤
      -(1 / 2 : ℝ) * (∫ x, a x ∂μ) + κ * (∫ x, φ x ^ 2 * e x ∂μ) := by
    have hb := integral_mono hHφ ((hΔφ.const_mul _).add (hEφ.const_mul _)) hpoint
    simp only [Pi.add_apply] at hb
    rw [integral_add (hΔφ.const_mul _) (hEφ.const_mul _), integral_const_mul,
      integral_const_mul] at hb
    have hid : (∫ x, a x ∂μ) = -∫ x, φ x ^ 2 * ΔG g ⟨e, he⟩ x ∂μ := hibp.2
    linarith
  have hcross : ∀ᵐ x ∂μ, -(1 / 2 : ℝ) * a x ≤
      (1 / 2 : ℝ) * (φ x ^ 2 * H x) + 2 * (L : ℝ) ^ 2 * (tsupport φ).indicator e x := by
    filter_upwards [Analysis.Sobolev.Chart.ae_mdiff_of_lip g hφ] with x hxφ
    by_cases hx : x ∈ tsupport φ
    · rw [indicator_of_mem hx]
      have hgradφ := grad_norm_le_lip_all g (x := x) hφ
      have hgrade := sqrt_inner_gradFun_pairing_le_of_contMDiffOn g isOpen_univ (mem_univ x)
        hu.contMDiffOn hu.contMDiffOn
      change Real.sqrt (g.inner x (gradFun g e x) (gradFun g e x)) ≤
        Real.sqrt (H x) * Real.sqrt (e x) + Real.sqrt (H x) * Real.sqrt (e x) at hgrade
      have hc := abs_inner_le_sqrt_mul_sqrt g x (gradFun g φ x) (gradFun g e x)
      have hcb : |g.inner x (gradFun g φ x) (gradFun g e x)| ≤
          2 * L * Real.sqrt (H x) * Real.sqrt (e x) := by
        exact hc.trans ((mul_le_mul hgradφ hgrade (Real.sqrt_nonneg _) L.coe_nonneg).trans_eq
          (by ring))
      have haeq : a x = 2 * φ x * g.inner x (gradFun g φ x) (gradFun g e x) := by
        dsimp only [a]
        simp only [pow_two]
        rw [← gradient_eq_gradFun, gradientFun_mul_self g hxφ, gradient_eq_gradFun,
          map_smul, smul_apply, smul_eq_mul]
      have hH0 := normSq0S_nonneg g x 2 (hessTensorAt g u x)
      have he0 := normGradSqFun_nonneg g u x
      have hyoung := sq_nonneg (φ x * Real.sqrt (H x) - 2 * (L : ℝ) * Real.sqrt (e x))
      have hHs : Real.sqrt (H x) ^ 2 = H x := Real.sq_sqrt hH0
      have hes : Real.sqrt (e x) ^ 2 = e x := Real.sq_sqrt he0
      have hm := mul_le_mul_of_nonneg_left hcb (hφ01 x).1
      have hn := neg_abs_le (g.inner x (gradFun g φ x) (gradFun g e x))
      have hn' := mul_le_mul_of_nonneg_left hn (hφ01 x).1
      simp only [sub_sq, mul_pow, hHs, hes] at hyoung
      rw [haeq]
      nlinarith
    · have hzero : gradFun g (fun y => φ y ^ 2) x = 0 :=
        gradFun_eq_zero_of_eventuallyEq_zero g (by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
          simp only [hy, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0)])
      simp only [a, hzero, map_zero, zero_apply, image_eq_zero_of_notMem_tsupport hx,
        zero_pow (by decide : 2 ≠ 0), zero_mul, indicator_of_notMem hx, mul_zero,
        add_zero, le_refl]
  have hb := integral_mono_ae (ha.const_mul _) ((hHφ.const_mul _).add
    (hE.const_mul _)) hcross
  simp only [Pi.add_apply] at hb
  rw [integral_add (hHφ.const_mul _) (hE.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_indicator (isClosed_tsupport φ).measurableSet]
    at hb
  change _ ≤ 4 * (L : ℝ) ^ 2 * (∫ x in tsupport φ, e x ∂μ) +
    2 * κ * (∫ x, φ x ^ 2 * e x ∂μ)
  linarith

end DifferentialGeometry
