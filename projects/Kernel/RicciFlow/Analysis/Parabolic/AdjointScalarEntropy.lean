/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.AdjointVariance
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquaredTime
import RicciFlow.Analysis.Calculus.C2PolynomialApproximation
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
/-!
# C2 scalar entropy for actual forward and adjoint heat equations

Only the scalar function's actual C2 regularity on an open neighborhood of the
closed heat range is required. Anchored polynomial approximation, the actual
heat-energy integrability theorem, and dominated convergence give the signed
entropy identity and time integrability at two genuine finite weak endpoints.
Polynomial expectation derivatives supply time measurability before applying
integrated pairing. No third scalar derivative, convexity, curvature sign,
probability normalization or initial gradient bound is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem heat_polynomial_residual
    (g : SmoothRiemannianMetric I M) (w : ℝ → M → ℝ) {r : ℝ}
    (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w r)) (y : M) (p : Polynomial ℝ)
    (hforward : HasDerivAt (fun t => w t y) (laplacian (LeviCivita g) g (w r) y) r) :
    deriv (fun t => p.eval (w t y)) r -
      laplacian (LeviCivita g) g (fun z => p.eval (w r z)) y =
        -(p.derivative.derivative.eval (w r y) *
          g.inner y (gradientFun g (w r) y) (gradientFun g (w r) y)) := by
  have hd (q : Polynomial ℝ) : deriv (fun z : ℝ => q.eval z) =
      fun z => q.derivative.eval z := funext fun z => (q.hasDerivAt z).deriv
  have hp : Differentiable ℝ (fun z : ℝ => p.eval z) := fun z =>
    (p.hasDerivAt z).differentiableAt
  have hpp : DifferentiableAt ℝ (deriv (fun z : ℝ => p.eval z)) (w r y) := by
    simpa only [hd] using (p.derivative.hasDerivAt (w r y)).differentiableAt
  have hlap := laplacian_comp (LeviCivita g) g hp hpp
    (hw.mdifferentiable (by simp)) ((gradientFun_smooth g hw).mdifferentiable (by simp) y)
  have ht := (p.hasDerivAt (w r y)).comp r hforward
  simp only [Function.comp_def] at ht
  rw [ht.deriv, hlap]
  simp only [hd]
  ring

private theorem polynomial_entropy
    {a b : ℝ} (hab : a < b)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x p.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x).baseSet))
    (k w : ℝ → M → ℝ)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (Ioo a b ×ˢ univ))
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) (Ioo a b ×ˢ univ))
    (hwc : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ univ))
    (hk₀ : ∀ r ∈ Ioo a b, ∀ y, 0 ≤ k r y)
    (hheat : ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => k t y)
      (-laplacian (LeviCivita (g r)) (g r) (k r) y -
        (1 / 2) * traceTimeDerivMetric I g r y * k r y) r)
    (ν : ℝ → FiniteMeasure M) (μb : FiniteMeasure M)
    (hν : ∀ r ∈ Ioo a b, (ν r : Measure M) =
      (riemannianMeasureFamily g r).withDensity (fun y => ENNReal.ofReal (k r y)))
    (hleft : Tendsto ν (𝓝[>] a) (𝓝 (ν a)))
    (hright : Tendsto ν (𝓝[<] b) (𝓝 μb))
    (hforward : ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => w t y)
      (laplacian (LeviCivita (g r)) (g r) (w r) y) r)
    (p : Polynomial ℝ) (C : ℝ)
    (hbound : ∀ r ∈ Ioo a b, ∀ y, |p.derivative.derivative.eval (w r y)| ≤ C) :
    IntervalIntegrable (fun r => ∫ y, p.derivative.derivative.eval (w r y) *
      (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)
        ∂(ν r : Measure M)) volume a b ∧
    (∫ y, p.eval (w a y) ∂(ν a : Measure M)) - (∫ y, p.eval (w b y) ∂(μb : Measure M)) =
      ∫ r in a..b, ∫ y, p.derivative.derivative.eval (w r y) *
        (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)
          ∂(ν r : Measure M) := by
  let G : ℝ → M → ℝ := fun r y =>
    (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)
  let A : ℝ → ℝ := fun r => ∫ y, G r y ∂(ν r : Measure M)
  let B : ℝ → ℝ := fun r => ∫ y, p.derivative.derivative.eval (w r y) * G r y
    ∂(ν r : Measure M)
  have hA : IntervalIntegrable A volume a b :=
    (adjoint_density_heat_energy hab g hg k w hk hw hwc hk₀ hheat ν μb hν
      hleft hright hforward).1
  have hGc (r : ℝ) (hr : r ∈ Ioo a b) : Continuous (G r) :=
    (gradSq_joint g isOpen_Ioo hg w hw).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => ⟨hr, mem_univ y⟩)
  have hGi (r : ℝ) (hr : r ∈ Ioo a b) : Integrable (G r) (ν r : Measure M) :=
    (hGc r hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG0 (r : ℝ) (y : M) : 0 ≤ G r y := metric_inner_self_nonneg (g r) y _
  have hBbound (r : ℝ) (hr : r ∈ Ioo a b) : |B r| ≤ C * A r := by
    have h := norm_integral_le_of_norm_le ((hGi r hr).const_mul C)
      (Eventually.of_forall (fun y => show ‖p.derivative.derivative.eval (w r y) * G r y‖ ≤
        C * G r y from by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG0 r y)]
          exact mul_le_mul_of_nonneg_right (hbound r hr y) (hG0 r y)))
    simpa only [Real.norm_eq_abs, integral_const_mul] using h
  have hp : ContDiff ℝ ∞ (fun z : ℝ => p.eval z) := by
    simpa using p.contDiff_aeval (𝕜 := ℝ) ∞
  have hW := hp.contMDiff.comp_contMDiffOn hw
  have hWc := hp.continuous.comp_continuousOn hwc
  have hslice (r : ℝ) (hr : r ∈ Ioo a b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w r) :=
    contMDiffOn_univ.mp (hw.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (s := (univ : Set M)) (fun _ _ => ⟨hr, mem_univ _⟩))
  have hres (r : ℝ) (hr : r ∈ Ioo a b) (y : M) :=
    heat_polynomial_residual (g r) w (hslice r hr) y p (hforward r hr y)
  have hconvert (r : ℝ) (hr : r ∈ Ioo a b) (f : M → ℝ) :
      (∫ y, f y ∂(ν r : Measure M)) =
        ∫ y, f y * k r y ∂riemannianMeasureFamily g r := by
    have hc : Continuous (k r) := hk.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => ⟨hr, mem_univ y⟩)
    rw [hν r hr, integral_withDensity_eq_integral_toReal_smul
      hc.measurable.ennreal_ofReal (by simp)]
    congr 1
    funext y
    simp only [ENNReal.toReal_ofReal (hk₀ r hr y), smul_eq_mul, mul_comm]
  let F : ℝ → ℝ := fun r => ∫ y, p.eval (w r y) * k r y ∂riemannianMeasureFamily g r
  have heq (r : ℝ) (hr : r ∈ Ioo a b) :
      (∫ y, deriv (fun t => p.eval (w t y)) r -
        laplacian (LeviCivita (g r)) (g r) (fun z => p.eval (w r z)) y
          ∂(ν r : Measure M)) = -B r := by
    simp_rw [hres r hr, integral_neg]
    rfl
  have hderiv (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt F (-B r) r := by
    rw [← heq r hr, hconvert r hr]
    exact integral_mul_hasDerivAt_of_adjoint_heat isOpen_Ioo hr g hg hW hk (hheat r hr)
  have hBmeas : AEStronglyMeasurable B (volume.restrict (Ioo a b)) := by
    apply (aestronglyMeasurable_deriv F (volume.restrict (Ioo a b))).neg.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simp only [Pi.neg_apply, (hderiv r hr).deriv, neg_neg]
  have hBi : IntervalIntegrable B volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
    apply (((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1 hA).const_mul C).mono'
      hBmeas
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simpa only [Real.norm_eq_abs] using hBbound r hr
  have hi := (intervalIntegrable_congr_uIoo (uIoo_of_le hab.le ▸ heq)).mpr hBi.neg
  have h := adjoint_density_pairing_integral_eq hab g hg k (fun r y => p.eval (w r y))
    hk hW hWc hk₀ hheat ν μb hν hleft hright hi
  rw [intervalIntegral.integral_congr_Ioo_of_le hab.le heq, intervalIntegral.integral_neg] at h
  exact ⟨hBi, by linarith⟩

/-- Signed scalar entropy dissipation for a C2 function on a neighborhood of
the full closed heat range. Its actual energy-weighted second derivative is
time integrable, without an initial gradient or a third scalar derivative. -/
theorem adjoint_density_c2_entropy
    {a b : ℝ} (hab : a < b)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x p.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x).baseSet))
    (k w : ℝ → M → ℝ)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (Ioo a b ×ˢ univ))
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) (Ioo a b ×ˢ univ))
    (hwc : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ univ))
    (hk₀ : ∀ r ∈ Ioo a b, ∀ y, 0 ≤ k r y)
    (hheat : ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => k t y)
      (-laplacian (LeviCivita (g r)) (g r) (k r) y -
        (1 / 2) * traceTimeDerivMetric I g r y * k r y) r)
    (ν : ℝ → FiniteMeasure M) (μb : FiniteMeasure M)
    (hν : ∀ r ∈ Ioo a b, (ν r : Measure M) =
      (riemannianMeasureFamily g r).withDensity (fun y => ENNReal.ofReal (k r y)))
    (hleft : Tendsto ν (𝓝[>] a) (𝓝 (ν a)))
    (hright : Tendsto ν (𝓝[<] b) (𝓝 μb))
    (hforward : ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => w t y)
      (laplacian (LeviCivita (g r)) (g r) (w r) y) r)
    {c d : ℝ} (hrange : ∀ r ∈ Icc a b, ∀ y, w r y ∈ Icc c d)
    (Ψ : ℝ → ℝ) {U : Set ℝ} (hU : IsOpen U) (hcd : Icc c d ⊆ U)
    (hΨ : ContDiffOn ℝ 2 Ψ U) :
    IntervalIntegrable (fun r => ∫ y, deriv (deriv Ψ) (w r y) *
      (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)
        ∂(ν r : Measure M)) volume a b ∧
    (∫ y, Ψ (w a y) ∂(ν a : Measure M)) - (∫ y, Ψ (w b y) ∂(μb : Measure M)) =
      ∫ r in a..b, ∫ y, deriv (deriv Ψ) (w r y) *
        (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)
          ∂(ν r : Measure M) := by
  classical
  have hΨat (z : ℝ) (hz : z ∈ Icc c d) : ContDiffAt ℝ 2 Ψ z :=
    hΨ.contDiffAt (hU.mem_nhds (hcd hz))
  have hΨ₁ (z : ℝ) (hz : z ∈ Icc c d) : HasDerivAt Ψ (deriv Ψ z) z :=
    ((hΨat z hz).differentiableAt (by norm_num)).hasDerivAt
  have hΨ₂ (z : ℝ) (hz : z ∈ Icc c d) :
      HasDerivAt (deriv Ψ) (deriv (deriv Ψ) z) z :=
    (((hΨat z hz).derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt
  have hΨ₂c : ContinuousOn (deriv (deriv Ψ)) (Icc c d) := by
    intro z hz
    exact (((hΨat z hz).derivWithin (m := 1) (by norm_num)).derivWithin
      (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hεpos (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hεle (j : ℕ) : ε j ≤ 1 := by
    dsimp [ε]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hεlim : Tendsto ε atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p hp₀ hp₁ hp using fun j => Polynomial.exists_c2_approximation_on_Icc
    (hεpos j) Ψ (deriv Ψ) (deriv (deriv Ψ)) hΨ₁ hΨ₂ hΨ₂c
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hΨ₂c
  let C := max C₀ 0
  have hC (z : ℝ) (hz : z ∈ Icc c d) : |deriv (deriv Ψ) z| ≤ C :=
    by simpa only [Real.norm_eq_abs] using (hC₀ z hz).trans (le_max_left C₀ 0)
  have hpbound (j : ℕ) (z : ℝ) (hz : z ∈ Icc c d) :
      |(p j).derivative.derivative.eval z| ≤ C + 1 := by
    calc
      _ ≤ |(p j).derivative.derivative.eval z - deriv (deriv Ψ) z| +
          |deriv (deriv Ψ) z| := by simpa only [sub_zero] using abs_sub_le _ _ (0 : ℝ)
      _ ≤ ε j + C := add_le_add (hp j z hz).1.le (hC z hz)
      _ ≤ C + 1 := by linarith [hεle j]
  have hp2lim (z : ℝ) (hz : z ∈ Icc c d) :
      Tendsto (fun j => (p j).derivative.derivative.eval z) atTop
        (𝓝 (deriv (deriv Ψ) z)) := by
    apply tendsto_iff_dist_tendsto_zero.2
    simp only [Real.dist_eq]
    exact squeeze_zero (fun j => abs_nonneg _) (fun j => (hp j z hz).1.le) hεlim
  have hperror (j : ℕ) (z : ℝ) (hz : z ∈ Icc c d) :
      |(p j).eval z - Ψ z| ≤ ε j * (d-c)^2 := by
    calc
      _ ≤ ε j * (d-c) * (z-c) := (hp j z hz).2.2
      _ ≤ ε j * (d-c) * (d-c) := mul_le_mul_of_nonneg_left
        (sub_le_sub_right hz.2 c) (mul_nonneg (hεpos j).le (sub_nonneg.mpr (hz.1.trans hz.2)))
      _ = _ := by ring
  have hplim (z : ℝ) (hz : z ∈ Icc c d) :
      Tendsto (fun j => (p j).eval z) atTop (𝓝 (Ψ z)) := by
    apply tendsto_iff_dist_tendsto_zero.2
    simp only [Real.dist_eq]
    apply squeeze_zero (fun j => abs_nonneg _) (fun j => hperror j z hz)
    simpa using hεlim.mul_const ((d-c)^2)
  let G : ℝ → M → ℝ := fun r y =>
    (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)
  let A : ℝ → ℝ := fun r => ∫ y, G r y ∂(ν r : Measure M)
  let B : ℕ → ℝ → ℝ := fun j r => ∫ y, (p j).derivative.derivative.eval (w r y) * G r y
    ∂(ν r : Measure M)
  let L : ℝ → ℝ := fun r => ∫ y, deriv (deriv Ψ) (w r y) * G r y ∂(ν r : Measure M)
  have hG0 (r : ℝ) (y : M) : 0 ≤ G r y := metric_inner_self_nonneg (g r) y _
  have hGc (r : ℝ) (hr : r ∈ Ioo a b) : Continuous (G r) :=
    (gradSq_joint g isOpen_Ioo hg w hw).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => ⟨hr, mem_univ y⟩)
  have hGi (r : ℝ) (hr : r ∈ Ioo a b) : Integrable (G r) (ν r : Measure M) :=
    (hGc r hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hwcont (r : ℝ) (hr : r ∈ Icc a b) : Continuous (w r) :=
    hwc.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨hr, mem_univ y⟩)
  have hspatial (j : ℕ) (r : ℝ) (hr : r ∈ Ioo a b) :
      Continuous (fun y => (p j).derivative.derivative.eval (w r y) * G r y) :=
    (((p j).derivative.derivative.continuous).comp (hwcont r ⟨hr.1.le, hr.2.le⟩)).mul (hGc r hr)
  have hspbound (j : ℕ) (r : ℝ) (hr : r ∈ Ioo a b) (y : M) :
      ‖(p j).derivative.derivative.eval (w r y) * G r y‖ ≤ (C+1) * G r y := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG0 r y)]
    exact mul_le_mul_of_nonneg_right (hpbound j _ (hrange r ⟨hr.1.le,hr.2.le⟩ y)) (hG0 r y)
  have hBbound (j : ℕ) (r : ℝ) (hr : r ∈ Ioo a b) : ‖B j r‖ ≤ (C+1) * A r := by
    simpa only [integral_const_mul] using norm_integral_le_of_norm_le
      ((hGi r hr).const_mul (C+1)) (Eventually.of_forall (hspbound j r hr))
  have hBlim (r : ℝ) (hr : r ∈ Ioo a b) :
      Tendsto (fun j => B j r) atTop (𝓝 (L r)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => (C+1) * G r y)
      (fun j => (hspatial j r hr).aestronglyMeasurable) ((hGi r hr).const_mul (C+1))
    · exact fun j => Eventually.of_forall (hspbound j r hr)
    · exact Eventually.of_forall (fun y =>
        (hp2lim _ (hrange r ⟨hr.1.le,hr.2.le⟩ y)).mul_const (G r y))
  have hpoly (j : ℕ) := polynomial_entropy hab g hg k w hk hw hwc hk₀ hheat
    ν μb hν hleft hright hforward (p j) (C+1)
    (fun r hr y => hpbound j _ (hrange r ⟨hr.1.le,hr.2.le⟩ y))
  have hA : IntegrableOn A (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1
      (adjoint_density_heat_energy hab g hg k w hk hw hwc hk₀ hheat ν μb hν
        hleft hright hforward).1
  have hBm (j : ℕ) : AEStronglyMeasurable (B j) (volume.restrict (Ioo a b)) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1 (hpoly j).1).aestronglyMeasurable
  have hLm : AEStronglyMeasurable L (volume.restrict (Ioo a b)) := by
    apply aestronglyMeasurable_of_tendsto_ae atTop hBm
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact hBlim r hr
  have hLbound : ∀ᵐ r ∂volume.restrict (Ioo a b), ‖L r‖ ≤ (C+1) * A r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact le_of_tendsto (hBlim r hr).norm (Eventually.of_forall (fun j => hBbound j r hr))
  have hLi : IntervalIntegrable L volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      ((hA.const_mul (C+1)).mono' hLm hLbound)
  have htime : Tendsto (fun j => ∫ r in a..b, B j r) atTop (𝓝 (∫ r in a..b, L r)) := by
    simp only [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    apply tendsto_integral_of_dominated_convergence (fun r => (C+1) * A r) hBm
      (hA.const_mul (C+1))
    · intro j
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hBbound j r hr
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hBlim r hr
  obtain ⟨D₀, hD₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hΨ.continuousOn.mono hcd)
  let D := max D₀ 0 + (d-c)^2
  have hpval (j : ℕ) (z : ℝ) (hz : z ∈ Icc c d) : |(p j).eval z| ≤ D := by
    have hzbound : |Ψ z| ≤ max D₀ 0 :=
      by simpa only [Real.norm_eq_abs] using (hD₀ z hz).trans (le_max_left D₀ 0)
    calc
      _ ≤ |(p j).eval z - Ψ z| + |Ψ z| := by simpa only [sub_zero] using abs_sub_le _ _ (0 : ℝ)
      _ ≤ ε j * (d-c)^2 + max D₀ 0 := add_le_add (hperror j z hz) hzbound
      _ ≤ D := by dsimp [D]; nlinarith [hεle j, sq_nonneg (d-c)]
  have hend (r : ℝ) (hr : r ∈ Icc a b) (μ : FiniteMeasure M) :
      Tendsto (fun j => ∫ y, (p j).eval (w r y) ∂(μ : Measure M)) atTop
        (𝓝 (∫ y, Ψ (w r y) ∂(μ : Measure M))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => D)
      (fun j => ((p j).continuous.comp (hwcont r hr)).aestronglyMeasurable) (integrable_const D)
    · intro j
      exact Eventually.of_forall (fun y => by
        simpa only [Real.norm_eq_abs, Function.comp_apply] using hpval j _ (hrange r hr y))
    · exact Eventually.of_forall (fun y => hplim _ (hrange r hr y))
  refine ⟨hLi, ?_⟩
  have he := (hend a ⟨le_rfl,hab.le⟩ (ν a)).sub (hend b ⟨hab.le,le_rfl⟩ μb)
  apply tendsto_nhds_unique he
  exact htime.congr (fun j => (hpoly j).2.symm)

end DifferentialGeometry.Analysis.Parabolic
