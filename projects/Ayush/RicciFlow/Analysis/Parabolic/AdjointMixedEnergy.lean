/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.AdjointVariance
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquaredTime

/-!
# Actual mixed heat energy and covariance

Polarization supplies genuine time integrability of the actual mixed gradient
pairing. The product rule and actual adjoint endpoint pairing then give its
signed integral identity. No curvature sign, initial gradients, probability
normalization, or mixed-energy integrability premise is required. Both endpoint
measures may be finite and singular. Kernel existence remains a separate task.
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

/-- Actual mixed gradient energy is integrable and equals half the endpoint product loss. -/
theorem adjoint_density_mixed_heat_energy
    {a b : ℝ} (hab : a < b)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x p.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x).baseSet))
    (k w z : ℝ → M → ℝ)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (Ioo a b ×ˢ univ))
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) (Ioo a b ×ˢ univ))
    (hz : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => z p.1 p.2) (Ioo a b ×ˢ univ))
    (hzc : ContinuousOn (Function.uncurry z) (Icc a b ×ˢ univ))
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
    (hforwardz : ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => z t y)
      (laplacian (LeviCivita (g r)) (g r) (z r) y) r) :
    IntervalIntegrable (fun r => ∫ y,
      (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (z r) y)
        ∂(ν r : Measure M)) volume a b ∧
    (∫ y, w a y * z a y ∂(ν a : Measure M)) - (∫ y, w b y * z b y ∂(μb : Measure M)) =
      2 * ∫ r in a..b, ∫ y,
        (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (z r) y)
          ∂(ν r : Measure M) := by
  let G (f : ℝ → M → ℝ) (r : ℝ) (y : M) :=
    (g r).inner y (gradientFun (g r) (f r) y) (gradientFun (g r) (f r) y)
  let C (r : ℝ) := ∫ y,
    (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (z r) y)
      ∂(ν r : Measure M)
  have hs (f : ℝ → M → ℝ)
      (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry f) (Ioo a b ×ˢ univ))
      (r : ℝ) (hr : r ∈ Ioo a b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f r) :=
    contMDiffOn_univ.mp (hf.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (s := (univ : Set M)) (fun _ _ => ⟨hr, mem_univ _⟩))
  have hplus (r : ℝ) (hr : r ∈ Ioo a b) (y : M) :
      HasDerivAt (fun t => w t y + z t y)
        (laplacian (LeviCivita (g r)) (g r) (fun y => w r y + z r y) y) r := by
    rw [laplacian_add_at (LeviCivita (g r)) (g r)
      (Eventually.of_forall ((hs w hw r hr).mdifferentiable (by simp)))
      (Eventually.of_forall ((hs z hz r hr).mdifferentiable (by simp)))
      ((gradientFun_smooth (g r) (hs w hw r hr)).mdifferentiable (by simp) y)
      ((gradientFun_smooth (g r) (hs z hz r hr)).mdifferentiable (by simp) y)]
    exact (hforward r hr y).add (hforwardz r hr y)
  have iw := (adjoint_density_heat_energy hab g hg k w hk hw hwc hk₀ hheat
    ν μb hν hleft hright hforward).1
  have iz := (adjoint_density_heat_energy hab g hg k z hk hz hzc hk₀ hheat
    ν μb hν hleft hright hforwardz).1
  have ip := (adjoint_density_heat_energy hab g hg k (fun r y => w r y + z r y)
    hk (hw.add hz) (hwc.add hzc) hk₀ hheat ν μb hν hleft hright hplus).1
  have hGi (f : ℝ → M → ℝ)
      (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry f) (Ioo a b ×ˢ univ))
      (r : ℝ) (hr : r ∈ Ioo a b) : Integrable (G f r) (ν r : Measure M) := by
    have hc : Continuous (G f r) :=
      (gradSq_joint g isOpen_Ioo hg f hf).continuousOn.comp_continuous
        (continuous_const.prodMk continuous_id) (fun y => ⟨hr, mem_univ y⟩)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpolar (r : ℝ) (hr : r ∈ Ioo a b) :
      C r = ((∫ y, G (fun t x => w t x + z t x) r y ∂(ν r : Measure M)) -
        (∫ y, G w r y ∂(ν r : Measure M)) -
        (∫ y, G z r y ∂(ν r : Measure M))) / 2 := by
    have hsub := integral_sub
      ((hGi (fun t x => w t x + z t x) (hw.add hz) r hr).sub (hGi w hw r hr))
      (hGi z hz r hr)
    dsimp only [Pi.sub_apply] at hsub
    rw [← integral_sub (hGi (fun t x => w t x + z t x) (hw.add hz) r hr) (hGi w hw r hr),
      ← hsub, ← integral_div]
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp only [G]
    rw [gradientFun_add (g r) ((hs w hw r hr).mdifferentiable (by simp) y)
      ((hs z hz r hr).mdifferentiable (by simp) y)]
    simp only [map_add, add_apply]
    rw [(g r).symm y (gradientFun (g r) (z r) y) (gradientFun (g r) (w r) y)]
    ring
  have iC : IntervalIntegrable C volume a b :=
    (((ip.sub iw).sub iz).div_const 2).congr_uIoo
      (fun r hr => (hpolar r (by simpa only [uIoo_of_le hab.le] using hr)).symm)
  let residual (r : ℝ) := ∫ y,
    deriv (fun t => w t y * z t y) r -
      laplacian (LeviCivita (g r)) (g r) (fun x => w r x * z r x) y
        ∂(ν r : Measure M)
  have hres (r : ℝ) (hr : r ∈ Ioo a b) (y : M) :
      deriv (fun t => w t y * z t y) r -
        laplacian (LeviCivita (g r)) (g r) (fun x => w r x * z r x) y =
          -2 * (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (z r) y) := by
    rw [((hforward r hr y).fun_mul (hforwardz r hr y)).deriv,
      laplacian_mul_at (LeviCivita (g r)) (g r)
        (Eventually.of_forall ((hs w hw r hr).mdifferentiable (by simp)))
        (Eventually.of_forall ((hs z hz r hr).mdifferentiable (by simp)))
        ((gradientFun_smooth (g r) (hs w hw r hr)).mdifferentiable (by simp) y)
        ((gradientFun_smooth (g r) (hs z hz r hr)).mdifferentiable (by simp) y)]
    ring
  have heq : EqOn residual (fun r => -2 * C r) (Ioo a b) := by
    intro r hr
    dsimp only [residual, C]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (hres r hr))
  have ir : IntervalIntegrable residual volume a b :=
    (iC.const_mul (-2)).congr_uIoo
      (fun r hr => (heq (by simpa only [uIoo_of_le hab.le] using hr)).symm)
  have h := adjoint_density_pairing_integral_eq hab g hg k (fun r y => w r y * z r y)
    hk (hw.mul hz) (hwc.mul hzc) hk₀ hheat ν μb hν hleft hright ir
  change (∫ r in a..b, residual r) = _ at h
  rw [intervalIntegral.integral_congr_Ioo_of_le hab.le heq,
    intervalIntegral.integral_const_mul] at h
  exact ⟨iC, by linarith⟩

/-- A genuine terminal Dirac law yields normalized mixed covariance and its actual heat energy. -/
theorem adjoint_density_heat_covariance
    {a b : ℝ} (hab : a < b) (x₀ : M)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x p.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x).baseSet))
    (k w z : ℝ → M → ℝ)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (Ioo a b ×ˢ univ))
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) (Ioo a b ×ˢ univ))
    (hz : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => z p.1 p.2) (Ioo a b ×ˢ univ))
    (hzc : ContinuousOn (Function.uncurry z) (Icc a b ×ˢ univ))
    (hwc : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ univ))
    (hk₀ : ∀ r ∈ Ioo a b, ∀ y, 0 ≤ k r y)
    (hheat : ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => k t y)
      (-laplacian (LeviCivita (g r)) (g r) (k r) y -
        (1 / 2) * traceTimeDerivMetric I g r y * k r y) r)
    (ν : ℝ → FiniteMeasure M)
    (hν : ∀ r ∈ Ioo a b, (ν r : Measure M) =
      (riemannianMeasureFamily g r).withDensity (fun y => ENNReal.ofReal (k r y)))
    (hleft : Tendsto ν (𝓝[>] a) (𝓝 (ν a)))
    (hright : Tendsto ν (𝓝[<] b) (𝓝 (diracProba x₀).toFiniteMeasure))
    (hforward : ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => w t y)
      (laplacian (LeviCivita (g r)) (g r) (w r) y) r)
    (hforwardz : ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => z t y)
      (laplacian (LeviCivita (g r)) (g r) (z r) y) r) :
    IsProbabilityMeasure (ν a : Measure M) ∧
    IntervalIntegrable (fun r => ∫ y,
      (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (z r) y)
        ∂(ν r : Measure M)) volume a b ∧
    (∫ y, w a y * z a y ∂(ν a : Measure M)) -
      (∫ y, w a y ∂(ν a : Measure M)) * (∫ y, z a y ∂(ν a : Measure M)) =
      2 * ∫ r in a..b, ∫ y,
        (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (z r) y)
          ∂(ν r : Measure M) := by
  have h := adjoint_density_mixed_heat_energy hab g hg k w z hk hw hz hzc hwc hk₀ hheat
    ν (diracProba x₀).toFiniteMeasure hν hleft hright hforward hforwardz
  have hwb : Continuous (w b) := hwc.comp_continuous
    (continuous_const.prodMk continuous_id) (fun y => ⟨⟨hab.le, le_rfl⟩, mem_univ y⟩)
  have hzb : Continuous (z b) := hzc.comp_continuous
    (continuous_const.prodMk continuous_id) (fun y => ⟨⟨hab.le, le_rfl⟩, mem_univ y⟩)
  have hwval := adjoint_density_heat_value hab x₀ g hg k w hk hw hwc hk₀ hheat
    ν hν hleft hright hforward
  have hzval := adjoint_density_heat_value hab x₀ g hg k z hk hz hzc hk₀ hheat
    ν hν hleft hright hforwardz
  have hdir : ((diracProba x₀).toFiniteMeasure : Measure M) = Measure.dirac x₀ := rfl
  rw [hdir, integral_dirac' (fun y => w b y * z b y) x₀ (hwb.mul hzb).stronglyMeasurable,
    ← hwval, ← hzval] at h
  exact ⟨adjoint_density_probability hab x₀ g hg k hk hk₀ hheat ν hν hleft hright, h⟩

end DifferentialGeometry.Analysis.Parabolic
