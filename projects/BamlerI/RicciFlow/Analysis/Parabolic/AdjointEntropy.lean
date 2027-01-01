/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.AdjointDissipation
import RicciFlow.Analysis.Parabolic.AdjointVariance
import DifferentialGeometry.Topology.Manifold.ContMDiffLogarithm
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Actual logarithmic entropy dissipation

An actual heat solution is smooth and positive only in the open slab, with a
continuous closed extension that may vanish initially. The actual entropy test
is smooth inside and continuous at its zeros, so canonical adjoint subsolution
dissipation proves automatic integrability of the actual information density.
The endpoint loss is the exact entropy difference for arbitrary finite weak
endpoints; a terminal Dirac law gives the usual probability entropy expression.

No initial positive minimum, initial gradient bound, Ricci sign, or canonical
kernel construction is supplied or claimed.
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
/-- The entropy density of an actual positive heat solution has its information residual. -/
private theorem heat_entropy_residual
    (g : SmoothRiemannianMetric I M) (w : ℝ → M → ℝ) {r : ℝ}
    (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w r)) (y : M) (hpos : 0 < w r y)
    (hforward : HasDerivAt (fun t => w t y) (laplacian (LeviCivita g) g (w r) y) r) :
    deriv (fun t => w t y * Real.log (w t y)) r -
      laplacian (LeviCivita g) g (fun z => w r z * Real.log (w r z)) y =
        -(g.inner y (gradientFun g (w r) y) (gradientFun g (w r) y) / w r y) := by
  have hphi : ∀ᶠ z in 𝓝 (w r y),
      DifferentiableAt ℝ (fun v => v * Real.log v) z := by
    filter_upwards [eventually_ne_nhds hpos.ne'] with z hz
    exact (Real.hasDerivAt_mul_log hz).differentiableAt
  have hdphi : HasDerivAt (deriv (fun v => v * Real.log v)) (1 / w r y) (w r y) := by
    simp only [one_div]
    apply ((Real.hasDerivAt_log hpos.ne').add_const 1).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hpos.ne'] with z hz
    exact Real.deriv_mul_log hz
  have hlap := laplacian_comp_of_eventually_differentiable
    (LeviCivita g) g hphi hdphi.differentiableAt
    (Eventually.of_forall (hw.mdifferentiable (by simp)))
    ((gradientFun_smooth g hw).mdifferentiable (by simp) y)
  have ht := (Real.hasDerivAt_mul_log hpos.ne').comp r hforward
  simp only [Function.comp_def] at ht
  rw [ht.deriv, hlap,
    Real.deriv_mul_log hpos.ne', hdphi.deriv]
  ring

/-- The actual entropy dissipation is time integrable even without a positive
initial minimum or an initial gradient bound. Both endpoints may be finite measures. -/
theorem adjoint_density_heat_entropy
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
    (hpos : ∀ r ∈ Ioo a b, ∀ y : M, 0 < w r y) :
    IntervalIntegrable (fun r => ∫ y,
      (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y) / w r y
        ∂(ν r : Measure M)) volume a b ∧
    (∫ y, w a y * Real.log (w a y) ∂(ν a : Measure M)) -
      (∫ y, w b y * Real.log (w b y) ∂(μb : Measure M)) =
        ∫ r in a..b, ∫ y,
          (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y) / w r y
            ∂(ν r : Measure M) := by
  have hslice (r : ℝ) (hr : r ∈ Ioo a b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w r) := by
    rw [← contMDiffOn_univ]
    exact hw.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (s := (univ : Set M)) (fun _ _ => ⟨hr, mem_univ _⟩)
  have hW : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2 * Real.log (w p.1 p.2)) (Ioo a b ×ˢ univ) :=
    hw.mul (hw.log (fun p hp => (hpos p.1 hp.1 p.2).ne'))
  have hWc : ContinuousOn
      (fun p : ℝ × M => w p.1 p.2 * Real.log (w p.1 p.2)) (Icc a b ×ˢ univ) :=
    Real.continuous_mul_log.comp_continuousOn hwc
  have hres (r : ℝ) (hr : r ∈ Ioo a b) (y : M) :=
    heat_entropy_residual (g r) w (hslice r hr) y (hpos r hr y) (hforward r hr y)
  have hsub (r : ℝ) (hr : r ∈ Ioo a b) (y : M) :
      deriv (fun t => w t y * Real.log (w t y)) r -
        laplacian (LeviCivita (g r)) (g r) (fun z => w r z * Real.log (w r z)) y ≤ 0 := by
    rw [hres r hr y]
    exact neg_nonpos.mpr (div_nonneg (metric_inner_self_nonneg (g r) y _) (hpos r hr y).le)
  have h := adjoint_density_subsolution_dissipation hab g hg k
    (fun r y => w r y * Real.log (w r y)) hk hW hWc hk₀ hheat ν μb hν hleft hright hsub
  have heq : EqOn (fun r => ∫ y,
      laplacian (LeviCivita (g r)) (g r) (fun z => w r z * Real.log (w r z)) y -
        deriv (fun t => w t y * Real.log (w t y)) r ∂(ν r : Measure M))
      (fun r => ∫ y,
        (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y) / w r y
          ∂(ν r : Measure M)) (Ioo a b) := by
    intro r hr
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by linarith [hres r hr y]
  have he := h.2
  rw [intervalIntegral.integral_congr_Ioo_of_le hab.le heq] at he
  exact ⟨(intervalIntegrable_congr_uIoo (uIoo_of_le hab.le ▸ heq)).mp h.1, he.symm⟩

/-- At a true terminal Dirac law the actual entropy loss is the entropy of the initial data. -/
theorem adjoint_density_terminal_heat_entropy
    {a b : ℝ} (hab : a < b) (x₀ : M)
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
    (ν : ℝ → FiniteMeasure M)
    (hν : ∀ r ∈ Ioo a b, (ν r : Measure M) =
      (riemannianMeasureFamily g r).withDensity (fun y => ENNReal.ofReal (k r y)))
    (hleft : Tendsto ν (𝓝[>] a) (𝓝 (ν a)))
    (hright : Tendsto ν (𝓝[<] b) (𝓝 (diracProba x₀).toFiniteMeasure))
    (hforward : ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => w t y)
      (laplacian (LeviCivita (g r)) (g r) (w r) y) r)
    (hpos : ∀ r ∈ Ioo a b, ∀ y : M, 0 < w r y) :
    (∫ y, w a y * Real.log (w a y) ∂(ν a : Measure M)) -
      (∫ y, w a y ∂(ν a : Measure M)) * Real.log (∫ y, w a y ∂(ν a : Measure M)) =
        ∫ r in a..b, ∫ y,
          (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y) / w r y
            ∂(ν r : Measure M) := by
  have h := (adjoint_density_heat_entropy hab g hg k w hk hw hwc hk₀ hheat
    ν (diracProba x₀).toFiniteMeasure hν hleft hright hforward hpos).2
  have hwb : Continuous (w b) := hwc.comp_continuous
    (continuous_const.prodMk continuous_id) (fun y => ⟨⟨hab.le, le_rfl⟩, mem_univ y⟩)
  have hdir : ((diracProba x₀).toFiniteMeasure : Measure M) = Measure.dirac x₀ := rfl
  have hWb : Continuous (fun y => w b y * Real.log (w b y)) :=
    Real.continuous_mul_log.comp hwb
  rw [hdir, integral_dirac' _ _ hWb.stronglyMeasurable] at h
  rw [adjoint_density_heat_value hab x₀ g hg k w hk hw hwc hk₀ hheat ν hν hleft hright hforward]
  exact h

end DifferentialGeometry.Analysis.Parabolic
