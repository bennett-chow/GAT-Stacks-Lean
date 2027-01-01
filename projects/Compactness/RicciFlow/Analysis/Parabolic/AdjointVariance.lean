/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.AdjointDissipation

/-!
# Mean and variance from actual forward and adjoint heat equations

An actual adjoint density tied to canonical slice volume has weak finite-measure
endpoints. Pairing it with an actual forward heat solution yields conservation
and integrated gradient energy. A terminal Dirac law yields normalization and
the exact variance identity. Kernel construction is
separate. Integrability of the actual energy follows from its nonnegativity
and the true finite one-sided endpoint limits; it is not assumed.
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

/-- The actual forward-heat/adjoint-density pairing is conserved between weak endpoints. -/
theorem adjoint_density_heat_integral_eq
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
      (laplacian (LeviCivita (g r)) (g r) (w r) y) r) :
    (∫ y, w a y ∂(ν a : Measure M)) = ∫ y, w b y ∂(μb : Measure M) := by
  let residual : ℝ → ℝ := fun r => ∫ y,
    deriv (fun t => w t y) r - laplacian (LeviCivita (g r)) (g r) (w r) y
      ∂(ν r : Measure M)
  have hzero : EqOn residual (fun _ => 0) (Ioo a b) := by
    intro r hr
    dsimp only [residual]
    simp only [(hforward r hr _).deriv, sub_self, integral_zero]
  have hi : IntervalIntegrable residual volume a b := by
    apply (intervalIntegrable_congr_uIoo (uIoo_of_le hab.le ▸ hzero)).mpr
    exact intervalIntegrable_const
  have he := adjoint_density_pairing_integral_eq hab g hg k w hk hw hwc hk₀
    hheat ν μb hν hleft hright hi
  have hz : (∫ r in a..b, residual r) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hab.le hzero]
    simp
  change (∫ r in a..b, residual r) = _ at he
  rw [hz] at he
  exact (sub_eq_zero.mp he.symm).symm

/-- The earlier actual adjoint measure represents the terminal heat value. -/
theorem adjoint_density_heat_value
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
      (laplacian (LeviCivita (g r)) (g r) (w r) y) r) :
    (∫ y, w a y ∂(ν a : Measure M)) = w b x₀ := by
  have h := adjoint_density_heat_integral_eq hab g hg k w hk hw hwc hk₀ hheat
    ν (diracProba x₀).toFiniteMeasure hν hleft hright hforward
  have hwb : Continuous (w b) := hwc.comp_continuous
    (continuous_const.prodMk continuous_id) (fun y => ⟨⟨hab.le, le_rfl⟩, mem_univ y⟩)
  have hdir : ((diracProba x₀).toFiniteMeasure : Measure M) = Measure.dirac x₀ := rfl
  simpa only [hdir, integral_dirac' _ _ hwb.stronglyMeasurable] using h

/-- A true terminal Dirac law and the actual adjoint equation force initial mass one.
No probability-measure premise is supplied. -/
theorem adjoint_density_probability
    {a b : ℝ} (hab : a < b) (x₀ : M)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x p.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x).baseSet))
    (k : ℝ → M → ℝ)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (Ioo a b ×ˢ univ))
    (hk₀ : ∀ r ∈ Ioo a b, ∀ y, 0 ≤ k r y)
    (hheat : ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => k t y)
      (-laplacian (LeviCivita (g r)) (g r) (k r) y -
        (1 / 2) * traceTimeDerivMetric I g r y * k r y) r)
    (ν : ℝ → FiniteMeasure M)
    (hν : ∀ r ∈ Ioo a b, (ν r : Measure M) =
      (riemannianMeasureFamily g r).withDensity (fun y => ENNReal.ofReal (k r y)))
    (hleft : Tendsto ν (𝓝[>] a) (𝓝 (ν a)))
    (hright : Tendsto ν (𝓝[<] b) (𝓝 (diracProba x₀).toFiniteMeasure))
    : IsProbabilityMeasure (ν a : Measure M) := by
  have hforward (r : ℝ) (_hr : r ∈ Ioo a b) (y : M) :
      HasDerivAt (fun _ : ℝ => (1 : ℝ))
        (laplacian (LeviCivita (g r)) (g r) (fun _ : M => 1) y) r := by
    simpa only [laplacian_const] using hasDerivAt_const r (1 : ℝ)
  have h := adjoint_density_heat_value hab x₀ g hg k (fun _ _ => 1) hk
    contMDiffOn_const continuousOn_const hk₀ hheat ν hν hleft hright hforward
  apply isProbabilityMeasure_iff_real.mpr
  simpa only [integral_const, smul_eq_mul, mul_one] using h

/-- Actual integrated gradient energy is finite and equals the loss of the square pairing.
Both weak endpoints may be arbitrary finite measures. -/
theorem adjoint_density_heat_energy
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
      (laplacian (LeviCivita (g r)) (g r) (w r) y) r) :
    IntervalIntegrable (fun r => ∫ y,
      (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)
        ∂(ν r : Measure M)) volume a b ∧
    (∫ y, (w a y) ^ 2 ∂(ν a : Measure M)) - (∫ y, (w b y) ^ 2 ∂(μb : Measure M)) =
      2 * ∫ r in a..b, ∫ y,
        (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)
          ∂(ν r : Measure M) := by
  let energy : ℝ → ℝ := fun r => ∫ y,
    (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)
      ∂(ν r : Measure M)
  let residual : ℝ → ℝ := fun r => ∫ y,
    laplacian (LeviCivita (g r)) (g r) (fun y => (w r y) ^ 2) y -
      deriv (fun t => (w t y) ^ 2) r ∂(ν r : Measure M)
  have hslice (r : ℝ) (hr : r ∈ Ioo a b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w r) := by
    exact contMDiffOn_univ.mp (hw.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (s := (univ : Set M)) (fun _ _ => ⟨hr, mem_univ _⟩))
  have hres (r : ℝ) (hr : r ∈ Ioo a b) (y : M) :
      deriv (fun t => (w t y) ^ 2) r -
        laplacian (LeviCivita (g r)) (g r) (fun y => (w r y) ^ 2) y =
          -2 * (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y) := by
    simp only [pow_two]
    rw [((hforward r hr y).fun_mul (hforward r hr y)).deriv,
      laplacian_mul_at (LeviCivita (g r)) (g r)
        (Eventually.of_forall ((hslice r hr).mdifferentiable (by simp)))
        (Eventually.of_forall ((hslice r hr).mdifferentiable (by simp)))
        ((gradientFun_smooth (g r) (hslice r hr)).mdifferentiable (by simp) y)
        ((gradientFun_smooth (g r) (hslice r hr)).mdifferentiable (by simp) y)]
    ring
  have hsub (r : ℝ) (hr : r ∈ Ioo a b) (y : M) :
      deriv (fun t => (w t y) ^ 2) r -
        laplacian (LeviCivita (g r)) (g r) (fun z => (w r z) ^ 2) y ≤ 0 := by
    rw [hres r hr y]
    nlinarith [metric_inner_self_nonneg (g r) y (gradientFun (g r) (w r) y)]
  have heq : EqOn residual (fun r => 2 * energy r) (Ioo a b) := by
    intro r hr
    dsimp only [residual, energy]
    calc
      _ = ∫ y, 2 * (g r).inner y (gradientFun (g r) (w r) y)
          (gradientFun (g r) (w r) y) ∂(ν r : Measure M) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by linarith [hres r hr y]
      _ = _ := integral_const_mul _ _
  have h := adjoint_density_subsolution_dissipation hab g hg k
    (fun r y => (w r y) ^ 2) hk (hw.pow 2) (hwc.fun_pow 2) hk₀ hheat ν μb hν
    hleft hright hsub
  have hi : IntervalIntegrable (fun r => 2 * energy r) volume a b :=
    (intervalIntegrable_congr_uIoo (uIoo_of_le hab.le ▸ heq)).mp h.1
  have henergy : IntervalIntegrable energy volume a b := by
    convert! hi.const_mul (1 / 2 : ℝ) using 1
    funext r
    ring
  have he := h.2
  change (∫ r in a..b, residual r) = _ at he
  rw [intervalIntegral.integral_congr_Ioo_of_le hab.le heq,
    intervalIntegral.integral_const_mul] at he
  exact ⟨henergy, he.symm⟩

/-- Exact variance dissipation at a true terminal Dirac law, without an integrability premise. -/
theorem adjoint_density_heat_variance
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
      (laplacian (LeviCivita (g r)) (g r) (w r) y) r) :
    (∫ y, (w a y) ^ 2 ∂(ν a : Measure M)) - (∫ y, w a y ∂(ν a : Measure M)) ^ 2 =
      2 * ∫ r in a..b, ∫ y,
        (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)
          ∂(ν r : Measure M) := by
  have h := (adjoint_density_heat_energy hab g hg k w hk hw hwc hk₀ hheat
    ν (diracProba x₀).toFiniteMeasure hν hleft hright hforward).2
  have hwb : Continuous (w b) := hwc.comp_continuous
    (continuous_const.prodMk continuous_id) (fun y => ⟨⟨hab.le, le_rfl⟩, mem_univ y⟩)
  have hdir : ((diracProba x₀).toFiniteMeasure : Measure M) = Measure.dirac x₀ := rfl
  rw [hdir, integral_dirac' _ _ (hwb.fun_pow 2).stronglyMeasurable] at h
  rw [adjoint_density_heat_value hab x₀ g hg k w hk hw hwc hk₀ hheat ν hν hleft hright hforward]
  exact h

end DifferentialGeometry.Analysis.Parabolic
