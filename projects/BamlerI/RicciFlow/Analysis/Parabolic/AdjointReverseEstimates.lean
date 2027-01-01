/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.AdjointWeightedDissipation
import RicciFlow.Analysis.Parabolic.AdjointEntropy
import RicciFlow.Analysis.Parabolic.AdjointBochner

/-!
# Actual reverse heat-energy and logarithmic entropy estimates

The actual forward/adjoint PDEs, canonical volume, finite weak endpoints and
actual super Ricci metric variation produce reverse energy/information bounds.
The Dirac specializations are reverse Poincare and reverse logarithmic Sobolev.
Initial data need only be continuous; there is no initial gradient hypothesis,
and logarithmic data may vanish initially. The actual tested gradient energy
or information is assumed continuous only on the positive-time closed-final
slab (a,b]. Joint interior regularity and parabolic sign are derived.

These are conditional consumers of actual PDE solutions and actual weak
measure laws. They do not construct the heat kernel, prove equality rigidity,
or formalize the full geometric Hessian-deficit identities.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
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

/-- Actual reverse heat-energy estimate between finite weak endpoints. -/
theorem adjoint_density_reverse_heat_energy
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
    (hGc : ContinuousOn (fun p : ℝ × M =>
      (g p.1).inner p.2 (gradientFun (g p.1) (w p.1) p.2)
        (gradientFun (g p.1) (w p.1) p.2)) (Ioc a b ×ˢ univ))
    (Q : ℝ → (x : M) → Tensor0SSpace 2 I x)
    (hgdot : ∀ r ∈ Ioo a b, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun t => (g t).inner x X Y) (-2 * Q r x (vec2 X Y)) r)
    (hQ : ∀ r ∈ Ioo a b, ∀ (x : M) (V : TangentSpace I x),
      Q r x (vec2 V V) ≤ metricRicciAt (g r) x (vec2 V V)) :
    2 * (b-a) * (∫ y,
      (g b).inner y (gradientFun (g b) (w b) y) (gradientFun (g b) (w b) y)
      ∂(μb : Measure M)) ≤
      (∫ y, (w a y)^2 ∂(ν a : Measure M)) - (∫ y, (w b y)^2 ∂(μb : Measure M)) := by
  let G : ℝ → M → ℝ := fun r y =>
    (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)
  have hslice (r : ℝ) (hr : r ∈ Ioo a b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w r) := by
    exact contMDiffOn_univ.mp (hw.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (s := (univ : Set M)) (fun _ _ => ⟨hr, mem_univ _⟩))
  have hsub (r : ℝ) (hr : r ∈ Ioo a b) (y : M) :
      deriv (fun t => G t y) r - laplacian (LeviCivita (g r)) (g r) (G r) y ≤ 0 := by
    have h := heat_norm_gradient_evolution_le isOpen_Ioo hr g (hw.of_le (by simp))
      (hslice r hr) y (Q r y) (hgdot r hr y) (hQ r hr y) (hforward r hr)
    have hn := normSq0S_nonneg (g r) y 2
      (hessianSec (metricCov (g r)) (metricCov_smooth (g r)) (w r) (hslice r hr) y)
    exact h.trans (by nlinarith)
  have henergy := adjoint_density_heat_energy hab g hg k w hk hw hwc hk₀ hheat
    ν μb hν hleft hright hforward
  have h := adjoint_density_weighted_dissipation (C := 0) hab g hg k G hk
    (gradSq_joint g isOpen_Ioo hg w hw) hGc hk₀
    (fun r _ y => metric_inner_self_nonneg (g r) y _) hheat ν μb hν hright
    henergy.1 (fun r hr y => by simpa only [zero_mul] using hsub r hr y)
  have hn : 0 ≤ ∫ r in a..b, (r-a) * ∫ y,
      laplacian (LeviCivita (g r)) (g r) (G r) y - deriv (fun t => G t y) r
      ∂(ν r : Measure M) := by
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo hab.le
      (f := fun _ : ℝ => (0 : ℝ)) intervalIntegrable_const h.2.1
      (fun r hr => mul_nonneg (sub_nonneg.mpr hr.1.le)
        (MeasureTheory.integral_nonneg (μ := (ν r : Measure M))
          (fun y => sub_nonneg.mpr (sub_nonpos.mp (hsub r hr y)))))
    simpa only [intervalIntegral.integral_zero] using hm
  rw [h.2.2] at hn
  dsimp only [G] at hn
  linarith [henergy.2]

/-- Actual reverse information estimate between finite weak endpoints. -/
theorem adjoint_density_reverse_heat_entropy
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
    (hpos : ∀ r ∈ Ioc a b, ∀ y : M, 0 < w r y)
    (hGc : ContinuousOn (fun p : ℝ × M =>
      (g p.1).inner p.2 (gradientFun (g p.1) (w p.1) p.2)
        (gradientFun (g p.1) (w p.1) p.2) / w p.1 p.2) (Ioc a b ×ˢ univ))
    (Q : ℝ → (x : M) → Tensor0SSpace 2 I x)
    (hgdot : ∀ r ∈ Ioo a b, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun t => (g t).inner x X Y) (-2 * Q r x (vec2 X Y)) r)
    (hQ : ∀ r ∈ Ioo a b, ∀ (x : M) (V : TangentSpace I x),
      Q r x (vec2 V V) ≤ metricRicciAt (g r) x (vec2 V V)) :
    (b-a) * (∫ y,
      (g b).inner y (gradientFun (g b) (w b) y) (gradientFun (g b) (w b) y) / w b y
      ∂(μb : Measure M)) ≤
      (∫ y, w a y * Real.log (w a y) ∂(ν a : Measure M)) -
        (∫ y, w b y * Real.log (w b y) ∂(μb : Measure M)) := by
  let G : ℝ → M → ℝ := fun r y =>
    (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y) / w r y
  have hp (r : ℝ) (hr : r ∈ Ioo a b) (y : M) : 0 < w r y :=
    hpos r ⟨hr.1, hr.2.le⟩ y
  have hslice (r : ℝ) (hr : r ∈ Ioo a b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w r) := by
    exact contMDiffOn_univ.mp (hw.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (s := (univ : Set M)) (fun _ _ => ⟨hr, mem_univ _⟩))
  have hsub (r : ℝ) (hr : r ∈ Ioo a b) (y : M) :
      deriv (fun t => G t y) r - laplacian (LeviCivita (g r)) (g r) (G r) y ≤ 0 := by
    have h := heat_information_evolution_le isOpen_Ioo hr g (hw.of_le (by simp))
      (hslice r hr) hp y (Q r y) (hgdot r hr y) (hQ r hr y) (hforward r hr)
    have hlog : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => Real.log (w r z)) := by
      rw [← contMDiffOn_univ]
      exact (hslice r hr).contMDiffOn.log (fun z _ => (hp r hr z).ne')
    have hn := normSq0S_nonneg (g r) y 2
      (hessianSec (metricCov (g r)) (metricCov_smooth (g r))
        (fun z => Real.log (w r z)) hlog y)
    exact h.trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hp r hr y).le) hn)
  have henergy := adjoint_density_heat_entropy hab g hg k w hk hw hwc hk₀ hheat
    ν μb hν hleft hright hforward hp
  have h := adjoint_density_weighted_dissipation (C := 0) hab g hg k G hk
    ((gradSq_joint g isOpen_Ioo hg w hw).div₀ hw (fun p hp' => (hp p.1 hp'.1 p.2).ne'))
    hGc hk₀ (fun r hr y => div_nonneg (metric_inner_self_nonneg (g r) y _) (hp r hr y).le)
    hheat ν μb hν hright henergy.1
    (fun r hr y => by simpa only [zero_mul] using hsub r hr y)
  have hn : 0 ≤ ∫ r in a..b, (r-a) * ∫ y,
      laplacian (LeviCivita (g r)) (g r) (G r) y - deriv (fun t => G t y) r
      ∂(ν r : Measure M) := by
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo hab.le
      (f := fun _ : ℝ => (0 : ℝ)) intervalIntegrable_const h.2.1
      (fun r hr => mul_nonneg (sub_nonneg.mpr hr.1.le)
        (MeasureTheory.integral_nonneg (μ := (ν r : Measure M))
          (fun y => sub_nonneg.mpr (sub_nonpos.mp (hsub r hr y)))))
    simpa only [intervalIntegral.integral_zero] using hm
  rw [h.2.2] at hn
  dsimp only [G] at hn
  linarith [henergy.2]

/-- Reverse Poincare at a genuine Dirac endpoint, with no initial gradient assumption. -/
theorem adjoint_density_reverse_poincare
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
    (hGc : ContinuousOn (fun p : ℝ × M =>
      (g p.1).inner p.2 (gradientFun (g p.1) (w p.1) p.2)
        (gradientFun (g p.1) (w p.1) p.2)) (Ioc a b ×ˢ univ))
    (Q : ℝ → (x : M) → Tensor0SSpace 2 I x)
    (hgdot : ∀ r ∈ Ioo a b, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun t => (g t).inner x X Y) (-2 * Q r x (vec2 X Y)) r)
    (hQ : ∀ r ∈ Ioo a b, ∀ (x : M) (V : TangentSpace I x),
      Q r x (vec2 V V) ≤ metricRicciAt (g r) x (vec2 V V)) :
    2 * (b-a) * (g b).inner x₀ (gradientFun (g b) (w b) x₀)
      (gradientFun (g b) (w b) x₀) ≤
      (∫ y, (w a y)^2 ∂(ν a : Measure M)) - (∫ y, w a y ∂(ν a : Measure M))^2 := by
  have h := adjoint_density_reverse_heat_energy hab g hg k w hk hw hwc hk₀ hheat
    ν (diracProba x₀).toFiniteMeasure hν hleft hright hforward hGc Q hgdot hQ
  have hwb : Continuous (w b) := hwc.comp_continuous
    (continuous_const.prodMk continuous_id) (fun y => ⟨⟨hab.le, le_rfl⟩, mem_univ y⟩)
  have hgb : Continuous (fun y => (g b).inner y (gradientFun (g b) (w b) y)
      (gradientFun (g b) (w b) y)) :=
    hGc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨⟨hab, le_rfl⟩, mem_univ y⟩)
  have hdir : ((diracProba x₀).toFiniteMeasure : Measure M) = Measure.dirac x₀ := rfl
  rw [hdir, integral_dirac' _ _ hgb.stronglyMeasurable,
    integral_dirac' _ _ (hwb.fun_pow 2).stronglyMeasurable] at h
  rw [adjoint_density_heat_value hab x₀ g hg k w hk hw hwc hk₀ hheat ν hν hleft hright hforward]
  exact h

/-- Reverse logarithmic Sobolev at a genuine Dirac endpoint; initial zeros are permitted. -/
theorem adjoint_density_reverse_log_sobolev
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
    (hpos : ∀ r ∈ Ioc a b, ∀ y : M, 0 < w r y)
    (hGc : ContinuousOn (fun p : ℝ × M =>
      (g p.1).inner p.2 (gradientFun (g p.1) (w p.1) p.2)
        (gradientFun (g p.1) (w p.1) p.2) / w p.1 p.2) (Ioc a b ×ˢ univ))
    (Q : ℝ → (x : M) → Tensor0SSpace 2 I x)
    (hgdot : ∀ r ∈ Ioo a b, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun t => (g t).inner x X Y) (-2 * Q r x (vec2 X Y)) r)
    (hQ : ∀ r ∈ Ioo a b, ∀ (x : M) (V : TangentSpace I x),
      Q r x (vec2 V V) ≤ metricRicciAt (g r) x (vec2 V V)) :
    (b-a) * ((g b).inner x₀ (gradientFun (g b) (w b) x₀)
      (gradientFun (g b) (w b) x₀) / w b x₀) ≤
      (∫ y, w a y * Real.log (w a y) ∂(ν a : Measure M)) -
        (∫ y, w a y ∂(ν a : Measure M)) * Real.log (∫ y, w a y ∂(ν a : Measure M)) := by
  have h := adjoint_density_reverse_heat_entropy hab g hg k w hk hw hwc hk₀ hheat
    ν (diracProba x₀).toFiniteMeasure hν hleft hright hforward hpos hGc Q hgdot hQ
  have hwb : Continuous (w b) := hwc.comp_continuous
    (continuous_const.prodMk continuous_id) (fun y => ⟨⟨hab.le, le_rfl⟩, mem_univ y⟩)
  have hgb : Continuous (fun y => (g b).inner y (gradientFun (g b) (w b) y)
      (gradientFun (g b) (w b) y) / w b y) :=
    hGc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨⟨hab, le_rfl⟩, mem_univ y⟩)
  have hdir : ((diracProba x₀).toFiniteMeasure : Measure M) = Measure.dirac x₀ := rfl
  have hwl : Continuous (fun y => w b y * Real.log (w b y)) :=
    Real.continuous_mul_log.comp hwb
  rw [hdir, integral_dirac' _ _ hgb.stronglyMeasurable,
    integral_dirac' _ _ hwl.stronglyMeasurable] at h
  rw [adjoint_density_heat_value hab x₀ g hg k w hk hw hwc hk₀ hheat ν hν hleft hright hforward]
  exact h

end DifferentialGeometry.Analysis.Parabolic
