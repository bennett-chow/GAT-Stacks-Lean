/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Kernel.FisherEndomorphism
import RicciFlow.Analysis.Heat.Kernel.SmoothInitialLinearity
import RicciFlow.Geometry.Operator.HessianLinearity
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
import DifferentialGeometry.Tensor.Multilinear.Bundle.Evaluation

/-!
# Mixed production for the constructed stationary score potentials

Linearity is proved for the actual spectral evolution. Polarization uses
spatial integrability and the already proved diagonal weighted identities.
The endomorphism square is formed before restricting to any tangent plane.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Laplacian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The constructed score potential is additive in the frozen tangent direction. -/
theorem heatKernelScorePotential_add (g : SmoothRiemannianMetric I M)
    {τ : ℝ} (hτ : 0 < τ) (x : M) (u v : TangentSpace I x) (c : ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    heatKernelScorePotential g hτ x (u+v) c r =
      heatKernelScorePotential g hτ x u c r + heatKernelScorePotential g hτ x v c r := by
  have hi : heatKernelScoreInitial g hτ x (u+v) c =
      heatKernelScoreInitial g hτ x u c + heatKernelScoreInitial g hτ x v c := by
    apply SmoothScalar.ext
    funext y
    have ha : manifoldDensityScore I (fun z y => heatKernel g τ z y) x (u+v) y =
        manifoldDensityScore I (fun z y => heatKernel g τ z y) x u y +
          manifoldDensityScore I (fun z y => heatKernel g τ z y) x v y :=
      map_add (mfderiv I 𝓘(ℝ, ℝ) (fun z => Real.log (heatKernel g τ z y)) x) u v
    change c * manifoldDensityScore I (fun z y => heatKernel g τ z y) x (u+v) y =
      c * manifoldDensityScore I (fun z y => heatKernel g τ z y) x u y +
        c * manifoldDensityScore I (fun z y => heatKernel g τ z y) x v y
    rw [ha, mul_add]
  funext y
  unfold heatKernelScorePotential
  rw [hi]
  exact scalarHeatFlow_smoothInitial_add g _ _ hr y

/-- The constructed score potential respects real scaling of its frozen tangent. -/
theorem heatKernelScorePotential_smul (g : SmoothRiemannianMetric I M)
    {τ : ℝ} (hτ : 0 < τ) (x : M) (v : TangentSpace I x) (a c : ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    heatKernelScorePotential g hτ x (a • v) c r =
      a • heatKernelScorePotential g hτ x v c r := by
  have hi : heatKernelScoreInitial g hτ x (a • v) c =
      a • heatKernelScoreInitial g hτ x v c := by
    apply SmoothScalar.ext
    funext y
    have ha : manifoldDensityScore I (fun z y => heatKernel g τ z y) x (a • v) y =
        a * manifoldDensityScore I (fun z y => heatKernel g τ z y) x v y :=
      map_smul (mfderiv I 𝓘(ℝ, ℝ) (fun z => Real.log (heatKernel g τ z y)) x) a v
    change c * manifoldDensityScore I (fun z y => heatKernel g τ z y) x (a • v) y =
      a * (c * manifoldDensityScore I (fun z y => heatKernel g τ z y) x v y)
    rw [ha]
    ring
  funext y
  unfold heatKernelScorePotential
  rw [hi]
  exact scalarHeatFlow_smoothInitial_smul g _ _ hr y

private def production (g : SmoothRiemannianMetric I M) (f : M → ℝ) (y : M) : ℝ :=
  2 * normSq0S g y 2 (hessTensorAt g f y) +
    2 * metricRicciAt g y (vec2 (gradientFun g f y) (gradientFun g f y))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M] in
private theorem production_continuous (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) : Continuous (production g f) := by
  let V : ContMDiffSection I E ∞ (TangentSpace I) := ⟨gradientFun g f, gradientFun_smooth g hf⟩
  have hh := normSq0S_cont g (hessianSec (metricCov g) (metricCov_smooth g) f hf)
  have hR := (TensorMultilinear.contMDiff_tensor0SField_apply (metricRicci g)
    (fun _ : Fin 2 => V)).continuous
  have hvec (y : M) : (fun _ : Fin 2 => V y) = vec2 (V y) (V y) := by
    funext i
    fin_cases i <;> rfl
  convert! ((continuous_const (y := (2 : ℝ))).mul hh).add
    ((continuous_const (y := (2 : ℝ))).mul hR) using 1
  funext y
  dsimp only [Pi.add_apply, Pi.mul_apply]
  rw [hessianSec_eq_hessTensorAt, hvec, metricRicci_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M] in
private theorem production_polarize (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (y : M) :
    production g (fun z => f z + h z) y - production g f y - production g h y =
      2 * (2 * inner0S g y 2 (hessTensorAt g f y) (hessTensorAt g h y) +
        2 * metricRicciAt g y (vec2 (gradientFun g f y) (gradientFun g h y))) := by
  simp only [production, hessTensorAt_add g hf hh, normSq0S_add,
    gradientFun_add g (hf.mdifferentiable (by simp) y) (hh.mdifferentiable (by simp) y),
    metricRicciAt_apply_eq_ricciTensor, map_add, add_apply]
  rw [ricciTensor_symm g y (gradientFun g h y) (gradientFun g f y)]
  ring


/-- Exact mixed weighted production for the constructed kernel and its score potentials. -/
theorem heatKernelFisherEndomorphism_mixed_weighted_defect
    (g : SmoothRiemannianMetric I M)
    (hRic : ∀ (y : M) (V : TangentSpace I y), 0 ≤ metricRicciAt g y (vec2 V V))
    {τ : ℝ} (hτ : 0 < τ) (x : M) (u v : TangentSpace I x) :
    let A := heatKernelFisherEndomorphism g hτ x
    let w (η : TangentSpace I x) := heatKernelScorePotential g hτ x η (2*τ)
    let D (r : ℝ) := ∫ y,
      2 * inner0S g y 2 (hessTensorAt g (w u r) y) (hessTensorAt g (w v r) y) +
      2 * metricRicciAt g y (vec2 (gradientFun g (w u r) y) (gradientFun g (w v r) y))
        ∂(heatKernelFiniteMeasure g (τ-r) x : Measure M)
    IntervalIntegrable (fun r => r * D r) volume 0 τ ∧
      (∫ r in (0 : ℝ)..τ, r * D r) = τ * g.inner x u ((A - A.comp A) v) := by
  let A := heatKernelFisherEndomorphism g hτ x
  let w (η : TangentSpace I x) := heatKernelScorePotential g hτ x η (2*τ)
  let ν (r : ℝ) := (heatKernelFiniteMeasure g (τ-r) x : Measure M)
  let d (η : TangentSpace I x) (r : ℝ) := ∫ y, production g (w η r) y ∂ν r
  let m (r : ℝ) := ∫ y,
    2 * inner0S g y 2 (hessTensorAt g (w u r) y) (hessTensorAt g (w v r) y) +
    2 * metricRicciAt g y (vec2 (gradientFun g (w u r) y) (gradientFun g (w v r) y)) ∂ν r
  have hs (η : TangentSpace I x) {r : ℝ} (hr : 0 ≤ r) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (w η r) :=
    scalarHeatFlow_smoothInitial_slice_contMDiff g (heatKernelScoreInitial g hτ x η (2*τ))
      (show r ∈ Icc 0 r from ⟨hr, le_rfl⟩)
  have hi (η : TangentSpace I x) {r : ℝ} (hr : 0 ≤ r) :
      Integrable (production g (w η r)) (ν r) :=
    (production_continuous g (hs η hr)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp {r : ℝ} (hr : 0 ≤ r) : m r = (d (u+v) r - d u r - d v r) / 2 := by
    have hsum : w (u+v) r = fun y => w u r y + w v r y :=
      heatKernelScorePotential_add g hτ x u v (2*τ) hr
    have he (y : M) :
        2 * inner0S g y 2 (hessTensorAt g (w u r) y) (hessTensorAt g (w v r) y) +
          2 * metricRicciAt g y (vec2 (gradientFun g (w u r) y) (gradientFun g (w v r) y)) =
        (production g (w (u+v) r) y - production g (w u r) y - production g (w v r) y)/2 := by
      rw [hsum]
      linarith [production_polarize g (hs u hr) (hs v hr) y]
    dsimp only [m, d]
    simp_rw [he]
    have hj := integral_sub ((hi (u+v) hr).sub (hi u hr)) (hi v hr)
    simp only [Pi.sub_apply] at hj
    rw [integral_div, hj, integral_sub (hi (u+v) hr) (hi u hr)]
  have hd (η : TangentSpace I x) :=
    heatKernelFisherEndomorphism_weighted_defect g hRic hτ x η
  have hw (η : TangentSpace I x) : IntervalIntegrable (fun r => r*d η r) volume 0 τ :=
    (hd η).1
  have he : EqOn (fun r => r * m r)
      (fun r => (r*d (u+v) r - r*d u r - r*d v r)/2) (Ioo 0 τ) := by
    intro r hr
    change r*m r = _
    rw [hp hr.1.le]
    ring
  have hlin := (((hw (u+v)).sub (hw u)).sub (hw v)).div_const 2
  change IntervalIntegrable (fun r => r*m r) volume 0 τ ∧ _
  refine ⟨hlin.congr_uIoo (fun r hr => (he (by simpa only [uIoo_of_le hτ.le] using hr)).symm), ?_⟩
  change (∫ r in (0 : ℝ)..τ, r*m r) = _
  rw [intervalIntegral.integral_congr_Ioo_of_le hτ.le he,
    intervalIntegral.integral_div,
    intervalIntegral.integral_sub ((hw (u+v)).sub (hw u)) (hw v),
    intervalIntegral.integral_sub (hw (u+v)) (hw u)]
  change ((∫ r in (0 : ℝ)..τ, r*d (u+v) r) - (∫ r in (0 : ℝ)..τ, r*d u r) -
    (∫ r in (0 : ℝ)..τ, r*d v r))/2 = _
  have hid (η : TangentSpace I x) : (∫ r in (0 : ℝ)..τ, r*d η r) =
      τ * g.inner x η ((A-A.comp A) η) := (hd η).2
  rw [hid (u+v), hid u, hid v]
  have hsa (η ζ : TangentSpace I x) : g.inner x η (A ζ) = g.inner x (A η) ζ :=
    heatKernelFisherEndomorphism_selfAdjoint g hτ x η ζ
  have hb : g.inner x v ((A-A.comp A) u) = g.inner x u ((A-A.comp A) v) := by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    rw [hsa v u, g.symm x (A v) u, hsa v (A u), hsa u (A v), g.symm x (A v) (A u)]
  change (τ * g.inner x (u+v) ((A-A.comp A) (u+v)) -
    τ * g.inner x u ((A-A.comp A) u) - τ * g.inner x v ((A-A.comp A) v))/2 = _
  simp only [map_add, add_apply]
  rw [hb]
  ring

end DifferentialGeometry.Analysis.HeatEquation
