/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Kernel.ScorePotentials
import RicciFlow.MeasureTheory.Information.ManifoldFisherForm

/-!
# The constructed heat kernel's Fisher endomorphism

The canonical metric duality map represents the actual density-score form.
Its terminal-gradient realization follows from the constructed score potential,
so neither linearity of those terminal gradients nor self-adjointness is an
assumed field. The weighted defect uses the full tangent-space square.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
omit [ConnectedSpace M] in
private theorem fixed_kernel_smooth (g : SmoothRiemannianMetric I M)
    {τ : ℝ} (hτ : 0 < τ) :
    ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun z : M × M => heatKernel g τ z.1 z.2) := by
  exact contMDiffOn_univ.mp ((contMDiffOn_heatKernel g).comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn (s := univ)
    (fun _ _ => ⟨hτ, mem_univ _⟩))

/-- The actual normalized stationary Fisher endomorphism in the metric at the pole. -/
def heatKernelFisherEndomorphism (g : SmoothRiemannianMetric I M)
    {τ : ℝ} (hτ : 0 < τ) (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x := by
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  exact manifoldDensityFisherEndomorphism (riemannianVolumeMeasure (I := I) (M := M) g)
    (fun z y => heatKernel g τ z y) ((fixed_kernel_smooth g hτ).of_le (by simp))
    (heatKernel_pos g hτ) x g (2*τ)

/-- Pairing with the constructed endomorphism gives the actual normalized Fisher integral. -/
theorem heatKernelFisherEndomorphism_pairing (g : SmoothRiemannianMetric I M)
    {τ : ℝ} (hτ : 0 < τ) (x : M) (u v : TangentSpace I x) :
    g.inner x u (heatKernelFisherEndomorphism g hτ x v) =
      2*τ * ∫ y, manifoldDensityScore I (fun z y => heatKernel g τ z y) x u y *
        manifoldDensityScore I (fun z y => heatKernel g τ z y) x v y
          ∂(heatKernelFiniteMeasure g τ x : Measure M) := by
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  rw [g.symm, coe_heatKernelFiniteMeasure g hτ]
  have h := manifoldDensityFisherEndomorphism_pairing
    (riemannianVolumeMeasure (I := I) (M := M) g) (fun z y => heatKernel g τ z y)
    ((fixed_kernel_smooth g hτ).of_le (by simp))
    (heatKernel_pos g hτ) x g (2*τ) u v
  rw [manifoldDensityFisherForm_symm (riemannianVolumeMeasure (I := I) (M := M) g)
    (fun z y => heatKernel g τ z y) ((fixed_kernel_smooth g hτ).of_le (by simp))
    (heatKernel_pos g hτ) x v u] at h
  exact h

/-- The constructed normalized score potential realizes the actual Fisher endomorphism. -/
theorem heatKernelScorePotential_gradient_eq_fisher (g : SmoothRiemannianMetric I M)
    {τ : ℝ} (hτ : 0 < τ) (x : M) (v : TangentSpace I x) :
    gradientFun g (heatKernelScorePotential g hτ x v (2*τ) τ) x =
      heatKernelFisherEndomorphism g hτ x v := by
  apply (metricFlatEquiv g x).injective
  ext u
  change g.inner x (gradientFun g (heatKernelScorePotential g hτ x v (2*τ) τ) x) u = _
  rw [metricFlatEquiv_apply, g.symm x _ u, g.symm x _ u,
    heatKernelFisherEndomorphism_pairing]
  exact (heatKernelScorePotential_terminal g hτ x v (2*τ)).2.2.2.1 u

/-- The actual heat-kernel Fisher endomorphism is self-adjoint for its metric. -/
theorem heatKernelFisherEndomorphism_selfAdjoint (g : SmoothRiemannianMetric I M)
    {τ : ℝ} (hτ : 0 < τ) (x : M) (u v : TangentSpace I x) :
    g.inner x u (heatKernelFisherEndomorphism g hτ x v) =
      g.inner x (heatKernelFisherEndomorphism g hτ x u) v := by
  rw [g.symm x _ v, heatKernelFisherEndomorphism_pairing,
    heatKernelFisherEndomorphism_pairing]
  simp only [mul_comm]

/-- Actual nonnegative Ricci geometry yields the Fisher quadratic and gradient contractions. -/
theorem heatKernelFisherEndomorphism_bounds (g : SmoothRiemannianMetric I M)
    (hRic : ∀ (y : M) (V : TangentSpace I y), 0 ≤ metricRicciAt g y (vec2 V V))
    {τ : ℝ} (hτ : 0 < τ) (x : M) (v : TangentSpace I x) :
    let A := heatKernelFisherEndomorphism g hτ x
    0 ≤ g.inner x v (A v) ∧ g.inner x (A v) (A v) ≤ g.inner x v (A v) ∧
      g.inner x v (A v) ≤ g.inner x v v := by
  dsimp only
  rw [← heatKernelScorePotential_gradient_eq_fisher]
  have h := heatKernelScorePotential_fisher_defect g hRic hτ x v
  rw [h.2.1]
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- Exact weighted production is the quadratic form of the full endomorphism defect. -/
theorem heatKernelFisherEndomorphism_weighted_defect (g : SmoothRiemannianMetric I M)
    (hRic : ∀ (y : M) (V : TangentSpace I y), 0 ≤ metricRicciAt g y (vec2 V V))
    {τ : ℝ} (hτ : 0 < τ) (x : M) (v : TangentSpace I x) :
    let A := heatKernelFisherEndomorphism g hτ x
    let w := heatKernelScorePotential g hτ x v (2*τ)
    let D (r : ℝ) := ∫ y, 2 * normSq0S g y 2 (hessTensorAt g (w r) y) +
      2 * metricRicciAt g y (vec2 (gradientFun g (w r) y) (gradientFun g (w r) y))
        ∂(heatKernelFiniteMeasure g (τ-r) x : Measure M)
    IntervalIntegrable (fun r => r * D r) volume 0 τ ∧
      (∫ r in (0 : ℝ)..τ, r * D r) = τ * g.inner x v ((A - A.comp A) v) := by
  have h := heatKernelScorePotential_fisher_defect g hRic hτ x v
  refine ⟨h.2.2.2.2.2.1, ?_⟩
  rw [h.2.2.2.2.2.2]
  rw [← h.2.1, heatKernelScorePotential_gradient_eq_fisher]
  dsimp only [LinearMap.sub_apply, LinearMap.comp_apply]
  rw [map_sub, heatKernelFisherEndomorphism_selfAdjoint g hτ x v
    (heatKernelFisherEndomorphism g hτ x v)]

end DifferentialGeometry.Analysis.HeatEquation
