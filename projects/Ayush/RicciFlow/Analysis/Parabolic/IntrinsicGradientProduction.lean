/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.AdjointWeightedDissipation
import RicciFlow.Analysis.Parabolic.AdjointEntropy
import RicciFlow.Analysis.Parabolic.AdjointBochner
import RicciFlow.Geometry.Operator.IntrinsicHessian

/-!
# Gradient production with interior spatial regularity

Actual forward/adjoint PDEs yield the unweighted and reverse time-weighted
integrals of the canonical Hessian square and Ricci-minus-Q term. Spatial
smoothness is derived from joint smoothness only inside (a,b). The Hessian
is the unbundled actual tensor, so no endpoint or off-interval Hessian witness
is needed merely to state the time integral. Its endpoint values do not affect
that integral. No Hessian bound or production integrability is assumed.

The unweighted identity requires closed continuity of the canonical gradient
square. The reverse weighted identity requires closed continuity of the heat
solution and gradient-square continuity only on (a,b]. In geometric uses,
endpoint gradients must be interpreted using the corresponding endpoint
regularity; this theorem does not infer endpoint differentiability from a
totalized differential operator. Neither theorem constructs a heat kernel.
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

/-- Actual unweighted Hessian production equals the gradient-energy loss. -/
theorem adjoint_density_gradient_production_intrinsic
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
        (gradientFun (g p.1) (w p.1) p.2)) (Icc a b ×ˢ univ))
    (Q : ℝ → (x : M) → Tensor0SSpace 2 I x)
    (hgdot : ∀ r ∈ Ioo a b, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun t => (g t).inner x X Y) (-2 * Q r x (vec2 X Y)) r)
    (hQ : ∀ r ∈ Ioo a b, ∀ (x : M) (V : TangentSpace I x),
      Q r x (vec2 V V) ≤ metricRicciAt (g r) x (vec2 V V)) :
    let D : ℝ → ℝ := fun r => ∫ y, 2 * normSq0S (g r) y 2
        (hessTensorAt (g r) (w r) y) +
      2 * (metricRicciAt (g r) y
        (vec2 (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)) -
        Q r y (vec2 (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y))) ∂(ν r : Measure M)
    (∀ r ∈ Ioo a b, 0 ≤ D r) ∧ IntervalIntegrable D volume a b ∧
    (∫ r in a..b, D r) =
      (∫ y, (g a).inner y (gradientFun (g a) (w a) y) (gradientFun (g a) (w a) y)
        ∂(ν a : Measure M)) -
      (∫ y, (g b).inner y (gradientFun (g b) (w b) y) (gradientFun (g b) (w b) y)
        ∂(μb : Measure M)) := by
  let G : ℝ → M → ℝ := fun r y =>
    (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)
  let d : ℝ → M → ℝ := fun r y => 2 * normSq0S (g r) y 2
        (hessTensorAt (g r) (w r) y) +
      2 * (metricRicciAt (g r) y
        (vec2 (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)) -
        Q r y (vec2 (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)))
  let D : ℝ → ℝ := fun r => ∫ y, d r y ∂(ν r : Measure M)
  have hn (r : ℝ) (hr : r ∈ Ioo a b) (y : M) : 0 ≤ d r y := by
    dsimp only [d]
    exact add_nonneg (mul_nonneg (by norm_num) (normSq0S_nonneg (g r) y 2 _))
      (mul_nonneg (by norm_num) (sub_nonneg.mpr (hQ r hr y _)))
  have he (r : ℝ) (hr : r ∈ Ioo a b) (y : M) :
      laplacian (LeviCivita (g r)) (g r) (G r) y - deriv (fun t => G t y) r = d r y := by
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w r) := by
      rw [← contMDiffOn_univ]
      exact hw.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (s := (univ : Set M)) (fun _ _ => ⟨hr, mem_univ _⟩)
    have h := heat_norm_gradient_evolution isOpen_Ioo hr g (hw.of_le (by simp))
      hs y (Q r y) (hgdot r hr y) (hforward r hr)
    change deriv (fun t => G t y) r -
      laplacian (LeviCivita (g r)) (g r) (G r) y = _ at h
    rw [hessianSec_eq_hessTensorAt] at h
    dsimp only [d]
    linarith
  have hsub (r : ℝ) (hr : r ∈ Ioo a b) (y : M) :
      deriv (fun t => G t y) r - laplacian (LeviCivita (g r)) (g r) (G r) y ≤ 0 := by
    linarith [he r hr y, hn r hr y]
  have heq (r : ℝ) (hr : r ∈ Ioo a b) :
      (∫ y, laplacian (LeviCivita (g r)) (g r) (G r) y - deriv (fun t => G t y) r
        ∂(ν r : Measure M)) = D r :=
    integral_congr_ae (Eventually.of_forall (he r hr))
  have h := adjoint_density_subsolution_dissipation hab g hg k G hk
    (gradSq_joint g isOpen_Ioo hg w hw) hGc hk₀ hheat ν μb hν hleft hright hsub
  refine ⟨fun r hr => integral_nonneg (hn r hr), ?_, ?_⟩
  · exact h.1.congr_uIoo (fun r hr => heq r (by simpa only [uIoo_of_le hab.le] using hr))
  · rw [← intervalIntegral.integral_congr_Ioo_of_le hab.le heq]
    exact h.2

/-- Actual reverse geometric deficit, without initial gradient continuity or Hessian bounds. -/
theorem adjoint_density_reverse_gradient_deficit_intrinsic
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
    let D : ℝ → ℝ := fun r => ∫ y, 2 * normSq0S (g r) y 2
        (hessTensorAt (g r) (w r) y) +
      2 * (metricRicciAt (g r) y
        (vec2 (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)) -
        Q r y (vec2 (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y))) ∂(ν r : Measure M)
    IntervalIntegrable (fun r => (r-a) * D r) volume a b ∧
    2 * (∫ r in a..b, (r-a) * D r) =
      (∫ y, (w a y)^2 ∂(ν a : Measure M)) -
        (∫ y, (w b y)^2 ∂(μb : Measure M)) -
      2 * (b-a) * (∫ y,
        (g b).inner y (gradientFun (g b) (w b) y) (gradientFun (g b) (w b) y)
        ∂(μb : Measure M)) := by
  let G : ℝ → M → ℝ := fun r y =>
    (g r).inner y (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)
  let d : ℝ → M → ℝ := fun r y => 2 * normSq0S (g r) y 2
        (hessTensorAt (g r) (w r) y) +
      2 * (metricRicciAt (g r) y
        (vec2 (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)) -
        Q r y (vec2 (gradientFun (g r) (w r) y) (gradientFun (g r) (w r) y)))
  let D : ℝ → ℝ := fun r => ∫ y, d r y ∂(ν r : Measure M)
  have hn (r : ℝ) (hr : r ∈ Ioo a b) (y : M) : 0 ≤ d r y := by
    dsimp only [d]
    exact add_nonneg (mul_nonneg (by norm_num) (normSq0S_nonneg (g r) y 2 _))
      (mul_nonneg (by norm_num) (sub_nonneg.mpr (hQ r hr y _)))
  have he (r : ℝ) (hr : r ∈ Ioo a b) (y : M) :
      laplacian (LeviCivita (g r)) (g r) (G r) y - deriv (fun t => G t y) r = d r y := by
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w r) := by
      rw [← contMDiffOn_univ]
      exact hw.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (s := (univ : Set M)) (fun _ _ => ⟨hr, mem_univ _⟩)
    have h := heat_norm_gradient_evolution isOpen_Ioo hr g (hw.of_le (by simp))
      hs y (Q r y) (hgdot r hr y) (hforward r hr)
    change deriv (fun t => G t y) r -
      laplacian (LeviCivita (g r)) (g r) (G r) y = _ at h
    rw [hessianSec_eq_hessTensorAt] at h
    dsimp only [d]
    linarith
  have hsub (r : ℝ) (hr : r ∈ Ioo a b) (y : M) :
      deriv (fun t => G t y) r - laplacian (LeviCivita (g r)) (g r) (G r) y ≤ 0 := by
    linarith [he r hr y, hn r hr y]
  have heq (r : ℝ) (hr : r ∈ Ioo a b) :
      (∫ y, laplacian (LeviCivita (g r)) (g r) (G r) y - deriv (fun t => G t y) r
        ∂(ν r : Measure M)) = D r :=
    integral_congr_ae (Eventually.of_forall (he r hr))
  have henergy := adjoint_density_heat_energy hab g hg k w hk hw hwc hk₀ hheat
    ν μb hν hleft hright hforward
  have h := adjoint_density_weighted_dissipation (C := 0) hab g hg k G hk
    (gradSq_joint g isOpen_Ioo hg w hw) hGc hk₀
    (fun r _ y => metric_inner_self_nonneg (g r) y _) hheat ν μb hν hright
    henergy.1 (fun r hr y => by simpa only [zero_mul] using hsub r hr y)
  have heqw : EqOn (fun r => (r-a) * ∫ y,
      laplacian (LeviCivita (g r)) (g r) (G r) y - deriv (fun t => G t y) r
      ∂(ν r : Measure M)) (fun r => (r-a) * D r) (Ioo a b) := by
    intro r hr
    exact congrArg (fun z : ℝ => (r-a) * z) (heq r hr)
  refine ⟨h.2.1.congr_uIoo (fun r hr => heqw (by simpa only [uIoo_of_le hab.le] using hr)), ?_⟩
  rw [← intervalIntegral.integral_congr_Ioo_of_le hab.le heqw, h.2.2]
  dsimp only [G]
  linarith [henergy.2]

end DifferentialGeometry.Analysis.Parabolic
