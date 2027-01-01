/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowPhiCoordinate
import RicciFlow.Analysis.Heat.SmoothKernelTimeGradient
import RicciFlow.Analysis.Heat.StaticSemigroupInitial
import DifferentialGeometry.Analysis.Parabolic.Harnack.LiYau

/-!
# Reducing the `Φ`-coordinate regularity contract to initial-time gradient continuity

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
Property (6), static case.

`StaticPhiCoordinateRegularity g` (from `SmoothFlowRicciNonneg`) bundles four properties of the
`Φ`-coordinate evolution `W`:
- smoothness in space;
- the transformed heat equation;
- the time derivative of `|∇W|²`;
- continuity of `|∇W|²` up to the initial time.

This file proves it from the single contract `StaticHeatInitialGradientContinuity g`: for smooth
`f`, the squared gradient norm `|∇U_r|²(x)` of the heat evolution of `Φ ∘ f` is continuous at
the initial time `r = 0`, within `r ≥ 0`. This is parabolic regularity up to `t = 0` for smooth
data. It does not involve `Φ`, curvature or any gradient bound.

Everything else is proved:
- the time-gradient commutation `StaticTimeGradientCommutation g`
  (`staticTimeGradientCommutation`, from `hasDerivAt_normGradSqFun_of_contMDiffOn`);
- continuity of `U` up to `r = 0` (`continuousOn_integral_staticHeatKernel_Icc`);
- continuity of `|∇U|²` at positive times, from joint smoothness and DifferentialGeometry's
  `normGradSqFun_contMDiffWithinAt`;
- smoothness and the transformed equation of `W`;
- the identity `|∇W|² = (r + c) ((Φ⁻¹)'(U))² |∇U|²`.

The consequences are `phiGradientEstimate_staticHeatKernel_of_ricciNonneg` and
`staticMetricFlowOfRicciNonneg'`, which depend only on this contract.
-/
open Set Filter Function MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian (SmoothScalar)
open DifferentialGeometry.Analysis.Parabolic.Harnack (normGradSqFun_contMDiffWithinAt)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

attribute [local instance] borelOf

/-- The time-gradient commutation property for the fixed metric `g`: if `V` is jointly smooth on
`(a, b) × M`, then `r ↦ |∇V_r|²(x)` has derivative `2 ⟨∇V_r, ∇∂_r V_r⟩` at every `r ∈ (a, b)`.
It holds for every metric (`staticTimeGradientCommutation`). -/
def StaticTimeGradientCommutation (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (V : ℝ → M → ℝ) (a b : ℝ),
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => V p.1 p.2) (Ioo a b ×ˢ univ) →
    ∀ r ∈ Ioo a b, ∀ x : M,
      HasDerivAt (fun r' => normGradSqFun (I := I) g (V r') x)
        (2 * mvfderiv I (fun y => deriv (fun r' => V r' y) r) x
          (gradFun (I := I) g (V r) x)) r

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
/-- **The time-gradient commutation holds** for every metric on a boundaryless manifold. -/
theorem staticTimeGradientCommutation (g : SmoothRiemannianMetric I M) :
    StaticTimeGradientCommutation g :=
  fun _ _ _ hV _ hr x => hasDerivAt_normGradSqFun_of_contMDiffOn g hV hr x

/-- **Contract (parabolic regularity at the initial time, unproved).** For smooth `f`, the
squared gradient norm `|∇U_r|²(x)` of the static heat evolution `U` of `Φ ∘ f` is continuous at
every initial point `(0, x₀)`, within `r ≥ 0`. -/
def StaticHeatInitialGradientContinuity (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (s : ℝ) (f : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ f → ∀ x₀ : M,
    ContinuousWithinAt
      (fun p : ℝ × M => normGradSqFun (I := I) g (staticPhiEvolution g s f p.1) p.2)
      (Ici 0 ×ˢ univ) (0, x₀)

/-- At time `0` the `Φ`-evolution of smooth data is smooth. -/
theorem contMDiff_staticPhiEvolution_zero (g : SmoothRiemannianMetric I M) (s : ℝ)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (staticPhiEvolution g s f 0) := by
  have heq : staticPhiEvolution g s f 0 = fun x => gaussianProfile (f x) :=
    funext (staticPhiEvolution_zero g s f)
  rw [heq]
  exact contDiff_gaussianProfile.comp_contMDiff hf

/-- The static `Φ`-evolution of smooth data is continuous up to the initial time. -/
theorem continuousOn_staticPhiEvolution_Icc (g : SmoothRiemannianMetric I M) (s : ℝ)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (T : ℝ) :
    ContinuousOn (fun p : ℝ × M => staticPhiEvolution g s f p.1 p.2) (Icc 0 T ×ˢ univ) :=
  continuousOn_integral_staticHeatKernel_Icc g s
    (⟨fun x => gaussianProfile (f x), contDiff_gaussianProfile.comp_contMDiff hf⟩ :
      SmoothScalar g) T

/-- The squared gradient norm of the `Φ`-evolution is continuous on `[0, T] × M`, given
continuity at the initial time. -/
theorem continuousOn_normGradSqFun_staticPhiEvolution (g : SmoothRiemannianMetric I M)
    (hK : StaticHeatInitialGradientContinuity g) (s : ℝ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (T : ℝ) :
    ContinuousOn (fun p : ℝ × M => normGradSqFun (I := I) g (staticPhiEvolution g s f p.1) p.2)
      (Icc 0 T ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  rcases ht.1.eq_or_lt with h0 | hpos
  · obtain rfl : t = 0 := h0.symm
    exact (hK s f hf x).mono (prod_mono (fun r hr => hr.1) subset_rfl)
  · have hsm := normGradSqFun_contMDiffWithinAt (Ioi 0) g (staticPhiEvolution g s f)
      (contMDiffOn_staticPhiEvolution_joint g s hf.continuous) hpos x
    exact (hsm.continuousWithinAt.continuousAt
      (prod_mem_nhds (Ioi_mem_nhds hpos) univ_mem)).continuousWithinAt

variable [ConnectedSpace M]

/-- **The `Φ`-coordinate regularity contract from initial-time gradient continuity.** -/
theorem staticPhiCoordinateRegularity_of_initialGradientContinuity
    (g : SmoothRiemannianMetric I M) (hK : StaticHeatInitialGradientContinuity g) :
    StaticPhiCoordinateRegularity g := by
  intro s f hf c hc T' hT'
  have hfc : Continuous f := hf.continuous
  have hW : ∀ r ∈ Ioo 0 T', ContMDiff I 𝓘(ℝ, ℝ) ∞ (staticPhiCoordinate g s f c r) :=
    fun r hr => contMDiff_const.mul (contMDiff_quantile_staticPhiEvolution g s hfc hr.1)
  refine ⟨fun r y => deriv (fun r' => staticPhiCoordinate g s f c r' y) r, hW, ?_, ?_, ?_⟩
  · intro r hr x
    exact deriv_staticPhiCoordinate g s hfc hc hr.1 (hW r hr) x
  · intro r hr x
    exact staticTimeGradientCommutation g (staticPhiCoordinate g s f c) 0 (T' + 1)
      ((contMDiffOn_staticPhiCoordinate_joint g s hfc hc).mono
        (prod_mono Ioo_subset_Ioi_self subset_rfl)) r ⟨hr.1, by linarith [hr.2]⟩ x
  · have hUc := continuousOn_staticPhiEvolution_Icc g s hf T'
    have hNc := continuousOn_normGradSqFun_staticPhiEvolution g hK s hf T'
    have hmem (p : ℝ × M) : staticPhiEvolution g s f p.1 p.2 ∈ Ioo (0 : ℝ) 1 :=
      staticPhiEvolution_mem_Ioo g s hfc p.1 p.2
    have hform : ∀ p ∈ Icc 0 T' ×ˢ (univ : Set M),
        (p.1 + c) * quantileSlope (gaussianQuantileReal (staticPhiEvolution g s f p.1 p.2)) ^ 2 *
          normGradSqFun (I := I) g (staticPhiEvolution g s f p.1) p.2 =
        normGradSqFun (I := I) g (staticPhiCoordinate g s f c p.1) p.2 := by
      intro p hp
      have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (staticPhiEvolution g s f p.1) := by
        rcases hp.1.1.eq_or_lt with h0 | hpos
        · rw [← h0]
          exact contMDiff_staticPhiEvolution_zero g s hf
        · exact contMDiff_staticPhiEvolution g s hfc hpos
      have hWfun : staticPhiCoordinate g s f c p.1 = fun y =>
          Real.sqrt (p.1 + c) * gaussianQuantileReal (staticPhiEvolution g s f p.1 y) := rfl
      rw [hWfun, normGradSqFun_const_mul_quantile g _ ((hsm p.2).mdifferentiableAt (by simp))
        (hmem p), Real.sq_sqrt (by linarith [hp.1.1])]
    refine ContinuousOn.congr ?_ fun p hp => (hform p hp).symm
    have hq : ContinuousOn
        (fun p : ℝ × M => gaussianQuantileReal (staticPhiEvolution g s f p.1 p.2))
        (Icc 0 T' ×ˢ univ) :=
      continuousOn_gaussianQuantileReal.comp hUc fun p _ => hmem p
    exact ((continuous_fst.add continuous_const).continuousOn.mul
      ((contDiff_quantileSlope.continuous.comp_continuousOn hq).pow 2)).mul hNc

/-- **The static `Φ`-gradient estimate for `Ric ≥ 0`, up to initial-time gradient
continuity.** -/
theorem phiGradientEstimate_staticHeatKernel_of_ricciNonneg (g : SmoothRiemannianMetric I M)
    (hg : RicciNonneg g) (hK : StaticHeatInitialGradientContinuity g) (J : Set ℝ) :
    PhiGradientEstimate (fun _ => g) (staticHeatKernel g) J :=
  phiGradientEstimate_staticHeatKernel g hg
    (staticPhiCoordinateRegularity_of_initialGradientContinuity g hK)
    (staticPhiQuantileRegularity g) J

/-- **The static metric flow for `Ric ≥ 0`, up to initial-time gradient continuity.** -/
def staticMetricFlowOfRicciNonneg' (g : SmoothRiemannianMetric I M) (hg : RicciNonneg g)
    (hK : StaticHeatInitialGradientContinuity g) (J : Set ℝ) : MetricFlow.{u} J :=
  staticMetricFlowOfRicciNonneg g hg
    (staticPhiCoordinateRegularity_of_initialGradientContinuity g hK)
    (staticPhiQuantileRegularity g) J

/-- The kernels of `staticMetricFlowOfRicciNonneg'` are the static conjugate heat-kernel
measures. -/
theorem staticMetricFlowOfRicciNonneg'_kernel (g : SmoothRiemannianMetric I M)
    (hg : RicciNonneg g) (hK : StaticHeatInitialGradientContinuity g) (J : Set ℝ) (s t : J)
    (hst : s ≤ t) :
    (staticMetricFlowOfRicciNonneg' g hg hK J).kernel s t hst = staticHeatKernel g s t :=
  rfl

end Bamler.SmoothFlow

end
