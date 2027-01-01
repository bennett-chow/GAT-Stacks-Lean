/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualLateCommutatorRows
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualChartTest
import RicciFlow.VolumeDichotomy.ClosedPresentationSmoothBalls

/-! # Original heat commutation for independently prescribed compact chart tests -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal
universe u v w
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
variable {F₀ F₁ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
  [FiniteDimensional ℝ F₀] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [FiniteDimensional ℝ F₁]
  {M₀ : Type v} [TopologicalSpace M₀] [ChartedSpace F₀ M₀]
  [IsManifold 𝓘(ℝ, F₀) ∞ M₀] [T2Space M₀]
  {M₁ : Type w} [TopologicalSpace M₁] [ChartedSpace F₁ M₁]
  [IsManifold 𝓘(ℝ, F₁) ∞ M₁] [T2Space M₁]

/-- The full weak commutation error tends to zero for compact tests on two
prescribed charts. The original closed metrics and kernels determine the
initial bracket, both heat evolutions, and the terminal measure. -/
theorem compact_chart_weighted_laplacian_heat_commutator {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {c d : ℝ} (hcd : c < d) (hd : d < 0)
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, F₀) M₀) (Φ : ℕ → M₀ → N)
    (hΦ : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, F₀) 𝓘(ℝ, E) ∞ (Φ i)) (hin : ∀ i, Injective (Φ i))
    (hmetric₀ : MetricCInfConvergenceOnCompacts
      (fun i => localPullMetric (P.metric i c) (Φ i) (hΦ i)) g₀ g₀)
    (g₁ : SmoothRiemannianMetric 𝓘(ℝ, F₁) M₁) (Θ : ℕ → M₁ → N)
    (hΘ : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, F₁) 𝓘(ℝ, E) ∞ (Θ i)) (hjn : ∀ i, Injective (Θ i))
    (hmetric₁ : MetricCInfConvergenceOnCompacts
      (fun i => localPullMetric (P.metric i d) (Θ i) (hΘ i)) g₁ g₁)
    {φ : M₀ → ℝ} (hφ : ContMDiff 𝓘(ℝ, F₀) 𝓘(ℝ) ∞ φ) (hcompact₀ : HasCompactSupport φ)
    {ψ : M₁ → ℝ} (hψ : ContMDiff 𝓘(ℝ, F₁) 𝓘(ℝ) ∞ ψ) (hcompact₁ : HasCompactSupport ψ) :
    let seed i := (Φ i).extend φ 0
    let terminal i := (Θ i).extend ψ 0
    let u i := kernelEvolution (P.metric i) (P.originalKernel i) c (seed i)
    let f i t := kernelPotential (P.metric i) (P.originalKernel i) t 0 (P.pole i)
    let D i t (v : N → ℝ) (x : N) := (0-t) * (sliceLaplacian (P.metric i) t v x -
      (P.metric i t).inner x (gradientFun (P.metric i t) (f i t) x)
        (gradientFun (P.metric i t) v x))
    let ν i := conjugateKernelMeasure (P.metric i) (P.originalKernel i) 0 (P.pole i) d
    Tendsto (fun i => |(∫ x, D i d (u i d) x * terminal i x ∂ν i) -
      (∫ x, kernelEvolution (P.metric i) (P.originalKernel i) c (D i c (seed i)) d x *
        terminal i x ∂ν i)|) atTop (𝓝 0) := by
  intro seed terminal u f D ν
  obtain ⟨C,hC,hbound⟩ := closedTangent_compact_chart_seed_initial_gradient_bound g₀
    (fun i => P.metric i c) Φ hΦ hin hmetric₀ hφ hcompact₀
  obtain ⟨A,_hA,C₁,_hC₁,hamp,htermbound⟩ := closedTangent_compact_chart_dual_terminal_bounds g₁
    (fun i => P.metric i d) Θ hΘ hjn hmetric₁ hψ hcompact₁
  have hdepth : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  have hdata : ∀ᶠ i in atTop,
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (Function.uncurry (u i)) (Icc c d ×ˢ univ) ∧
      (∀ t ∈ Ioo c d, ∀ x, HasDerivAt (fun r => u i r x)
        (sliceLaplacian (P.metric i) t (u i t) x) t) ∧
      ∀ x, normGradSqFun (P.metric i c) (u i c) x ≤ C := by
    filter_upwards [hbound,hdepth.eventually (eventually_gt_atTop (-c))] with i hi hdepth
    have hqc : -((P.depth i : ℝ)+1) ≤ c := by linarith only [hdepth]
    have hc₀ := hcd.trans hd
    have hK := P.originalKernel_on_slab i
    have hs := hK.smoothInitial c ⟨hqc,hc₀⟩ (seed i) hi.1
    have hsol := hK.solvesContinuousData c ⟨hqc,hc₀⟩ (seed i) hi.1.continuous
    refine ⟨hs.mono (prod_mono (Icc_subset_Icc le_rfl hd.le) Subset.rfl),?_,?_⟩
    · intro t ht x
      exact hsol.equation t ⟨ht.1,ht.2.trans hd⟩ x
    · intro x
      have heq : u i c = seed i := funext fun y =>
        kernelEvolution_self (P.metric i) (P.originalKernel i) c (seed i) y
      rw [heq]
      exact hi.2 x
  have initial i : u i c = seed i :=
    funext fun x => kernelEvolution_self (P.metric i) (P.originalKernel i) c (seed i) x
  have pairing := P.scalar_commutator_heat_comparison_pairing_abs_tendsto_zero hε hgood hcd hd hC
    terminal (htermbound.mono fun _ hi => hi.1) hamp (htermbound.mono fun _ hi => hi.2) u
    (hdata.mono fun _ hi => hi.1) (hdata.mono fun _ hi => hi.2.1) (hdata.mono fun _ hi => hi.2.2)
  change Tendsto (fun i => |(∫ x, D i d (u i d) x * terminal i x ∂ν i) -
    (∫ x, kernelEvolution (P.metric i) (P.originalKernel i) c (D i c (u i c)) d x *
      terminal i x ∂ν i)|) atTop (𝓝 0) at pairing
  simpa only [initial] using pairing

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
