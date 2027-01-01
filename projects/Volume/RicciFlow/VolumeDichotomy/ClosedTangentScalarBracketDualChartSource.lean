/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualLateSource
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualChartTest
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketChartHeatTest

/-! # The actual compact-chart source tested by its literal terminal dual

Both endpoint seeds are transported by their prescribed comparison maps.
The actual original kernel supplies the forward heat test and its terminal
adjoint dual. Every amplitude, derivative and integrability input is derived.
-/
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

/-- The original scalar source paired against the true terminal dual tends
to zero for every pair of smooth compact chart seeds. All test caps,
closed-band regularity and source integrability are produced from the
literal comparisons and original kernel, with no derivative budget input. -/
theorem compact_chart_doob_dual_scalar_source_abs_tendsto_zero {ε : ℕ → ℝ}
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
    let K i := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    let u i := kernelEvolution (P.metric i) (K i) c ((Φ i).extend φ 0)
    let v i := closedTangentDoobDualTest (P.metric i) (K i) 0 (P.pole i) d ((Θ i).extend ψ 0)
    let w i t x := perelmanDifferentialBracket (P.metric i t) (0-t)
      (kernelPotential (P.metric i) (K i) t 0 (P.pole i)) x
    let ν i t := conjugateKernelMeasure (P.metric i) (K i) 0 (P.pole i) t
    let e i t x := P.unitNashAnchor i-w i t x
    let R i t := ∫ x, v i t x*(P.metric i t).inner x (gradientFun (P.metric i t) (e i t) x)
      (gradientFun (P.metric i t) (u i t) x) ∂ν i t
    (∀ᶠ i in atTop, IntervalIntegrable (R i) volume c d) ∧
      Tendsto (fun i => |∫ t in c..d, R i t|) atTop (𝓝 0) := by
  intro K u v w ν e R
  let seed i := (Φ i).extend φ 0
  let terminal i := (Θ i).extend ψ 0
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
    let q := -((P.depth i : ℝ)+1)
    have hq : q < 0 := by dsimp only [q]; linarith [Nat.cast_nonneg (α := ℝ) (P.depth i)]
    have hqc : q ≤ c := by dsimp only [q]; linarith only [hdepth]
    have hc₀ := hcd.trans hd
    have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric i)
      ordConnected_Icc (P.ricciFlow i).locallySmooth q (left_mem_Icc.mpr hq.le) 0
      (right_mem_Icc.mpr hq.le) hq.le
    have hs := hK.smoothInitial c ⟨hqc,hc₀⟩ (seed i) hi.1
    have hsol := hK.solvesContinuousData c ⟨hqc,hc₀⟩ (seed i) hi.1.continuous
    refine ⟨hs.mono (prod_mono (Icc_subset_Icc le_rfl hd.le) Subset.rfl),?_,?_⟩
    · intro t ht x
      exact hsol.equation t ⟨ht.1,ht.2.trans hd⟩ x
    · intro x
      have heq : u i c = seed i := funext fun y =>
        kernelEvolution_self (P.metric i) (K i) c (seed i) y
      rw [heq]
      exact hi.2 x
  exact P.scalar_source_doob_dual_pairing_abs_tendsto_zero hε hgood hcd hd hC terminal
    (htermbound.mono fun _ h => h.1) hamp (htermbound.mono fun _ h => h.2) u
    (hdata.mono fun _ h => h.1) (hdata.mono fun _ h => h.2.1) (hdata.mono fun _ h => h.2.2)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
