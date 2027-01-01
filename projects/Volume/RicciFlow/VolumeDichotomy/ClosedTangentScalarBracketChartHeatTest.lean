/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketLateSource
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketInitialChartTest
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityEnergy

/-! # Vanishing scalar-source pairing for the actual compact chart heat test -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.SmoothFlow
open Function DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type v} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M]

/-- The literal original-kernel evolution of a compact prescribed chart seed
has vanishing signed scalar-source gradient pairing. Its initial C1 size,
closed-band joint smoothness, heat equation and integrability are all derived.
The original chart embeddings and source metrics are retained exactly. -/
theorem compact_chart_heat_test_scalar_source_abs_tendsto_zero {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {c d : ℝ} (hcd : c < d) (hd : d < 0)
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) M) (Φ : ℕ → M → N)
    (hΦ : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (Φ i))
    (hin : ∀ i, Injective (Φ i))
    (hmetric : MetricCInfConvergenceOnCompacts
      (fun i => localPullMetric (P.metric i c) (Φ i) (hΦ i)) g g)
    {ψ : M → ℝ} (hψ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ψ) (hcompact : HasCompactSupport ψ) :
    let K i := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    let u i := kernelEvolution (P.metric i) (K i) c ((Φ i).extend ψ 0)
    let w i t x := perelmanDifferentialBracket (P.metric i t) (0-t)
      (kernelPotential (P.metric i) (K i) t 0 (P.pole i)) x
    let ν i t := conjugateKernelMeasure (P.metric i) (K i) 0 (P.pole i) t
    let e i t x := P.unitNashAnchor i-w i t x
    let R i t := ∫ x, (P.metric i t).inner x (gradientFun (P.metric i t) (e i t) x)
      (gradientFun (P.metric i t) (u i t) x) ∂ν i t
    (∀ᶠ i in atTop, IntervalIntegrable (R i) volume c d) ∧
      Tendsto (fun i => |∫ t in c..d, R i t|) atTop (𝓝 0) := by
  intro K u w ν e R
  let seed i := (Φ i).extend ψ 0
  obtain ⟨C,hC,hbound⟩ := closedTangent_compact_chart_seed_initial_gradient_bound g
    (fun i => P.metric i c) Φ hΦ hin hmetric hψ hcompact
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
    have hc0 := hcd.trans hd
    have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric i)
      ordConnected_Icc (P.ricciFlow i).locallySmooth q (left_mem_Icc.mpr hq.le) 0
      (right_mem_Icc.mpr hq.le) hq.le
    have hs := hK.smoothInitial c ⟨hqc,hc0⟩ (seed i) hi.1
    have hsol := hK.solvesContinuousData c ⟨hqc,hc0⟩ (seed i) hi.1.continuous
    refine ⟨hs.mono (prod_mono (Icc_subset_Icc le_rfl hd.le) Subset.rfl),?_,?_⟩
    · intro t ht x
      exact hsol.equation t ⟨ht.1,ht.2.trans hd⟩ x
    · intro x
      have heq : u i c = seed i := by
        funext y
        exact kernelEvolution_self (P.metric i) (K i) c (seed i) y
      rw [heq]
      exact hi.2 x
  exact P.scalar_source_gradient_pairing_abs_tendsto_zero hε hgood hcd hd hC u
    (hdata.mono fun _ h => h.1) (hdata.mono fun _ h => h.2.1) (hdata.mono fun _ h => h.2.2)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
