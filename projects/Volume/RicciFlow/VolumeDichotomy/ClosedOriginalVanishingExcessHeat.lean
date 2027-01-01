/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalTwoPoleHeat
import RicciFlow.VolumeDichotomy.ClosedHeatArbitraryGradientThreshold

/-! # Moving gradient thresholds and distances on the original closed rows -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Fix the terminal window, spatial buffer and minimum heat radius. Every
late original row compares the heat integrals at two physical poles, for all
smooth earlier seeds. The error uses the ordinary earlier gradient excess. -/
theorem eventually_original_two_pole_heat_at_positive_threshold (hdim : Module.finrank ℝ E = 4)
    (A R : ℝ≥0) (hA : 1 ≤ A) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      ∀ (x : (P.poleRows (some k)).flow.SpaceTime) (_ : (x.time : ℝ) < h)
        (hp : h - (A ^ 2 : ℝ≥0) ∈ (P.poleRows (some k)).times),
        x ∈ (P.poleRows (some k)).flow.parabolicBall (P.terminalRow k) A hp →
        ∀ (r : ℝ≥0), r < R → ∀ y : N, riemannianEDistOf (P.metric k x.time) x.point.val y ≤ r →
        ∀ ρ ∈ Icc α (((R + A : ℝ≥0) : ℝ) / 2), ∀ L₀ : ℝ, 0 < L₀ →
        ∀ φ : N → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ →
          let s := (x.time : ℝ) - ρ ^ 2
          let μ (p : N) := conjugateKernelMeasure (P.metric k) (P.originalKernel k) x.time p s
          let D := ∫ w, max (Real.sqrt (normGradSqFun (P.metric k s) φ w) - L₀) 0
            ∂sliceVolume (P.metric k) s
          |(∫ z, φ z ∂μ x.point.val) - ∫ z, φ z ∂μ y| ≤ (L₀ + C * D) * r := by
  obtain ⟨C,hC,late⟩ := P.eventually_original_two_pole_heat_difference hdim A R hA hα
  refine ⟨C,hC,?_⟩
  filter_upwards [late] with k row
  intro x past hp win r buf y dist ρ age L₀ positive φ smooth s μ D
  exact closedHeat_two_pole_bound_at_positive_threshold (P.metric k s) (μ x.point.val) (μ y)
    (sliceVolume (P.metric k) s) C r (row x past hp win r buf y dist ρ age) positive φ smooth

/-- For a sequence of actual pole pairs and smooth tests on the same original rows,
vanishing ordinary gradient excess gives the limiting Lipschitz bound. The distances,
thresholds and positive lags may all vary with the row. -/
theorem original_two_pole_heat_bound_of_vanishing_excess (dim : Module.finrank ℝ E = 4)
    (A R : ℝ≥0) (hA : 1 ≤ A) {α : ℝ} (hα : 0 < α)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (x : ∀ i, (P.poleRows (some (σ i))).flow.SpaceTime)
    (y : ℕ → N) (ρ threshold : ℕ → ℝ) (r : ℕ → ℝ≥0) (φ : ℕ → N → ℝ)
    (geometry : ∀ᶠ i in atTop, ((x i).time : ℝ) < h ∧
      (∃ hp : h - (A ^ 2 : ℝ≥0) ∈ (P.poleRows (some (σ i))).times,
        x i ∈ (P.poleRows (some (σ i))).flow.parabolicBall (P.terminalRow (σ i)) A hp) ∧
      r i < R ∧ riemannianEDistOf (P.metric (σ i) (x i).time) (x i).point.val (y i) ≤ r i ∧
      ρ i ∈ Icc α (((R + A : ℝ≥0) : ℝ) / 2) ∧ 0 < threshold i ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (φ i))
    {L₀ d a b : ℝ} (slope : Tendsto threshold atTop (𝓝 L₀))
    (dist : Tendsto (fun i => (r i : ℝ)) atTop (𝓝 d)) :
    let s i := ((x i).time : ℝ) - (ρ i)^2
    let heat (i : ℕ) (p : N) := ∫ z, φ i z ∂conjugateKernelMeasure (P.metric (σ i))
      (P.originalKernel (σ i)) (x i).time p (s i)
    let excess i := ∫ z, max (Real.sqrt (normGradSqFun (P.metric (σ i) (s i)) (φ i) z) -
      threshold i) 0 ∂sliceVolume (P.metric (σ i)) (s i)
    Tendsto (fun i => heat i (x i).point.val) atTop (𝓝 a) →
    Tendsto (fun i => heat i (y i)) atTop (𝓝 b) →
    Tendsto excess atTop (𝓝 0) → |a - b| ≤ L₀ * d := by
  intro s heat excess left right small
  obtain ⟨C,_,late⟩ := P.eventually_original_two_pole_heat_at_positive_threshold dim A R hA hα
  have limit := (slope.add (small.const_mul C)).mul dist
  rw [mul_zero,add_zero] at limit
  apply le_of_tendsto_of_tendsto (left.sub right).abs limit
  filter_upwards [hσ.tendsto_atTop.eventually late,geometry] with i row hi
  obtain ⟨past,⟨hp,win⟩,buf,near,age,pos,sm⟩ := hi
  exact row (x i) past hp win (r i) buf (y i) near (ρ i) age (threshold i) pos (φ i) sm

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
