/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineDirectionalSeedChartFamily
import RicciFlow.VolumeDichotomy.ClosedLineMovingPoleCompactSeed

/-! # Moving-pole heat integrals of the absolute signed-direction derivative -/
noncomputable section
open Set Filter Function MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

set_option maxHeartbeats 650000 in
-- The two signed gradients and the varying pullback metrics share a dependent chart domain.
/-- The closed-row heat evolution of the absolute derivative of the extended seed tends to the
earlier-slice integral of the absolute derivative in the limiting signed coordinate. -/
theorem closedLine_moving_pole_absolute_directional_seed
    (G : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (K : ℕ → KernelFunction N)
    (s : ℝ) (t : ℕ → ℝ) (x : ℕ → N) (hst : ∀ᶠ i in atTop, s < t i)
    (e : ℕ → M → N) (he : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e i))
    (hi : ∀ i, Injective (e i)) (g : SmoothRiemannianMetric (𝓡 d) M)
    (hg : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (G i s) (e i) (he i)) g g)
    (Y : ℕ → N → ℝ) (u a k : M → ℝ) (hY : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (Y i))
    (hu : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ u) (ha : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ a) (hC : HasCompactSupport a)
    (hjets : ∀ p : M, MapCInfConvergenceOnCompacts (extChartAt (𝓡 d) p).target
      (fun i => scalarOnE (I := 𝓡 d) p (Y i ∘ e i)) (scalarOnE (I := 𝓡 d) p u))
    (hk : ∀ᶠ i in atTop, Continuous (fun y => K i (x i) (t i) (e i y) s))
    (hkc : TendstoLocallyUniformly (fun i y => K i (x i) (t i) (e i y) s) k atTop) :
    let D i (z : N) := (G i s).inner z (gradientFun (G i s) (Y i) z)
      (gradientFun (G i s) ((e i).extend a 0) z)
    Tendsto (fun i => kernelEvolution (G i) (K i) s (fun z => |D i z|) (t i) (x i)) atTop
      (𝓝 (∫ y in tsupport a, k y * |g.inner y (gradientFun g u y) (gradientFun g a y)|
        ∂riemannianVolumeMeasure (𝓡 d) M g)) := by
  intro D
  obtain ⟨data,cv⟩ := closedLine_directional_seed_chart_family (fun i => G i s) g e he hi hg
    Y u a hY hu ha hC hjets
  have H := closedLine_moving_pole_compact_seed G K s t x hst e he hi g hg
    (fun i z => |D i (e i z)|) (fun z => |g.inner z (gradientFun g u z) (gradientFun g a z)|) k
    (data.mono fun _ row => row.1.continuous.abs)
    (Real.uniformContinuous_abs.comp_tendstoLocallyUniformly cv) hk hkc hC
    (data.mono fun i row y hy => by rw [show D i (e i y) = 0 from row.2.2 y hy,abs_zero])
  apply H.congr'
  filter_upwards [data] with i row
  apply congrArg (fun v => kernelEvolution (G i) (K i) s v (t i) (x i))
  funext z
  by_cases hz : z ∈ range (e i)
  · obtain ⟨w,rfl⟩ := hz
    exact (hi i).extend_apply _ _ _
  · have val := congrFun row.2.1 z
    change (e i).extend (D i ∘ e i) 0 z = D i z at val
    simp only [extend_apply' _ (0 : N → ℝ) _ hz,Pi.zero_apply] at val ⊢
    rw [← val,abs_zero]

end RicciFlow.VolumeDichotomy
