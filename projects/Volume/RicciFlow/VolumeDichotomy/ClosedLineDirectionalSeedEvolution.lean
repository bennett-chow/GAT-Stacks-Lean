/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineDirectionalCompactSeed
import RicciFlow.VolumeDichotomy.ClosedLineMovingPoleCompactSeed
import RicciFlow.VolumeDichotomy.ClosedLineLaterDirectionalPairing
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Moving-pole heat evolution of the actual earlier directional derivative -/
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
/-- The closed-row heat evolution of the derivative of the extended seed tends to the
earlier-slice integral of the derivative in the limiting signed coordinate. -/
theorem closedLine_moving_pole_directional_seed
    (G : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (K : ℕ → KernelFunction N)
    (s : ℝ) (t : ℕ → ℝ) (x : ℕ → N) (hst : ∀ᶠ i in atTop, s < t i)
    (e : ℕ → M → N) (he : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e i))
    (hi : ∀ i, Injective (e i)) (g : SmoothRiemannianMetric (𝓡 d) M)
    (hg : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (G i s) (e i) (he i)) g g)
    (Y : ℕ → N → ℝ) (u a k : M → ℝ) (hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (Y i))
    (hu : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ u) (ha : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ a) (hC : HasCompactSupport a)
    (hjets : ∀ p : M, MapCInfConvergenceOnCompacts (extChartAt (𝓡 d) p).target
      (fun i => scalarOnE (I := 𝓡 d) p (Y i ∘ e i)) (scalarOnE (I := 𝓡 d) p u))
    (hk : ∀ᶠ i in atTop, Continuous (fun y => K i (x i) (t i) (e i y) s))
    (hkc : TendstoLocallyUniformly (fun i y => K i (x i) (t i) (e i y) s) k atTop) :
    let D i (z : N) := (G i s).inner z (gradientFun (G i s) (Y i) z)
      (gradientFun (G i s) ((e i).extend a 0) z)
    Tendsto (fun i => kernelEvolution (G i) (K i) s (D i) (t i) (x i)) atTop
      (𝓝 (∫ y in tsupport a, k y * g.inner y (gradientFun g u y) (gradientFun g a y)
        ∂riemannianVolumeMeasure (𝓡 d) M g)) := by
  intro D
  let m i := localPullMetric (G i s) (e i) (he i)
  let v i := Y i ∘ e i
  let f i (z : M) := (m i).inner z (gradientFun (m i) (v i) z) (gradientFun (m i) a z)
  let b (z : M) := g.inner z (gradientFun g u z) (gradientFun g a z)
  have hv i : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (v i) := (hY i).comp (he i).contMDiff
  have hf i : Continuous (f i) := (contMDiff_g_inner_of_smooth_sections (m i)
    ⟨_, gradientFun_smooth (m i) (hv i)⟩ ⟨_, gradientFun_smooth (m i) ha⟩).continuous
  have hlocal : TendstoLocallyUniformly f b atTop := by
    apply closedLine_locally_uniform_of_slice_jets (d := d) f b
    intro p
    exact closedLine_smooth_directional_pairing_on_slice m g g hg p
      ![v, fun _ => a] ![u, a] (by intro j i; fin_cases j <;> first | exact hv i | exact ha)
      (by intro j; fin_cases j <;> first | exact hu | exact ha) (by
        intro j
        fin_cases j
        · exact hjets p
        · exact mapCInfConvergence_const _)
  have hext i := closedLine_directional_derivative_of_extended_compact_seed (G i s)
    (e i) (he i) (hi i) (Y i) (hY i) a ha hC
  have H := closedLine_moving_pole_compact_seed G K s t x hst e he hi g hg f b k
    (Eventually.of_forall hf) hlocal hk hkc hC (Eventually.of_forall fun i => (hext i).2)
  exact H.congr (fun i => congrArg (fun F => kernelEvolution (G i) (K i) s F (t i) (x i))
    (hext i).1.symm)

end RicciFlow.VolumeDichotomy
