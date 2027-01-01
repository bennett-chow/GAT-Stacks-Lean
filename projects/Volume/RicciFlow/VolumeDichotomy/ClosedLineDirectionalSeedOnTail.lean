/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineDirectionalSeedEvolution

/-! # Evolution of a signed directional test on sufficiently late rows -/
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

/-- Eventual smoothness of the original signed coordinate suffices for the
moving-pole integral of its directional derivative of a compact test. -/
theorem closedLine_moving_pole_directional_seed_of_eventually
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
    Tendsto (fun i => kernelEvolution (G i) (K i) s (D i) (t i) (x i)) atTop
      (𝓝 (∫ y in tsupport a, k y * g.inner y (gradientFun g u y) (gradientFun g a y)
        ∂riemannianVolumeMeasure (𝓡 d) M g)) := by
  classical
  intro D
  let Y' (i : ℕ) := if ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (Y i) then Y i else 0
  have heq : ∀ᶠ i in atTop, Y' i = Y i := hY.mono fun _ h => ite_eq_left h
  have hY' i : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (Y' i) := by
    by_cases h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (Y i)
    · simpa only [Y', ite_eq_left h] using h
    · simpa only [Y', ite_eq_right h, Pi.zero_def] using
        (contMDiff_const : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (fun _ : N => (0 : ℝ)))
  have hu' := closedLine_moving_pole_directional_seed G K s t x hst e he hi g hg Y' u a k
    hY' hu ha hC (fun p => (hjets p).congr_eventually (isOpen_extChartAt_target p)
      (heq.mono fun i h _ _ => by rw [h]) (fun _ _ => rfl)) hk hkc
  apply hu'.congr'
  filter_upwards [heq] with i h
  simp only [D, h]

end RicciFlow.VolumeDichotomy
