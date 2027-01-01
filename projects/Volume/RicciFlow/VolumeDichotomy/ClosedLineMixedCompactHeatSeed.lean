/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineMovingPoleCompactSeed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Native mixed compact tests for a moving physical pole -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- A compact seed times a bounded uniformly continuous height observable passes through the
actual moving-pole kernels on the prescribed earlier embeddings. Both the density and the
height are evaluated along those embeddings. -/
theorem closedLine_moving_pole_mixed_compact_seed
    (G : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (K : ℕ → KernelFunction N)
    (s : ℝ) (t : ℕ → ℝ) (x : ℕ → N) (hst : ∀ᶠ i in atTop, s < t i)
    (e : ℕ → M → N) (he : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e i))
    (hi : ∀ i, Injective (e i)) (g : SmoothRiemannianMetric (𝓡 d) M)
    (hg : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (G i s) (e i) (he i)) g g)
    (a : M → ℝ) (ha : Continuous a) (hc : HasCompactSupport a)
    (Y : ℕ → N → ℝ) (u k : M → ℝ) (χ : ℝ → ℝ) (hχ : UniformContinuous χ)
    (hY : ∀ᶠ i in atTop, Continuous (Y i ∘ e i))
    (hu : TendstoLocallyUniformly (fun i => Y i ∘ e i) u atTop)
    (hk : ∀ᶠ i in atTop, Continuous (fun y => K i (x i) (t i) (e i y) s))
    (hkc : TendstoLocallyUniformly (fun i y => K i (x i) (t i) (e i y) s) k atTop) :
    Tendsto (fun i => kernelEvolution (G i) (K i) s
      (fun z => (e i).extend a 0 z * χ (Y i z)) (t i) (x i)) atTop
      (𝓝 (∫ y in tsupport a, k y * (a y * χ (u y)) ∂riemannianVolumeMeasure (𝓡 d) M g)) := by
  have fixed : TendstoLocallyUniformly (fun _ : ℕ => a) a atTop := fun U hU _ =>
    ⟨univ,univ_mem,.of_forall fun _ _ _ => refl_mem_uniformity hU⟩
  have obs := hχ.comp_tendstoLocallyUniformly hu
  have cv := fixed.mul₀ obs ha (hχ.continuous.comp (hu.continuous hY.frequently))
  have htest := closedLine_moving_pole_compact_seed G K s t x hst e he hi g hg
    (fun i y => a y * χ (Y i (e i y))) (fun y => a y * χ (u y)) k
    (hY.mono fun _ hy => ha.mul (hχ.continuous.comp hy)) cv hk hkc hc
    (.of_forall fun i y hy => by rw [image_eq_zero_of_notMem_tsupport hy,zero_mul])
  apply htest.congr
  intro i
  apply congrArg (fun v => kernelEvolution (G i) (K i) s v (t i) (x i))
  funext z
  by_cases hz : z ∈ range (e i)
  · obtain ⟨w,rfl⟩ := hz
    rw [(hi i).extend_apply,(hi i).extend_apply]
  · simp only [extend_apply' _ _ _ hz,Pi.zero_apply,zero_mul]

end RicciFlow.VolumeDichotomy
