/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineSignedTestIntegral

/-! # Moving-pole heat evolution of compact tests on the prescribed charts -/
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

/-- An ordinary heat evolution, evaluated at moving later poles, converges to
the integral of the limiting kernel against the signed earlier test. The source
tests may vary on one fixed compact support, as do the directional derivatives
of a test in the Gaussian commutator. -/
theorem closedLine_moving_pole_compact_seed
    (G : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (K : ℕ → KernelFunction N)
    (s : ℝ) (t : ℕ → ℝ) (x : ℕ → N) (hst : ∀ᶠ i in atTop, s < t i)
    (e : ℕ → M → N) (he : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e i))
    (hi : ∀ i, Injective (e i)) (g : SmoothRiemannianMetric (𝓡 d) M)
    (hg : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (G i s) (e i) (he i)) g g)
    (ψ : ℕ → M → ℝ) (v k : M → ℝ) (hψ : ∀ᶠ i in atTop, Continuous (ψ i))
    (hψc : TendstoLocallyUniformly ψ v atTop)
    (hk : ∀ᶠ i in atTop, Continuous (fun y => K i (x i) (t i) (e i y) s))
    (hkc : TendstoLocallyUniformly (fun i y => K i (x i) (t i) (e i y) s) k atTop)
    {C : Set M} (hC : IsCompact C) (hsupp : ∀ᶠ i in atTop, ∀ y ∉ C, ψ i y = 0) :
    Tendsto (fun i => kernelEvolution (G i) (K i) s ((e i).extend (ψ i) 0) (t i) (x i))
      atTop (𝓝 (∫ y in C, k y * v y ∂riemannianVolumeMeasure (𝓡 d) M g)) := by
  classical
  let m i := localPullMetric (G i s) (e i) (he i)
  let k' i y := K i (x i) (t i) (e i y) s
  have H := closedLine_signed_chart_integral_tendsto m g (fun D hD => hg D hD 0)
    (fun i y => k' i y * ψ i y) (fun y => k y * v y)
    ((hk.and hψ).mono fun _ h => h.1.mul h.2)
    (hkc.mul₀ hψc (hkc.continuous hk.frequently) (hψc.continuous hψ.frequently)) hC
  apply H.congr'
  filter_upwards [hst, hsupp] with i ht hs
  let f := (e i).extend (ψ i) 0
  let F (y : N) := K i (x i) (t i) y s * f y
  have hopen : _root_.Topology.IsOpenEmbedding (e i) :=
    .of_continuous_injective_isOpenMap (he i).contMDiff.continuous (hi i) (he i).isOpenMap
  have hmap := riemannianVolumeMeasure_map_restrict_of_injective_local_isometry (m i) (G i s)
    (e i) (he i) (hi i) (fun y v w => localPullMetric_inner (G i s) (e i) (he i) y v w) C
  have hfull := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := riemannianVolumeMeasure 𝓘(ℝ, E) N (G i s)) (s := e i '' C) (f := F) (by
      intro y hy
      by_cases hr : y ∈ range (e i)
      · obtain ⟨z,rfl⟩ := hr
        rw [show F (e i z) = K i (x i) (t i) (e i z) s * ψ i z by
          simp only [F, f, (hi i).extend_apply], hs z (fun hz => hy ⟨z,hz,rfl⟩), mul_zero]
      · simp only [F, f, extend_apply' _ _ _ hr, Pi.zero_apply, mul_zero])
  rw [← hmap, hopen.measurableEmbedding.integral_map] at hfull
  simpa only [kernelEvolution, ite_eq_right ht.ne', F, f, (hi i).extend_apply, k', sliceVolume]
    using hfull

end RicciFlow.VolumeDichotomy
