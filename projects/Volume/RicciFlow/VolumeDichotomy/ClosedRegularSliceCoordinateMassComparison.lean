/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.LimitIdentities
import DifferentialGeometry.Geometry.Coordinates.Fields.Scalar
import Mathlib.Topology.Sequences
import Mathlib.Geometry.Manifold.Instances.Real

/-! # Uniform recovery of the limiting slice position on a physical compact core -/
noncomputable section
open Set Filter Function DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- At a moving point the actual Euclidean comparison converges in all coordinates.
The test uses any further extraction from the same rows. -/
theorem closedChart_euclidean_observations_at_moving_points
    {d m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] (u : ℕ → M → EuclideanSpace ℝ (Fin m))
    (f : Fin m → M → ℝ) (sf : ∀ j, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (f j)) (p : M)
    (jets : ∀ j, MapCInfConvergenceOnCompacts (extChartAt (𝓡 d) p).target
      (fun i => scalarOnE (I := 𝓡 d) p (fun y => u i y j)) (scalarOnE (I := 𝓡 d) p (f j)))
    (k : ℕ → ℕ) (hk : StrictMono k) (x : ℕ → M) (hx : Tendsto x atTop (𝓝 p)) :
    Tendsto (fun i => u (k i) (x i)) atTop (𝓝 (WithLp.toLp 2 (fun j => f j p))) := by
  let c := extChartAt (𝓡 d) p
  let B := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm
  have hp : p ∈ c.source := mem_extChartAt_source p
  apply B.continuous.continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro j
  have cx := (continuousAt_extChartAt (I := 𝓡 d) p).tendsto.comp hx
  have conv := ((jets j).comp_subseq hk).tendsto_comp (isOpen_extChartAt_target p)
    cx (c.map_source hp) ((scalarOnE_contDiffOn p (sf j)).continuousOn _ (c.map_source hp))
  rw [scalarOnE_extChartAt p _ hp] at conv
  apply conv.congr'
  filter_upwards [hx.eventually ((isOpen_extChartAt_source p).mem_nhds hp)] with i hi
  exact scalarOnE_extChartAt p _ hi

/-- A continuous observation of the retraction converges uniformly on an entire compact
core when every sequence of points and rows recovers the prescribed limiting position. -/
theorem closedChart_uniform_on_compact_of_moving_observations
    {M X : Type*} [TopologicalSpace M] [FirstCountableTopology M] [PseudoMetricSpace X]
    (K : Set M) (compact : IsCompact K) (u : ℕ → M → X) (f : M → X) (cf : ContinuousOn f K)
    (moves : ∀ p ∈ K, ∀ k : ℕ → ℕ, StrictMono k → ∀ x : ℕ → M,
      (∀ i, x i ∈ K) → Tendsto x atTop (𝓝 p) →
        Tendsto (fun i => u (k i) (x i)) atTop (𝓝 (f p))) :
    TendstoUniformlyOn u f atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ pos
  by_contra bad
  obtain ⟨k,hk,fail⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  simp only [not_forall, not_lt] at fail
  choose x hx far using fail
  obtain ⟨p,hp,l,hl,lim⟩ := compact.tendsto_subseq hx
  have limit := moves p hp (k ∘ l) (hk.comp hl) (x ∘ l) (fun i => hx (l i)) lim
  have ref := (cf p hp).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim,.of_forall fun i => hx (l i)⟩)
  have van := ref.dist limit
  rw [dist_self] at van
  obtain ⟨i,small⟩ := (van.eventually_lt_const pos).exists
  exact (not_lt_of_ge (far (l i))) small

end RicciFlow.VolumeDichotomy
