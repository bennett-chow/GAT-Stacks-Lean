/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.ChartFieldContinuity
import RicciFlow.Analysis.Calculus.Compactness.PositiveUniformLimits
import DifferentialGeometry.Analysis.Integration.Measure.Jacobian.UniformConvergence

/-! # Uniform convergence and positive bounds for actual coordinate volume densities -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise
namespace RicciFlow.Geometry.Metric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
variable {X E H M ι : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Uniform convergence of the actual Gram entries on a compact parameter set
implies uniform convergence of the actual volume densities on that same set. -/
theorem tendstoUniformlyOn_chartDensity_of_gram
    {K : Set X} (hK : IsCompact K) {l : Filter ι}
    (g : ι → X → SmoothRiemannianMetric I M) (g₀ : X → SmoothRiemannianMetric I M)
    (α : M) (y : X → E)
    (hcont : ∀ i j, ContinuousOn (fun x => chartGramOnE (g₀ x) α i j (y x)) K)
    (hconv : ∀ i j, TendstoUniformlyOn
      (fun n x => chartGramOnE (g n x) α i j (y x))
      (fun x => chartGramOnE (g₀ x) α i j (y x)) l K) :
    TendstoUniformlyOn (fun n x => chartDensityOnE (g n x) α (y x))
      (fun x => chartDensityOnE (g₀ x) α (y x)) l K := by
  classical
  let A (n : ι) (x : X) :
      Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    Matrix.of (fun i j => chartGramOnE (g n x) α i j (y x))
  let B (x : X) : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    Matrix.of (fun i j => chartGramOnE (g₀ x) α i j (y x))
  have hB : ContinuousOn B K := continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (hcont i))
  have hA : TendstoUniformly (fun n (x : K) => A n x) (fun x => B x) l := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have he : ∀ᶠ n in l, ∀ i j, ∀ x ∈ K,
        dist (chartGramOnE (g₀ x) α i j (y x)) (chartGramOnE (g n x) α i j (y x)) < ε :=
      Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
        (fun j => Metric.tendstoUniformlyOn_iff.mp (hconv i j) ε hε))
    filter_upwards [he] with n hn
    intro x
    exact (dist_pi_lt_iff hε).mpr (fun i => (dist_pi_lt_iff hε).mpr (fun j => hn i j x x.2))
  have hb : Bornology.IsBounded (range (fun x : K => B x)) :=
    (hK.image_of_continuousOn hB).isBounded.subset (by
      rintro z ⟨x, rfl⟩
      exact ⟨x, x.2, rfl⟩)
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact hA.sqrt_det hb

/-- On the true chart target, the actual limiting metric has positive density.
Compactness and uniform Gram convergence give one positive lower bound for the
limit and every sufficiently late input volume density. -/
theorem exists_eventual_chartDensity_lower_bound_of_gram
    {K : Set X} (hK : IsCompact K) {l : Filter ι}
    (g : ι → X → SmoothRiemannianMetric I M) (g₀ : X → SmoothRiemannianMetric I M)
    (α : M) (y : X → E) (hy : ∀ x ∈ K, y x ∈ (extChartAt I α).target)
    (hcont : ∀ i j, ContinuousOn (fun x => chartGramOnE (g₀ x) α i j (y x)) K)
    (hconv : ∀ i j, TendstoUniformlyOn
      (fun n x => chartGramOnE (g n x) α i j (y x))
      (fun x => chartGramOnE (g₀ x) α i j (y x)) l K) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ x ∈ K, δ ≤ chartDensityOnE (g₀ x) α (y x)) ∧
      ∀ᶠ n in l, ∀ x ∈ K, δ ≤ chartDensityOnE (g n x) α (y x) := by
  apply
    RicciFlow.Analysis.Calculus.Compactness.exists_eventual_positive_lower_bound_of_uniform_limit
    hK (continuousOn_chartDensity_of_gram g₀ α y hcont) _
    (tendstoUniformlyOn_chartDensity_of_gram hK g g₀ α y hcont hconv)
  intro x hx
  apply chartDensity_pos
  rw [trivializationAt_baseSet_eq_chartAt_source]
  simpa only [extChartAt_source] using (extChartAt I α).map_target (hy x hx)

end RicciFlow.Geometry.Metric
