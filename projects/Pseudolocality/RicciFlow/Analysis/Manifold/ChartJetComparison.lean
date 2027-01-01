/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetObservation

/-!
# Comparison of actual finite chart observation norms

A finite input-core cover controls every compact output chart core. One constant
is selected before the actual finite-smooth input. Taking the reverse comparison
gives equivalence of any two covering finite preferred-chart observation norms.
No covariant derivative comparison or global completion is needed.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Topology Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

/-- A covering input family controls the exact norm of all actual finite jets
on any finite output-core family, with a constant selected before the input. -/
theorem exists_finiteChartJetObservation_norm_le
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → CompactPreferredChartCore I M) (B : κ → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ j, y ∈ (extChartAt I (B j).center).symm '' (B j).carrier)
    (m : ℕ) [IsManifold I m M] :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ φ : M → ℝ, ∀ hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ,
      ‖finiteChartJetObservation A m φ hφ‖ ≤ D * ‖finiteChartJetObservation B m φ hφ‖ := by
  classical
  have hlocal (i : ι) := exists_compact_target_chart_jet_bound m
    (fun j => (B j).center) (A i).center (fun j => (B j).carrier)
    (fun j => (B j).isCompact) (fun j => (B j).subset_target)
    ((A i).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt_symm (A i).center).mono (A i).subset_target))
    (fun _ hy => by
      obtain ⟨z, hz, rfl⟩ := hy
      exact (extChartAt I (A i).center).map_target ((A i).subset_target hz))
    (fun y _ => hcover y)
  choose C hC hbound using hlocal
  let D := 1 + ∑ i, C i
  have hC0 (i : ι) : 0 ≤ C i := le_trans zero_le_one (hC i)
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg (fun i _ => hC0 i)
  have hCD (i : ι) : C i ≤ D := by
    have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) => hC0 j)
      (Finset.mem_univ i)
    dsimp only [D]
    linarith
  refine ⟨D, by dsimp only [D]; linarith, ?_⟩
  intro φ hφ
  apply (norm_finiteChartJetObservation_le_iff A m φ hφ
    (mul_nonneg (by dsimp only [D]; linarith) (norm_nonneg _))).mpr
  intro i x hx q hq
  have hb := hbound i φ hφ ‖finiteChartJetObservation B m φ hφ‖ (norm_nonneg _)
    (fun j y hy k hk => norm_iteratedFDeriv_le_finiteChartJetObservation B m φ hφ j y hy k hk)
    ((extChartAt I (A i).center).symm x) ⟨x, hx, rfl⟩ q hq
  rw [(extChartAt I (A i).center).right_inv ((A i).subset_target hx)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (hCD i) (norm_nonneg _))

/-- Two covering families give equivalent finite observation norms for actual
Cm functions. Both constants precede every input and use exactly order m. -/
theorem exists_finiteChartJetObservation_norm_equivalence
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → CompactPreferredChartCore I M) (B : κ → CompactPreferredChartCore I M)
    (hA : ∀ y : M, ∃ i, y ∈ (extChartAt I (A i).center).symm '' (A i).carrier)
    (hB : ∀ y : M, ∃ j, y ∈ (extChartAt I (B j).center).symm '' (B j).carrier)
    (m : ℕ) [IsManifold I m M] :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ φ : M → ℝ, ∀ hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ,
      ‖finiteChartJetObservation A m φ hφ‖ ≤ D * ‖finiteChartJetObservation B m φ hφ‖ ∧
      ‖finiteChartJetObservation B m φ hφ‖ ≤ D * ‖finiteChartJetObservation A m φ hφ‖ := by
  obtain ⟨D₀, hD₀, hbound₀⟩ := exists_finiteChartJetObservation_norm_le A B hB m
  obtain ⟨D₁, hD₁, hbound₁⟩ := exists_finiteChartJetObservation_norm_le B A hA m
  refine ⟨max D₀ D₁, hD₀.trans (le_max_left _ _), ?_⟩
  intro φ hφ
  exact ⟨(hbound₀ φ hφ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    (hbound₁ φ hφ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

end ChartedSpace
