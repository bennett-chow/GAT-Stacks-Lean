/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryEllipticClassical
import DifferentialGeometry.Geometry.Operator.Laplacian.Coordinates
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.ChartGramRegularity

/-! # Removal for the actual fixed-slice metric harmonic equation -/

noncomputable section
open Set Filter Manifold MeasureTheory Metric DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy.Closing

private theorem contracted_connection_reorder
    {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (Γ : ι → ι → ι → ℝ) (d : ι → ℝ) :
    (∑ i, ∑ j, A i j * (∑ k, Γ i j k * d k)) =
      ∑ k, (∑ i, ∑ j, A i j * Γ i j k) * d k := by
  classical
  simp only [Finset.mul_sum, mul_assoc, Finset.sum_mul]
  calc
    _ = ∑ i, ∑ k, ∑ j, A i j * (Γ i j k * d k) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "I" => 𝓘(ℝ, V)
local notation "ι" => Fin (Module.finrank ℝ V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
  [IsManifold I ∞ M] [T2Space M]

/-- The SAME actual intrinsic harmonic coordinate lift supplies the literal
normal-form equation. The coefficients are g⁻¹ and its contracted Christoffel
symbols in the native chart-model basis, without a basis identification. -/
theorem metric_harmonic_coordinate_equation
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set V} (op : IsOpen O)
    (inside : O ⊆ (extChartAt I α).target) {u : V → ℝ}
    (smooth : ContDiffOn ℝ ∞ u O)
    (harmonic : ∀ y ∈ O, laplacian (LeviCivita g) g
      (u ∘ extChartAt I α) ((extChartAt I α).symm y) = 0) :
    ∀ y ∈ O,
      -(∑ i : ι, ∑ j : ι, chartInvGramOnE g α i j y *
        fderiv ℝ (fderiv ℝ u) y (chartModelBasis V i) (chartModelBasis V j)) +
      (∑ k : ι, (∑ i : ι, ∑ j : ι,
        chartInvGramOnE g α i j y * chartChristoffel g α i j k y) *
          fderiv ℝ u y (chartModelBasis V k)) = 0 := by
  intro y hy
  have ht := inside hy
  have hs : (extChartAt I α).symm y ∈ (chartAt V α).source := by
    simpa only [extChartAt_source] using (extChartAt I α).map_target ht
  have sf : ContDiffAt ℝ 2 u (extChartAt I α ((extChartAt I α).symm y)) := by
    rw [(extChartAt I α).right_inv ht]
    exact (smooth.contDiffAt (op.mem_nhds hy)).of_le (by norm_num)
  have identity := laplacian_comp_extChartAt g α hs sf
  rw [(extChartAt I α).right_inv ht, harmonic y hy] at identity
  simp only [mul_sub, Finset.sum_sub_distrib] at identity
  rw [contracted_connection_reorder] at identity
  linarith only [identity]

/-- Bounded metric-harmonic data extend across the SAME ordinary spatial cubic
set. The actual metric supplies all coefficients and ellipticity. Equality is
preserved at every original regular point, without preserving arbitrary values
assigned on the deleted set. -/
theorem exists_smooth_extension_of_bounded_metric_harmonic_and_cubic_tubes
    (g : SmoothRiemannianMetric I M) (α : M)
    {O S : Set V} (op : IsOpen O) (closedS : IsClosed S)
    (inside : O ⊆ (extChartAt I α).target) {C R : ℝ} (hR : 0 < R)
    (tube : ∀ r, 0 < r → r < R →
      volume (thickening r S) < ⊤ ∧ volume.real (thickening r S) ≤ C * r ^ 3)
    {u : V → ℝ} (meas : Measurable u)
    (bounded : ∀ K, IsCompact K → K ⊆ O → ∃ B, ∀ x ∈ K, ‖u x‖ ≤ B)
    (smooth : ContDiffOn ℝ ∞ u (O \ S))
    (harmonic : ∀ y ∈ O \ S, laplacian (LeviCivita g) g
      (u ∘ extChartAt I α) ((extChartAt I α).symm y) = 0)
    {p : V} (hp : p ∈ O) :
    ∃ (U : Set V) (v : V → ℝ), IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧
      ContDiffOn ℝ ∞ v U ∧ EqOn u v (U \ S) := by
  have sa : ∀ i j : ι, ContDiffOn ℝ ∞ (chartInvGramOnE g α i j) O :=
    fun i j => (chartInvGramOnE_contDiffOn g α i j).mono inside
  have sb : ∀ k : ι, ContDiffOn ℝ ∞
      (fun y => ∑ i : ι, ∑ j : ι, chartInvGramOnE g α i j y *
        chartChristoffel g α i j k y) O := by
    intro k
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    exact (sa i j).mul ((chartChristoffel_contDiffOn_interior g α i j k).mono
      (fun y hy => mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (op.mem_nhds hy) inside)))
  exact exists_smooth_extension_of_bounded_classical_elliptic_and_cubic_tubes
    op closedS hR tube sa sb (fun y hy => chartInvGramOnE_posDef g α (inside hy))
    meas bounded smooth
    (metric_harmonic_coordinate_equation g α (op.sdiff closedS)
      (sdiff_subset.trans inside) smooth harmonic) hp

end RicciFlow.VolumeDichotomy.Closing
