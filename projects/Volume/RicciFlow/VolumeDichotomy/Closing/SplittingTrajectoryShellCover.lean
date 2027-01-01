/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryNativeVolume
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.ENNReal.BigOperators

/-! # Actual chart shell volume from a finite geometric cover

This is the measure-theoretic implication from Bamler III v2
`Prop_cover_sublevel_tdrrm` to the SPATIAL estimate in `Lem_eta_r_on_RR_a`.
The cover/count remains an explicit geometric input. One common spacetime,
chart, target slice and original smooth locus are used for every covering piece.
Only the actual Riemannian measure is subadditive; the native packing content
is used solely for its checked one-chart domination.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal BigOperators
namespace RicciFlow.VolumeDichotomy.Closing
universe u v

/-- Finite open chart pieces transfer the supplied content bounds to an actual
measure estimate, without assuming subadditivity of sliceVolume. -/
theorem splittingTrajectory_chart_volume_le_finite_cover
    {I : Set ℝ} {X : Type u} [TopologicalSpace X] (𝓢 : RicciFlowSpacetime I X)
    {φ : SpacetimeChart I X 𝓢.time} (hφ : φ ∈ 𝓢.atlas)
    {t : ℝ} (ht : t ∈ φ.times) {ι : Type v} [Fintype ι]
    (U : Set φ.Carrier) (W : ι → Set φ.Carrier) (hW : ∀ j, IsOpen (W j))
    (hcover : U ⊆ ⋃ j, W j) (S : ι → Set X)
    (hWS : ∀ j, 𝓢.chartSliceImage φ t (W j) ⊆ S j)
    (V : ι → ℝ) (hvol : ∀ j, 𝓢.sliceVolume t (S j) ≤ ENNReal.ofReal (V j)) :
    riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) U ≤
      ∑ j, ENNReal.ofReal (V j) := by
  classical
  let μ := riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)
  calc
    μ U ≤ μ (⋃ j, W j) := measure_mono hcover
    _ ≤ ∑ j, μ (W j) := measure_iUnion_fintype_le μ W
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
      (splittingTrajectory_chart_volume_finite_of_slice_bound 𝓢 hφ ht (hW j)
        (hWS j) (hvol j)).1

/-- In dimension four, the original enlarged-radius volume (2r)^4 and the
geometric count r^(-2-ε) give the actual spatial exponent 2-ε. -/
theorem splittingTrajectory_chart_shell_volume_le
    {I : Set ℝ} {X : Type u} [TopologicalSpace X] (𝓢 : RicciFlowSpacetime I X)
    {φ : SpacetimeChart I X 𝓢.time} (hφ : φ ∈ 𝓢.atlas)
    {t : ℝ} (ht : t ∈ φ.times) {ι : Type v} [Fintype ι]
    (U : Set φ.Carrier) (W : ι → Set φ.Carrier) (hW : ∀ j, IsOpen (W j))
    (hcover : U ⊆ ⋃ j, W j) (S : ι → Set X)
    (hWS : ∀ j, 𝓢.chartSliceImage φ t (W j) ⊆ S j)
    {D A ε r : ℝ} (hD : 0 ≤ D) (hr : 0 < r)
    (hvol : ∀ j, 𝓢.sliceVolume t (S j) ≤ ENNReal.ofReal (D * (2 * r) ^ 4))
    (hcard : (Fintype.card ι : ℝ) ≤ A * r ^ (-2 - ε)) :
    riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) U ≤
      ENNReal.ofReal (16 * D * A * r ^ (2 - ε)) := by
  classical
  have hbase := splittingTrajectory_chart_volume_le_finite_cover 𝓢 hφ ht U W hW hcover S hWS
    (fun _ => D * (2 * r) ^ 4) hvol
  have hsum : (∑ _ : ι, ENNReal.ofReal (D * (2 * r) ^ 4)) =
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (D * (2 * r) ^ 4)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hD (pow_nonneg (by linarith) 4))]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum] at hbase
  apply hbase.trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (A * r ^ (-2 - ε)) * (D * (2 * r) ^ 4) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg hD (pow_nonneg (by linarith) 4))
    _ = 16 * D * A * (r ^ (-2 - ε) * r ^ (4 : ℕ)) := by ring
    _ = _ := by
      rw [← Real.rpow_natCast r 4, ← Real.rpow_add hr]
      congr 1
      congr 1
      ring

/-- The ε=1/2 spatial tail has exactly the r sqrt(r) rate needed for the
linear gradient capacity estimate; it also supplies actual local finiteness. -/
theorem splittingTrajectory_chart_shell_volume_le_sqrt
    {I : Set ℝ} {X : Type u} [TopologicalSpace X] (𝓢 : RicciFlowSpacetime I X)
    {φ : SpacetimeChart I X 𝓢.time} (hφ : φ ∈ 𝓢.atlas)
    {t : ℝ} (ht : t ∈ φ.times) {ι : Type v} [Fintype ι]
    (U : Set φ.Carrier) (W : ι → Set φ.Carrier) (hW : ∀ j, IsOpen (W j))
    (hcover : U ⊆ ⋃ j, W j) (S : ι → Set X)
    (hWS : ∀ j, 𝓢.chartSliceImage φ t (W j) ⊆ S j)
    {D A r : ℝ} (hD : 0 ≤ D) (hr : 0 < r)
    (hvol : ∀ j, 𝓢.sliceVolume t (S j) ≤ ENNReal.ofReal (D * (2 * r) ^ 4))
    (hcard : (Fintype.card ι : ℝ) ≤ A * r ^ (-5 / 2 : ℝ)) :
    riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) U ≤
      ENNReal.ofReal (16 * D * A * r * Real.sqrt r) ∧
      riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) U < ⊤ := by
  have hc : (Fintype.card ι : ℝ) ≤ A * r ^ (-2 - (1 / 2 : ℝ)) := by
    convert hcard using 1
    norm_num
  have h := splittingTrajectory_chart_shell_volume_le 𝓢 hφ ht U W hW hcover S hWS hD hr hvol hc
  have he : r ^ (2 - (1 / 2 : ℝ)) = r * Real.sqrt r := by
    rw [show (2 - (1 / 2 : ℝ)) = 1 + (1 / 2 : ℝ) by ring, Real.rpow_add hr,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [he, ← mul_assoc] at h
  exact ⟨h, h.trans_lt ENNReal.ofReal_lt_top⟩

end RicciFlow.VolumeDichotomy.Closing
