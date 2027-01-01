/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.EuclideanAbsoluteLaplacian

/-! The canonical nonzero singular line measure for the actual Euclidean Laplacian. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure
private abbrev P := EuclideanSpace ℝ (Fin 2)
private local instance : MeasurableSpace P := borel P
private local instance : BorelSpace P := ⟨rfl⟩

/-- The second-coordinate line is an actual closed isometric embedding. -/
theorem isometry_euclidean_second_coordinate_line :
    Isometry (fun y : ℝ => (EuclideanSpace.single 1 y : P)) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  exact PiLp.dist_single_same 2 (fun _ : Fin 2 => ℝ) 1 x y

/-- Twice coordinate-line length is locally finite, nonzero and singular to the
actual Euclidean Riemannian volume. The unit line segment has mass exactly two. -/
theorem euclidean_coordinate_line_measure_properties :
    let ℓ : ℝ → P := fun y => EuclideanSpace.single 1 y
    let μ : Measure P := (2 : ℝ≥0∞) • Measure.map ℓ volume
    IsLocallyFiniteMeasure μ ∧ μ (ℓ '' Icc 0 1) = 2 ∧ μ ≠ 0 ∧
      μ ⟂ₘ riemannianVolumeMeasure 𝓘(ℝ, P) P (euclideanMetric (E := P)) := by
  dsimp only
  let ℓ : ℝ → P := fun y => EuclideanSpace.single 1 y
  have he : Topology.IsClosedEmbedding ℓ :=
    isometry_euclidean_second_coordinate_line.isClosedEmbedding
  let : IsFiniteMeasureOnCompacts (Measure.map ℓ volume) := ⟨fun K hK => by
    rw [he.measurableEmbedding.map_apply]
    exact (he.isCompact_preimage hK).measure_lt_top⟩
  have hmass : ((2 : ℝ≥0∞) • Measure.map ℓ volume) (ℓ '' Icc 0 1) = 2 := by
    rw [Measure.smul_apply, he.measurableEmbedding.map_apply,
      Set.preimage_image_eq _ he.injective]
    norm_num
  refine ⟨Measure.isLocallyFiniteMeasure_smul _ (by norm_num), hmass, ?_, ?_⟩
  · intro h
    rw [h] at hmass
    norm_num at hmass
  · rw [riemannianVolumeMeasure_euclideanMetric]
    let Z : Set P := {x | x 0 = 0}
    have hZ : MeasurableSet Z :=
      (isClosed_eq (EuclideanSpace.proj 0).continuous continuous_const).measurableSet
    have hzero : (volume : Measure P) Z = 0 := by
      let p : P →L[ℝ] ℝ := EuclideanSpace.proj 0
      have hp : LinearMap.ker p.toLinearMap ≠ ⊤ := by
        intro h
        have hh : EuclideanSpace.single 0 (1 : ℝ) ∈ LinearMap.ker p.toLinearMap :=
          h.symm ▸ Submodule.mem_top
        change p (EuclideanSpace.single 0 1) = 0 at hh
        norm_num [p] at hh
      exact Measure.addHaar_submodule volume (LinearMap.ker p.toLinearMap) hp
    refine ⟨Zᶜ, hZ.compl, ?_, ?_⟩
    · rw [Measure.smul_apply, he.measurableEmbedding.map_apply]
      have hz : ℓ ⁻¹' Zᶜ = ∅ := by
        ext y
        simp [Z, ℓ]
      rw [hz, measure_empty, smul_zero]
    · simpa only [compl_compl] using hzero

/-- All compact smooth tests identify the actual Euclidean Riemannian Laplacian
of the absolute coordinate with twice the canonical line measure. -/
theorem integral_abs_coordinate_laplacian_eq_line_measure
    (φ : C^∞⟮𝓘(ℝ, P), P; ℝ⟯) (hφ : HasCompactSupport (φ : P → ℝ)) :
    (∫ x : P, |x 0| * ΔG (euclideanMetric (E := P)) φ x
      ∂riemannianVolumeMeasure 𝓘(ℝ, P) P (euclideanMetric (E := P))) =
    ∫ x : P, φ x ∂(2 : ℝ≥0∞) • Measure.map
      (fun y : ℝ => (EuclideanSpace.single 1 y : P)) volume := by
  rw [integral_abs_coordinate_mul_euclidean_laplacian_eq_line φ hφ,
    integral_smul_measure,
    isometry_euclidean_second_coordinate_line.isClosedEmbedding.integral_map]
  norm_num
end DifferentialGeometry
