/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.SmoothConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Covering the ordinary slice packing by finitely many parabolic balls

Each competitor in the packing supremum is cut by the open slices of the
cover. Pieces from distinct charts remain disjoint for each fixed cover
member, even when different members of the cover overlap.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry.Integral.Measure RicciFlow.Geometry
open scoped ENNReal Manifold
universe u v
namespace RicciFlow.VolumeDichotomy
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

/-- Finite subadditivity for a cover whose intersections with all chart
slices are open. Neither the covered set nor its pieces need be measurable. -/
theorem closedSlice_packing_le_sum_on_chartwise_open_cover {I : Set ℝ} {X : Type u}
    [TopologicalSpace X] (M : RicciFlowSpacetime I X) (t : ℝ) (S : Set X)
    {ι : Type v} [Fintype ι] (O : ι → Set X) (cover : S ⊆ ⋃ j, O j)
    (hO : ∀ φ ∈ M.atlas, ∀ ht : t ∈ φ.times, ∀ j, IsOpen {x | φ (x, ⟨t, ht⟩) ∈ O j}) :
    M.sliceVolume t S ≤ ∑ j, M.sliceVolume t (S ∩ O j) := by
  classical
  unfold RicciFlowSpacetime.sliceVolume at ⊢
  refine iSup_le fun k => iSup_le fun φ => iSup_le fun hφ => iSup_le fun ht =>
    iSup_le fun U => iSup_le fun hU => iSup_le fun contained => iSup_le fun dis => ?_
  let W (j : ι) (i : Fin k) := U i ∩ {x | φ i (x, ⟨t, ht i⟩) ∈ O j}
  let μ (i : Fin k) := riemannianVolumeMeasure (𝓡 (φ i).dim) (φ i).Carrier ((φ i).metric t)
  have hW (j : ι) (i : Fin k) : IsOpen (W j i) :=
    (hU i).inter (hO (φ i) (hφ i) (ht i) j)
  have inc (j : ι) (i : Fin k) :
      M.chartSliceImage (φ i) t (W j i) ⊆ M.chartSliceImage (φ i) t (U i) := by
    rintro _ ⟨x, hx, ts, rfl⟩
    exact ⟨x, hx.1, ts, rfl⟩
  have clipped (j : ι) (i : Fin k) : M.chartSliceImage (φ i) t (W j i) ⊆ S ∩ O j := by
    rintro _ ⟨x, hx, ts, rfl⟩
    exact ⟨contained i ⟨x, hx.1, ts, rfl⟩, hx.2⟩
  have rows (i : Fin k) : μ i (U i) ≤ ∑ j, μ i (W j i) := by
    apply (measure_mono (μ := μ i) (t := ⋃ j, W j i) ?_).trans (measure_iUnion_fintype_le _ _)
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (cover (contained i ⟨x, hx, ht i, rfl⟩))
    exact mem_iUnion.mpr ⟨j, hx, hj⟩
  calc
    (∑ i, μ i (U i)) ≤ ∑ i, ∑ j, μ i (W j i) := Finset.sum_le_sum fun i _ => rows i
    _ = ∑ j, ∑ i, μ i (W j i) := Finset.sum_comm
    _ ≤ ∑ j, M.sliceVolume t (S ∩ O j) := by
      apply Finset.sum_le_sum
      intro j _
      have distinct : Pairwise fun a b =>
          Disjoint (M.chartSliceImage (φ a) t (W j a)) (M.chartSliceImage (φ b) t (W j b)) :=
        fun a b hab => (dis hab).mono (inc j a) (inc j b)
      exact le_iSup_of_le k (le_iSup_of_le φ (le_iSup_of_le hφ (le_iSup_of_le ht
        (le_iSup_of_le (W j) (le_iSup_of_le (hW j) (le_iSup_of_le (clipped j)
          (le_iSup_of_le distinct le_rfl)))))))

/-- In dimension four, counting at most A r^(-5/2) open balls of slice
volume at most D r^4 gives the r sqrt(r) bound for the entire packing. -/
theorem closedSlice_packing_le_of_counted_open_balls {I : Set ℝ} {X : Type u}
    [TopologicalSpace X] (M : RicciFlowSpacetime I X) (t : ℝ) (S : Set X)
    {ι : Type v} [Fintype ι] (O : ι → Set X) (cover : S ⊆ ⋃ j, O j)
    (hO : ∀ φ ∈ M.atlas, ∀ ht : t ∈ φ.times, ∀ j, IsOpen {x | φ (x, ⟨t, ht⟩) ∈ O j})
    {r A D : ℝ} (hr : 0 < r) (hD : 0 ≤ D) (count : (Fintype.card ι : ℝ) ≤ A * r ^ (-5 / 2 : ℝ))
    (volume : ∀ j, M.sliceVolume t (S ∩ O j) ≤ ENNReal.ofReal (D * r ^ 4)) :
    M.sliceVolume t S ≤ ENNReal.ofReal (A * D * r * Real.sqrt r) := by
  refine (closedSlice_packing_le_sum_on_chartwise_open_cover M t S O cover hO).trans
    ((Finset.sum_le_sum (fun j _ => volume j)).trans ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hD (pow_nonneg hr.le 4))]
  apply ENNReal.ofReal_le_ofReal
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right count (mul_nonneg hD (pow_nonneg hr.le 4))).trans_eq
  have powers : r ^ (-5 / 2 : ℝ) * r ^ (4 : ℕ) = r * Real.sqrt r := by
    rw [← Real.rpow_natCast r 4, ← Real.rpow_add hr, Real.sqrt_eq_rpow,
      show (-5 / 2 : ℝ) + (4 : ℕ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr, Real.rpow_one]
  calc
    A * r ^ (-5 / 2 : ℝ) * (D * r ^ 4) = A * D * (r ^ (-5 / 2 : ℝ) * r ^ (4 : ℕ)) := by ring
    _ = _ := by rw [powers]; ring

end RicciFlow.VolumeDichotomy
