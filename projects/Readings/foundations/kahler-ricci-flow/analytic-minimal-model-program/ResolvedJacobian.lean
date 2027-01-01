/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.JacobianChart
import RicciFlow.Analysis.Elliptic.MinorMetric

/-! # A principalized differential gives the ambient volume factor -/

open Matrix Metric Filter
open scoped Matrix ComplexOrder

namespace MeasureTheory

variable {d : ℕ} {J : (Fin d → ℂ) → ℝ} {b : Fin d → ℕ}

/-- The upper square block of the differential has a unit residual
minor. Each one-row replacement has the same monomial factor.
The positive factor v converts coordinate volume to the chosen
smooth volume. The ambient Hermitian matrix may vary with the point. -/
def HasResolvedMinors (J : (Fin d → ℂ) → ℝ) (b : Fin d → ℕ) : Prop :=
  ∃ (l : ℕ) (B : (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ)
    (C R : (Fin d → ℂ) → Matrix (Fin l) (Fin d) ℂ)
    (H : (Fin d → ℂ) → Matrix (Fin d ⊕ Fin l) (Fin d ⊕ Fin l) ℂ)
    (v : (Fin d → ℂ) → ℝ) (g : (Fin d → ℂ) → ℂ),
    let K := closedBall (0 : Fin d → ℂ) 1
    ContinuousOn H K ∧ ContinuousOn R K ∧ ContinuousOn v K ∧ ContinuousOn g K ∧
    (∀ z ∈ K, (H z).PosDef ∧ 0 < v z ∧ g z ≠ 0) ∧
    ∀ᵐ z ∂polydiskArea (Fin d),
      let D := fromRows (B z) (C z)
      let m := ∏ i, z i ^ b i
      J z = v z * (Dᴴ * H z * D).det.re ∧
      (B z).det = g z * m ∧ ∀ r i, ((B z).updateRow i (C z r)).det = R z r i * m

/-- The volume vanishes to twice the order of the common factor. -/
theorem HasResolvedMinors.volume (data : HasResolvedMinors J b) :
    ∃ v : (Fin d → ℂ) → ℝ, let K := closedBall (0 : Fin d → ℂ) 1
      ContinuousOn v K ∧ (∀ z ∈ K, 0 < v z) ∧
      ∀ᵐ z ∂polydiskArea (Fin d), J z = v z * ∏ i, ‖z i‖ ^ (2 * (b i : ℝ)) := by
  obtain ⟨l, B, C, R, H, v, g, ch, cr, cv, cg, pos, eq⟩ := data
  refine ⟨fun z => v z * graphVolume (H z) ((g z)⁻¹ • R z) * ‖g z‖ ^ 2,
    (cv.mul (continuousOn_graphVolume ch cg cr fun z hz => (pos z hz).2.2)).mul
      (cg.norm.pow 2), ?_, ?_⟩
  · intro z hz
    obtain ⟨hp, hv, hg⟩ := pos z hz
    exact mul_pos (mul_pos hv (hp.graph_det_pos _)) (sq_pos_of_pos (norm_pos_iff.mpr hg))
  filter_upwards [eq, ae_polydisk_area] with z hz nz
  have mem : z ∈ closedBall (0 : Fin d → ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (nz i).2.le
  have ne : ∏ i, z i ^ b i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (norm_pos_iff.mp (nz i).1)
  obtain ⟨hj, hb, hc⟩ := hz
  have sq : ‖∏ i, z i ^ b i‖ ^ 2 = ∏ i, ‖z i‖ ^ (2 * (b i : ℝ)) := by
    rw [norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_pow, mul_comm (2 : ℝ), Real.rpow_natCast_mul (norm_nonneg _), Real.rpow_two]
  rw [hj, fromRows_of_minors ne (pos z mem).2.2 hb hc, gram_det_re, hb, norm_mul, mul_pow, sq]
  simp only [graphVolume, mul_assoc]

end MeasureTheory
