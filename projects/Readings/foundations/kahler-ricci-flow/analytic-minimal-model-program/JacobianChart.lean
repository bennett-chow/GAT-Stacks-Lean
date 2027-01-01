/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.KltExponent

/-! # Adapted and ambient densities on a principalized resolution -/

open Set Metric Filter
open scoped Topology

namespace MeasureTheory

variable {d : ℕ} {f J : (Fin d → ℂ) → ℝ} {a b : Fin d → ℝ}

/-- After removing the two monomials, the adapted coefficient and
ambient metric factor are continuous and positive. The remaining
maximal minors have no common zero on the closed polydisk.
The formulas for the densities need only hold almost everywhere. -/
def IsJacobianChart (f J : (Fin d → ℂ) → ℝ) (a b : Fin d → ℝ) : Prop :=
  ∃ (n : ℕ) (u v : (Fin d → ℂ) → ℝ) (g : Fin n → (Fin d → ℂ) → ℂ),
    let K := closedBall (0 : Fin d → ℂ) 1
    ContinuousOn u K ∧ ContinuousOn v K ∧ (∀ i, ContinuousOn (g i) K) ∧
    (∀ z ∈ K, 0 < u z ∧ 0 < v z ∧ ∃ i, g i z ≠ 0) ∧
    ∀ᵐ z ∂polydiskArea (Fin d),
      f z = u z * ∏ i, ‖z i‖ ^ (2 * a i) ∧
      J z = (v z * ∑ i, ‖g i z‖ ^ 2) * ∏ i, ‖z i‖ ^ (2 * b i)

/-- Compactness is applied to the sum of the squared minor coefficients.
Individual minors can vanish inside the chart. -/
theorem IsJacobianChart.bounds (chart : IsJacobianChart f J a b) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᵐ z ∂polydiskArea (Fin d),
      0 < f z ∧ f z ≤ A * ∏ i, ‖z i‖ ^ (2 * a i) ∧
      B * ∏ i, ‖z i‖ ^ (2 * b i) ≤ J z := by
  obtain ⟨n, u, v, g, cu, cv, cg, pos, fac⟩ := chart
  let K := closedBall (0 : Fin d → ℂ) 1
  let H := fun z => v z * ∑ i, ‖g i z‖ ^ 2
  have ck : IsCompact K := isCompact_closedBall _ _
  have ne : K.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  have ch : ContinuousOn H K := cv.mul (continuousOn_finsetSum _ fun i _ => (cg i).norm.pow 2)
  obtain ⟨x, hx, up⟩ := ck.exists_isMaxOn ne cu
  obtain ⟨y, hy, low⟩ := ck.exists_isMinOn ne ch
  obtain ⟨_, vy, i, hi⟩ := pos y hy
  have h : 0 < H y := mul_pos vy (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩)
  refine ⟨u x, H y, (pos x hx).1, h, ?_⟩
  filter_upwards [fac, ae_polydisk_area] with z hz nz
  have mem : z ∈ K := by
    rw [show K = closedBall 0 1 from rfl, mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (nz i).2.le
  have pow (e : Fin d → ℝ) : 0 < ∏ i, ‖z i‖ ^ (2 * e i) :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (nz i).1 _
  rw [hz.1, hz.2]
  exact ⟨mul_pos (pos z mem).1 (pow a), mul_le_mul_of_nonneg_right (up mem) (pow a).le,
    mul_le_mul_of_nonneg_right (low mem) (pow b).le⟩

end MeasureTheory
