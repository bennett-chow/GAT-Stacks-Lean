/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Matrix.Normed

/-! # A positive determinant factor near the identity

Total absolute entry error controls a neighborhood of the identity. Determinant
and square-root continuity then give a uniform positive tolerance, including the
empty matrix. This is the algebraic determinant factor in Bamler III section 14;
no identification with an intrinsic volume Jacobian is asserted here.
-/

set_option autoImplicit false
open scoped BigOperators Topology Matrix.Norms.Elementwise

namespace Matrix

/-- A single positive entry-error tolerance controls positivity of the determinant
and its square root for every real matrix of the prescribed size. -/
theorem exists_pos_det_sqrt_tolerance (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ,
        (∑ i, ∑ j, |A i j - (if i = j then 1 else 0)|) ≤ δ →
        0 < A.det ∧ |Real.sqrt A.det - 1| ≤ ε := by
  have hdet : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A.det) :=
    continuous_id.matrix_det
  have hroot : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ =>
      |Real.sqrt A.det - 1|) := (hdet.sqrt.sub continuous_const).abs
  have hpos : ∀ᶠ A : Matrix (Fin n) (Fin n) ℝ in 𝓝 1, 0 < A.det :=
    Filter.Tendsto.eventually_const_lt (by simp) hdet.continuousAt
  have hclose : ∀ᶠ A : Matrix (Fin n) (Fin n) ℝ in 𝓝 1,
      |Real.sqrt A.det - 1| < ε :=
    Filter.Tendsto.eventually_lt_const (by simpa using hε) hroot.continuousAt
  obtain ⟨r, hr, hball⟩ := (Metric.eventually_nhds_iff (α := Matrix (Fin n) (Fin n) ℝ) (x := 1)).mp
    (hpos.and hclose)
  let δ := min (1 / 2 : ℝ) (r / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (half_pos hr)
  refine ⟨δ, hδ, min_le_left _ _, ?_⟩
  intro A hA
  have hentry (i j : Fin n) : ‖(A - 1) i j‖ ≤ δ := by
    rw [Matrix.sub_apply, Matrix.one_apply, Real.norm_eq_abs]
    calc
      |A i j - (if i = j then 1 else 0)| ≤
          ∑ k, |A i k - (if i = k then 1 else 0)| :=
        Finset.single_le_sum
          (f := fun k : Fin n => |A i k - (if i = k then 1 else 0)|)
          (fun k _ => abs_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ k, ∑ l, |A k l - (if k = l then 1 else 0)| :=
        Finset.single_le_sum
          (f := fun k : Fin n => ∑ l : Fin n, |A k l - (if k = l then 1 else 0)|)
          (fun k _ => Finset.sum_nonneg (fun l _ => abs_nonneg _)) (Finset.mem_univ i)
      _ ≤ δ := hA
  have hnorm : ‖A - 1‖ ≤ δ :=
    (Matrix.norm_le_iff hδ.le).mpr hentry
  have hdist : dist A 1 < r := by
    rw [dist_eq_norm]
    exact hnorm.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr))
  exact ⟨(hball hdist).1, (hball hdist).2.le⟩

end Matrix
