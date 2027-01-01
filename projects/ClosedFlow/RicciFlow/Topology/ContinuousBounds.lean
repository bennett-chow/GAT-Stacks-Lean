/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.PartitionOfUnity

/-! # Continuous positive upper and lower bounds from local numerical bounds. -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

namespace TopologicalSpace

/-- Continuous positive upper and lower bounds from local numerical bounds. -/
theorem exists_continuous_pos_bounds_of_local_bounds
    {X : Type*} [TopologicalSpace X] [NormalSpace X] [ParacompactSpace X]
    {f g : X → ℝ}
    (hlocal : ∀ x, ∃ C δ : ℝ, 0 < δ ∧
      ∀ᶠ y in 𝓝 x, f y ≤ C ∧ δ ≤ g y) :
    ∃ C δ : C(X, ℝ), ∀ x, 0 < C x ∧ 0 < δ x ∧ f x ≤ C x ∧ δ x ≤ g x := by
  classical
  choose A d hd hb using hlocal
  choose U hU ho hxU using fun x => mem_nhds_iff.mp (hb x)
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U ho
    (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  let C : C(X, ℝ) := ⟨fun x => ∑ᶠ i, ρ i x • max 1 (A i),
    ρ.continuous_finsum_smul (fun _ _ _ => continuousAt_const)⟩
  let δ : C(X, ℝ) := ⟨fun x => ∑ᶠ i, ρ i x • d i,
    ρ.continuous_finsum_smul (fun _ _ _ => continuousAt_const)⟩
  refine ⟨C, δ, fun x => ?_⟩
  change 0 < ∑ᶠ i, ρ i x • max 1 (A i) ∧ 0 < ∑ᶠ i, ρ i x • d i ∧
    f x ≤ ∑ᶠ i, ρ i x • max 1 (A i) ∧ (∑ᶠ i, ρ i x • d i) ≤ g x
  rw [← ρ.sum_finsupport_smul_eq_finsum (fun i _ => max 1 (A i)),
    ← ρ.sum_finsupport_smul_eq_finsum (fun i _ => d i)]
  simp only [smul_eq_mul]
  have hu {i : X} (hi : i ∈ ρ.finsupport x) : x ∈ U i :=
    hρ i (subset_closure ((ρ.mem_finsupport x).mp hi))
  obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ x)
  have himem : i ∈ ρ.finsupport x := (ρ.mem_finsupport x).mpr hi.ne'
  have hA (j : X) : 0 < max 1 (A j) := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨Finset.sum_pos' (fun j _ => mul_nonneg (ρ.nonneg j x) (hA j).le)
      ⟨i, himem, mul_pos hi (hA i)⟩,
    Finset.sum_pos' (fun j _ => mul_nonneg (ρ.nonneg j x) (hd j).le)
      ⟨i, himem, mul_pos hi (hd i)⟩, ?_, ?_⟩
  · calc
      f x = ∑ j ∈ ρ.finsupport x, ρ j x * f x := by
        rw [← Finset.sum_mul, ρ.sum_finsupport (mem_univ x), one_mul]
      _ ≤ ∑ j ∈ ρ.finsupport x, ρ j x * max 1 (A j) :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
          ((hU j (hu hj)).1.trans (le_max_right _ _)) (ρ.nonneg j x)
  · calc
      (∑ j ∈ ρ.finsupport x, ρ j x * d j) ≤
          ∑ j ∈ ρ.finsupport x, ρ j x * g x :=
        Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (hU j (hu hj)).2 (ρ.nonneg j x)
      _ = g x := by rw [← Finset.sum_mul, ρ.sum_finsupport (mem_univ x), one_mul]

end TopologicalSpace
