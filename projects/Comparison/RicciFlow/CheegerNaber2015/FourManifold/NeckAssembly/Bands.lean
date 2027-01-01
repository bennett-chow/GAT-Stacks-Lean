/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckAssembly.Separation

/-! End buffers and overlapping radial cores for an arbitrary finite dyadic chain. -/
noncomputable section
open Set
namespace DifferentialGeometry.FourManifold
open VolumeScales

/-- Inner boundary of the selected core, with a separate buffer at the deepest scale. -/
def neckCoreLower (α N : ℕ) (ω : ℝ) (i : Fin (N + 1)) : ℝ :=
  (if i.val = N then 1 / 2 - ω else 11 / 16) * dyadicRadius (α + i)

/-- Outer boundary of the selected core, with a separate buffer at the first scale. -/
def neckCoreUpper (α N : ℕ) (ω : ℝ) (i : Fin (N + 1)) : ℝ :=
  (if i.val = 0 then 2 + ω else 23 / 16) * dyadicRadius (α + i)

/-- Each radius inside the buffered end scales lies in some core even after both sides of
each patch have been shrunk by the radial marking error at that scale. -/
theorem exists_dyadic_neck_core {α N : ℕ} {ω κ t : ℝ} (hκ' : κ ≤ 1 / 128)
    (hl : (1 / 2 - ω + κ) * dyadicRadius (α + N) < t) (hr : t < (2 + ω - κ) * dyadicRadius α) :
    ∃ i : Fin (N + 1), neckCoreLower α N ω i + κ * dyadicRadius (α + i) < t ∧
      t < neckCoreUpper α N ω i - κ * dyadicRadius (α + i) := by
  classical
  let P (i : ℕ) := ∃ hi : i < N + 1,
    neckCoreLower α N ω ⟨i,hi⟩ + κ * dyadicRadius (α + i) < t
  have hp : ∃ i, P i := by
    refine ⟨N,Nat.lt_succ_self _,?_⟩
    simpa [neckCoreLower,add_mul] using hl
  obtain ⟨hi,hlt⟩ := Nat.find_spec hp
  let i : Fin (N + 1) := ⟨Nat.find hp,hi⟩
  refine ⟨i,hlt,?_⟩
  by_cases hz : Nat.find hp = 0
  · simpa [neckCoreUpper,i,hz,sub_mul] using hr
  · let j := Nat.find hp - 1
    have hj : j + 1 = Nat.find hp := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hz)
    have hj' : j < Nat.find hp := by omega
    have hN : j < N := by omega
    have hneg := Nat.find_min hp hj'
    have hle : t ≤ neckCoreLower α N ω ⟨j,by omega⟩ + κ * dyadicRadius (α + j) :=
      le_of_not_gt (fun h => hneg ⟨by omega,h⟩)
    have hs : dyadicRadius (α + j) = 2 * dyadicRadius (α + i) := by
      change dyadicRadius (α + j) = 2 * dyadicRadius (α + Nat.find hp)
      rw [← hj,← Nat.add_assoc]
      simp only [dyadicRadius,pow_succ]; ring
    simp only [neckCoreLower,ite_eq_right (show ¬ j = N from hN.ne),hs] at hle
    have hcs (x : ℝ) (hx : 0 ≤ x) : κ * x ≤ (1 / 128) * x := mul_le_mul_of_nonneg_right hκ' hx
    have hR := dyadicRadius_pos (α + i)
    change t < (if Nat.find hp = 0 then _ else _) * _ - _
    simp only [hz,↓reduceIte]
    linarith [hcs _ hR.le]

/-- The model source of the pasted map is exactly one open radial interval. -/
theorem iUnion_dyadic_neck_cores {X : Type*} (ρ : X → ℝ) (α N : ℕ) {ω : ℝ}
    (hω : 0 ≤ ω) (hω' : ω ≤ 1 / 4) :
    (⋃ i : Fin (N + 1), ρ ⁻¹' Ioo (neckCoreLower α N ω i) (neckCoreUpper α N ω i)) =
      ρ ⁻¹' Ioo ((1 / 2 - ω) * dyadicRadius (α + N)) ((2 + ω) * dyadicRadius α) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have hpos := (dyadicRadius_pos (α + i)).le
    have hi' := dyadicRadius_antitone (show α + i ≤ α + N by omega)
    have h₀ := dyadicRadius_antitone (show α ≤ α + i by omega)
    have hL : (1 / 2 - ω) * dyadicRadius (α + N) ≤ neckCoreLower α N ω i := by
      refine (mul_le_mul_of_nonneg_left hi' (by linarith)).trans ?_
      unfold neckCoreLower
      exact mul_le_mul_of_nonneg_right (by split_ifs <;> linarith) hpos
    have hR : neckCoreUpper α N ω i ≤ (2 + ω) * dyadicRadius α := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 2 + ω by linarith))
      unfold neckCoreUpper
      exact mul_le_mul_of_nonneg_right (by split_ifs <;> linarith) hpos
    exact ⟨hL.trans_lt hi.1,hi.2.trans_le hR⟩
  · intro hx
    obtain ⟨i,hl,hr⟩ := exists_dyadic_neck_core (α := α) (N := N) (ω := ω) (t := ρ x) (κ := 0)
      (by norm_num) (by simpa only [add_zero] using hx.1)
      (by simpa only [sub_zero] using hx.2)
    refine mem_iUnion.mpr ⟨i,?_⟩
    change _ < ρ x ∧ ρ x < _
    simpa only [zero_mul,add_zero,sub_zero] using And.intro hl hr

end DifferentialGeometry.FourManifold
