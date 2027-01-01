/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiniteCovariantComponents
import RicciFlow.Analysis.Calculus.FiniteJetBounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Same-order finite bounds for the covariant component recurrence

On a compact coordinate set, the actual covariant component recurrence and
its ordinary derivatives are bounded by the same total order of actual
input jets. Constants depend on the connection, frame, compact set and
orders, and are chosen before the input function.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
open FiniteJetBounds
namespace FiniteCovariantComponents
variable {E Idx : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Idx]

/-- Every ordinary derivative through q of the mth scalar covariant
component recurrence is controlled by the actual input jets through m+q.
The same constant works for all components and all input functions of
exactly that finite regularity. -/
theorem exists_coordinateIterate_jet_bound {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (v : Idx → E)
    (Γ : E → Idx → Idx → Idx → ℝ)
    (hΓ : ∀ i j k, ContDiffOn ℝ ∞ (fun x => Γ x i j k) U) (m q : ℕ) :
    ∃ C ≥ 0, ∀ f : E → ℝ, ContDiffOn ℝ (m + q : ℕ) f U →
      ∀ x ∈ K, ∀ a : Fin (0 + m) → Idx, ∀ k ≤ q,
        ‖iteratedFDeriv ℝ k (fun y =>
          coordinateIterate v Γ (fun z (_ : Fin 0 → Idx) => f z) m y a) x‖ ≤
            C * jetSum (m + q) f x := by
  classical
  induction m generalizing q with
  | zero =>
    refine ⟨1, zero_le_one, fun f _ x _ a k hk => ?_⟩
    simpa only [coordinateIterate_zero, Nat.zero_add, one_mul] using norm_jet_le_jetSum hk f x
  | succ m ih =>
    obtain ⟨C, hC, hbound⟩ := ih (q + 1)
    obtain ⟨B, hB, hb⟩ := exists_common_jet_bound hU hK hKU q
      (fun a : Idx × Idx × Idx => fun x => Γ x a.1 a.2.1 a.2.2)
      (fun a => (hΓ a.1 a.2.1 a.2.2).of_le (by simp))
    let V : ℝ := ∑ i : Idx, ‖v i‖
    have hV : 0 ≤ V := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hv (i : Idx) : ‖v i‖ ≤ V :=
      Finset.single_le_sum (fun j _ => norm_nonneg (v j)) (Finset.mem_univ i)
    let D : ℝ := (m : ℝ) * (Fintype.card Idx : ℝ) * ((2 : ℝ) ^ q * B)
    have hD : 0 ≤ D := by dsimp [D]; positivity
    refine ⟨(V + D) * C, mul_nonneg (add_nonneg hV hD) hC, ?_⟩
    intro f hf x hx a k hk
    have hf' : ContDiffOn ℝ (m + (q + 1) : ℕ) f U := by
      simpa only [Nat.succ_add, Nat.add_succ] using hf
    let A : E → (Fin (0 + m) → Idx) → ℝ :=
      coordinateIterate v Γ (fun z (_ : Fin 0 → Idx) => f z) m
    have hA (b : Fin (0 + m) → Idx) : ContDiffOn ℝ (q + 1 : ℕ) (fun y => A y b) U :=
      contDiffOn_coordinateIterate hU v Γ (fun z (_ : Fin 0 → Idx) => f z) m (q + 1)
        (fun i j k => (hΓ i j k).of_le (by simp)) (fun _ => hf') b
    let S := jetSum (m + (q + 1)) f x
    have hS : 0 ≤ S := jetSum_nonneg _ _ _
    have hA_bound (b : Fin (0 + m) → Idx) (j : ℕ) (hj : j ≤ q + 1) :
        ‖iteratedFDeriv ℝ j (fun y => A y b) x‖ ≤ C * S :=
      hbound f hf' x hx b j hj
    let L := fun y => fderiv ℝ (fun z => A z (Fin.tail a)) y (v (a 0))
    have hL : ContDiffOn ℝ q L U :=
      ((hA (Fin.tail a)).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    have hLb : ‖iteratedFDeriv ℝ k L x‖ ≤ V * (C * S) := by
      apply (norm_iteratedFDeriv_directional_le hU (hA (Fin.tail a)) (hKU hx) hk _).trans
      exact mul_le_mul (hv _) (hA_bound _ (k + 1) (Nat.add_le_add_right hk 1))
        (norm_nonneg _) hV
    let P := fun (j : Fin (0 + m)) (l : Idx) (y : E) =>
      Γ y (a 0) (Fin.tail a j) l * A y (Function.update (Fin.tail a) j l)
    have hP (j : Fin (0 + m)) (l : Idx) : ContDiffOn ℝ q (P j l) U :=
      ((hΓ (a 0) (Fin.tail a j) l).of_le (by simp)).mul
        ((hA (Function.update (Fin.tail a) j l)).of_le (by simp))
    have hPb (j : Fin (0 + m)) (l : Idx) :
        ‖iteratedFDeriv ℝ k (P j l) x‖ ≤ (2 : ℝ) ^ q * B * (C * S) :=
      norm_product_jet_le_of_bounds hU ((hΓ (a 0) (Fin.tail a j) l).of_le (by simp))
        ((hA (Function.update (Fin.tail a) j l)).of_le (by simp))
        (hKU hx) hk hB (mul_nonneg hC hS)
        (fun d hd => hb (a 0, Fin.tail a j, l) d hd x hx)
        (fun d hd => hA_bound (Function.update (Fin.tail a) j l) d
          (hd.trans (Nat.le_succ q)))
    have hsumreg (j : Fin (0 + m)) : ContDiffOn ℝ q (fun y => ∑ l, P j l y) U :=
      ContDiffOn.sum (fun l _ => hP j l)
    have hsumreg' : ContDiffOn ℝ q (fun y => ∑ j, ∑ l, P j l y) U :=
      ContDiffOn.sum (fun j _ => hsumreg j)
    have hsum : ‖iteratedFDeriv ℝ k (fun y => ∑ j, ∑ l, P j l y) x‖ ≤ D * (C * S) := by
      have h := norm_iteratedFDeriv_sum_le_of_bound
        (fun j => ((hsumreg j).of_le (by exact_mod_cast hk)).contDiffAt (hU.mem_nhds (hKU hx)))
        (fun j => norm_iteratedFDeriv_sum_le_of_bound
          (fun l => ((hP j l).of_le (by exact_mod_cast hk)).contDiffAt (hU.mem_nhds (hKU hx)))
          (hPb j))
      simpa only [Fintype.card_fin, Nat.zero_add, D, mul_assoc] using h
    have heq : (fun y => coordinateIterate v Γ (fun z (_ : Fin 0 → Idx) => f z)
        (m + 1) y a) = fun y => L y - ∑ j, ∑ l, P j l y := by
      funext y
      exact coordinateIterate_succ v Γ _ m y a
    rw [heq]
    change ‖iteratedFDeriv ℝ k (L - (fun y => ∑ j, ∑ l, P j l y)) x‖ ≤ _
    rw [iteratedFDeriv_sub_apply
      ((hL.of_le (by exact_mod_cast hk)).contDiffAt (hU.mem_nhds (hKU hx)))
      ((hsumreg'.of_le (by exact_mod_cast hk)).contDiffAt (hU.mem_nhds (hKU hx)))]
    apply (norm_sub_le _ _).trans
    apply (add_le_add hLb hsum).trans_eq
    dsimp [S]
    rw [show m + 1 + q = m + (q + 1) by omega]
    ring

end FiniteCovariantComponents
