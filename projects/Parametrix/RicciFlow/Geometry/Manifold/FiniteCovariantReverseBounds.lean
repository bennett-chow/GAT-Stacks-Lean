/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiniteCovariantComponentBounds
import RicciFlow.Analysis.MultilinearComponentNorms

/-! # Reverse same-order bounds for finite covariant components -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
open FiniteJetBounds DifferentialGeometry.PDE.RicciFlow
namespace FiniteCovariantComponents
variable {E Idx : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Idx]

/-- The finite sum of absolute values of the actual coordinate covariant
components through the stated order. -/
def coordinateCovariantSum (v : Idx → E) (Γ : E → Idx → Idx → Idx → ℝ)
    (m : ℕ) (f : E → ℝ) (x : E) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), ∑ a : Fin (0 + j) → Idx,
    ‖coordinateIterate v Γ (fun y (_ : Fin 0 → Idx) => f y) j x a‖

/-- The finite component sum is nonnegative. -/
theorem coordinateCovariantSum_nonneg (v : Idx → E) (Γ : E → Idx → Idx → Idx → ℝ)
    (m : ℕ) (f : E → ℝ) (x : E) : 0 ≤ coordinateCovariantSum v Γ m f x :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))

/-- Every component of any no-greater order is bounded by the common sum. -/
theorem norm_component_le_coordinateCovariantSum (v : Idx → E)
    (Γ : E → Idx → Idx → Idx → ℝ) {j m : ℕ} (hjm : j ≤ m) (f : E → ℝ) (x : E)
    (a : Fin (0 + j) → Idx) :
    ‖coordinateIterate v Γ (fun y (_ : Fin 0 → Idx) => f y) j x a‖ ≤
      coordinateCovariantSum v Γ m f x := by
  classical
  exact (Finset.single_le_sum (fun b _ => norm_nonneg
    (coordinateIterate v Γ (fun y (_ : Fin 0 → Idx) => f y) j x b)) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (f := fun k => ∑ c : Fin (0 + k) → Idx,
      ‖coordinateIterate v Γ (fun y (_ : Fin 0 → Idx) => f y) k x c‖)
      (fun k _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm)))

/-- Increasing the retained order only increases the nonnegative component sum. -/
theorem coordinateCovariantSum_mono (v : Idx → E) (Γ : E → Idx → Idx → Idx → ℝ)
    {j m : ℕ} (hjm : j ≤ m) (f : E → ℝ) (x : E) :
    coordinateCovariantSum v Γ j f x ≤ coordinateCovariantSum v Γ m f x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hjm 1))
    (fun _ _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))

omit [Fintype Idx] in
private theorem exists_basis_norm_bound [Finite Idx] (b : Module.Basis Idx ℝ E) (r : ℕ) :
    ∃ D ≥ 0, ∀ T : E [×r]→L[ℝ] ℝ, ∀ W ≥ 0,
      (∀ a : Fin r → Idx, ‖T (fun j => b (a j))‖ ≤ W) → ‖T‖ ≤ D * W := by
  let : Fintype Idx := Fintype.ofFinite Idx
  obtain ⟨C, hC, h⟩ := ContinuousMultilinearMap.exists_compL2_basis_norm_equivalence b r
  let S : ℝ := Real.sqrt (Fintype.card (Fin r → Idx))
  refine ⟨C * S, mul_nonneg hC.le (Real.sqrt_nonneg _), fun T W hW hb => ?_⟩
  apply (h T).1.trans
  have hc : compL2 (fun a : Fin r → Idx => T (fun j => b (a j))) ≤ S * W := by
    have hs : compL2Sq (fun a : Fin r → Idx => T (fun j => b (a j))) ≤
        (Fintype.card (Fin r → Idx) : ℝ) * W ^ 2 := by
      unfold compL2Sq
      exact (Finset.sum_le_sum (fun a _ =>
        (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hb a) 2))).trans_eq (by simp)
    exact (Real.sqrt_le_sqrt hs).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hW])
  exact (mul_le_mul_of_nonneg_left hc hC.le).trans_eq (by dsimp [S]; ring)

/-- Actual ordinary jets of a finite covariant component are controlled by
covariant components through the same total order. All constants precede the
finite-regularity scalar input, and no derivative beyond m+q is assumed. -/
theorem exists_coordinateIterate_reverse_jet_bound {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (b : Module.Basis Idx ℝ E)
    (Γ : E → Idx → Idx → Idx → ℝ)
    (hΓ : ∀ i j k, ContDiffOn ℝ ∞ (fun x => Γ x i j k) U) (q m : ℕ) :
    ∃ C ≥ 0, ∀ f : E → ℝ, ContDiffOn ℝ (m + q : ℕ) f U →
      ∀ x ∈ K, ∀ a : Fin (0 + m) → Idx, ∀ k ≤ q,
        ‖iteratedFDeriv ℝ k (fun y =>
          coordinateIterate b Γ (fun z (_ : Fin 0 → Idx) => f z) m y a) x‖ ≤
            C * coordinateCovariantSum b Γ (m + q) f x := by
  classical
  induction q generalizing m with
  | zero =>
    refine ⟨1, zero_le_one, fun f _ x _ a k hk => ?_⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    simpa only [norm_iteratedFDeriv_zero, Nat.add_zero, one_mul] using
      norm_component_le_coordinateCovariantSum b Γ (j := m) le_rfl f x a
  | succ q ih =>
    obtain ⟨C₀, hC₀, h₀⟩ := ih m
    obtain ⟨C₁, hC₁, h₁⟩ := ih (m + 1)
    obtain ⟨B, hB, hb⟩ := exists_common_jet_bound hU hK hKU q
      (fun a : Idx × Idx × Idx => fun x => Γ x a.1 a.2.1 a.2.2)
      (fun a => (hΓ a.1 a.2.1 a.2.2).of_le (by simp))
    obtain ⟨D, hD, hd⟩ := exists_basis_norm_bound b (q + 1)
    let V : ℝ := ∑ i : Idx, ‖b i‖
    have hV : 0 ≤ V := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hv (i : Idx) : ‖b i‖ ≤ V :=
      Finset.single_le_sum (fun j _ => norm_nonneg (b j)) (Finset.mem_univ i)
    let H : ℝ := C₁ + (m : ℝ) * (Fintype.card Idx : ℝ) * ((2 : ℝ) ^ q * B * C₀)
    have hH : 0 ≤ H := by dsimp [H]; positivity
    let C := C₀ + D * H * V ^ q
    have hC : 0 ≤ C := by dsimp [C]; positivity
    refine ⟨C, hC, ?_⟩
    intro f hf x hx a k hk
    let S := coordinateCovariantSum b Γ (m + (q + 1)) f x
    have hS : 0 ≤ S := coordinateCovariantSum_nonneg _ _ _ _ _
    have hf₀ : ContDiffOn ℝ (m + q : ℕ) f U := hf.of_le (by
      exact_mod_cast (show m + q ≤ m + (q + 1) by omega))
    have hf₁ : ContDiffOn ℝ (m + 1 + q : ℕ) f U := by
      simpa only [Nat.succ_add, Nat.add_succ, Nat.add_assoc] using hf
    let A : E → (Fin (0 + m) → Idx) → ℝ :=
      coordinateIterate b Γ (fun z (_ : Fin 0 → Idx) => f z) m
    have hA (a' : Fin (0 + m) → Idx) : ContDiffOn ℝ (q + 1 : ℕ) (fun y => A y a') U :=
      contDiffOn_coordinateIterate hU b Γ _ m (q + 1)
        (fun i j k => (hΓ i j k).of_le (by simp)) (fun _ => hf) a'
    have hb₀ (a' : Fin (0 + m) → Idx) (j : ℕ) (hj : j ≤ q) :
        ‖iteratedFDeriv ℝ j (fun y => A y a') x‖ ≤ C₀ * S :=
      (h₀ f hf₀ x hx a' j hj).trans (mul_le_mul_of_nonneg_left
        (coordinateCovariantSum_mono b Γ (by omega : m + q ≤ m + (q + 1)) f x) hC₀)
    by_cases hkq : k ≤ q
    · exact (hb₀ a k hkq).trans (mul_le_mul_of_nonneg_right
        (by dsimp [C]; exact le_add_of_nonneg_right (by positivity)) hS)
    have hk' : k = q + 1 := by omega
    subst k
    have hdir (i : Idx) :
        ‖iteratedFDeriv ℝ q (fun y => fderiv ℝ (fun z => A z a) y (b i)) x‖ ≤ H * S := by
      let a' : Fin (0 + (m + 1)) → Idx := Fin.cons i a
      let R := fun y => coordinateIterate b Γ
        (fun z (_ : Fin 0 → Idx) => f z) (m + 1) y a'
      let P := fun (j : Fin (0 + m)) (l : Idx) (y : E) =>
        Γ y i (a j) l * A y (Function.update a j l)
      have hR : ContDiffOn ℝ q R U :=
        contDiffOn_coordinateIterate hU b Γ _ (m + 1) q
          (fun i j k => (hΓ i j k).of_le (by simp)) (fun _ => hf₁) a'
      have hRb : ‖iteratedFDeriv ℝ q R x‖ ≤ C₁ * S := by
        simpa only [Nat.add_assoc, Nat.add_comm 1 q] using h₁ f hf₁ x hx a' q le_rfl
      have hP (j : Fin (0 + m)) (l : Idx) : ContDiffOn ℝ q (P j l) U :=
        ((hΓ i (a j) l).of_le (by simp)).mul
          ((hA (Function.update a j l)).of_le (by simp))
      have hPb (j : Fin (0 + m)) (l : Idx) :
          ‖iteratedFDeriv ℝ q (P j l) x‖ ≤ (2 : ℝ) ^ q * B * (C₀ * S) :=
        norm_product_jet_le_of_bounds hU ((hΓ i (a j) l).of_le (by simp))
          ((hA (Function.update a j l)).of_le (by simp)) (hKU hx) le_rfl hB
          (mul_nonneg hC₀ hS) (fun d hd => hb (i, a j, l) d hd x hx)
          (fun d hd => hb₀ (Function.update a j l) d hd)
      have hPsum (j : Fin (0 + m)) : ContDiffOn ℝ q (fun y => ∑ l, P j l y) U :=
        ContDiffOn.sum (fun l _ => hP j l)
      have hPsum' : ContDiffOn ℝ q (fun y => ∑ j, ∑ l, P j l y) U :=
        ContDiffOn.sum (fun j _ => hPsum j)
      have hs := norm_iteratedFDeriv_sum_le_of_bound
        (fun j => (hPsum j).contDiffAt (hU.mem_nhds (hKU hx)))
        (fun j => norm_iteratedFDeriv_sum_le_of_bound
          (fun l => (hP j l).contDiffAt (hU.mem_nhds (hKU hx))) (hPb j))
      have he : (fun y => fderiv ℝ (fun z => A z a) y (b i)) =
          R + (fun y => ∑ j, ∑ l, P j l y) := by
        funext y
        have h := coordinateIterate_succ b Γ (fun z (_ : Fin 0 → Idx) => f z) m y a'
        change R y = fderiv ℝ (fun z => A z a) y (b i) - ∑ j, ∑ l, P j l y at h
        exact eq_add_of_sub_eq h.symm
      rw [he, iteratedFDeriv_add_apply (hR.contDiffAt (hU.mem_nhds (hKU hx)))
        (hPsum'.contDiffAt (hU.mem_nhds (hKU hx)))]
      apply (norm_add_le _ _).trans
      apply (add_le_add hRb hs).trans_eq
      simp only [Fintype.card_fin, Nat.zero_add, H]
      ring
    have htop : ‖iteratedFDeriv ℝ (q + 1) (fun y => A y a) x‖ ≤ D * (H * S * V ^ q) := by
      apply hd _ _ (mul_nonneg (mul_nonneg hH hS) (pow_nonneg hV _))
      intro c
      have hc : ContDiffOn ℝ q (fderiv ℝ (fun y => A y a)) U :=
        (hA a).fderiv_of_isOpen hU (by simp)
      have he := iteratedFDerivWithin_clm_apply_const_apply hU.uniqueDiffOn hc
        (i := q) le_rfl (hKU hx) (u := b (c (Fin.last q)))
        (m := fun j => b (c j.castSucc))
      simp only [iteratedFDerivWithin_of_isOpen _ hU (hKU hx)] at he
      rw [iteratedFDeriv_succ_apply_right]
      change ‖iteratedFDeriv ℝ q (fderiv ℝ (fun y => A y a)) x
        (fun j => b (c j.castSucc)) (b (c (Fin.last q)))‖ ≤ _
      rw [← he]
      exact (ContinuousMultilinearMap.le_opNorm _ _).trans
        (mul_le_mul (hdir _) (by
          simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => norm_nonneg _)
            (fun (j : Fin q) _ => hv (c j.castSucc)))
          (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (mul_nonneg hH hS))
    apply htop.trans
    dsimp [C]
    nlinarith [mul_nonneg hC₀ hS]

end FiniteCovariantComponents
