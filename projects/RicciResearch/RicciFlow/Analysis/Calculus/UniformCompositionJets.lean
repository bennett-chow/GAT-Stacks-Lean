/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SmoothProductJetContinuity
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Uniform finite-jet bounds for multiplication and composition

Compact parameter sets and observation cores supply a constant before the
input function is chosen. The estimate is linear in the actual input jet bound
and uses no derivative above the prescribed finite order.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Set
open scoped ContDiff Topology

variable {P E F : Type*} [TopologicalSpace P] [CompactSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [CompactSpace P] in
/-- Multiplication and postcomposition preserve joint continuity of the actual
finite spatial jets on the original open domain. Parameters need no smoothness. -/
theorem continuousOn_iteratedFDeriv_mul_comp_of_le
    (m : ℕ) {U : Set E} (hU : IsOpen U) {W : Set F} (hW : IsOpen W)
    (A : P → E → ℝ) (Y : P → E → F)
    (hA : ∀ p, ContDiffOn ℝ m (A p) U)
    (hY : ∀ p, ContDiffOn ℝ m (Y p) U) (hYW : ∀ p, MapsTo (Y p) U W)
    (hAj : ∀ q ≤ m, ContinuousOn
      (fun z : P × E => iteratedFDeriv ℝ q (A z.1) z.2) (univ ×ˢ U))
    (hYj : ∀ q ≤ m, ContinuousOn
      (fun z : P × E => iteratedFDeriv ℝ q (Y z.1) z.2) (univ ×ˢ U))
    {φ : F → ℝ} (hφ : ContDiffOn ℝ m φ W) {q : ℕ} (hq : q ≤ m) :
    ContinuousOn (fun z : P × E =>
      iteratedFDeriv ℝ q (fun x => A z.1 x * φ (Y z.1 x)) z.2) (univ ×ˢ U) := by
  have hAj' (j : ℕ) (hj : (j : ℕ∞) ≤ m) : Continuous
      (fun z : P × U => iteratedFDerivWithin ℝ j (A z.1) U z.2) := by
    have h := (hAj j (by exact_mod_cast hj)).comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z : P × U => ⟨mem_univ _, z.2.property⟩)
    convert h using 1
    funext z
    exact iteratedFDerivWithin_of_isOpen j hU z.2.property
  have hYj' (j : ℕ) (hj : (j : ℕ∞) ≤ m) : Continuous
      (fun z : P × U => iteratedFDerivWithin ℝ j (Y z.1) U z.2) := by
    have h := (hYj j (by exact_mod_cast hj)).comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z : P × U => ⟨mem_univ _, z.2.property⟩)
    convert h using 1
    funext z
    exact iteratedFDerivWithin_of_isOpen j hU z.2.property
  have hcomp (j : ℕ) (hj : (j : ℕ∞) ≤ m) :=
    continuous_iteratedFDerivWithin_comp_left_of_le (m : ℕ∞) hU hW hφ hY hYW hYj' j hj
  have hmul := continuous_iteratedFDerivWithin_mul_of_le (m : ℕ∞) hU hA
    (fun p => hφ.comp (hY p) (hYW p)) hAj' hcomp q (by exact_mod_cast hq)
  rw [continuousOn_iff_continuous_domRestrict]
  have hmap : Continuous (fun z : (univ : Set P) ×ˢ U =>
      (z.val.1, (⟨z.val.2, z.property.2⟩ : U))) := by fun_prop
  convert hmul.comp hmap using 1
  funext z
  exact (iteratedFDerivWithin_of_isOpen q hU z.property.2).symm

/-- Actual compact families of multipliers and maps give one constant for
all scalar inputs with bounded jets on the actual compact image. Only the same
finite order of input differentiability is required. -/
theorem exists_uniform_mul_comp_jet_bound
    (m : ℕ) {U : Set E} (hU : IsOpen U) {W : Set F} (hW : IsOpen W)
    (A : P → E → ℝ) (Y : P → E → F)
    (hA : ∀ p, ContDiffOn ℝ m (A p) U)
    (hY : ∀ p, ContDiffOn ℝ m (Y p) U) (hYW : ∀ p, MapsTo (Y p) U W)
    (hAj : ∀ q ≤ m, ContinuousOn
      (fun z : P × E => iteratedFDeriv ℝ q (A z.1) z.2) (univ ×ˢ U))
    (hYj : ∀ q ≤ m, ContinuousOn
      (fun z : P × E => iteratedFDeriv ℝ q (Y z.1) z.2) (univ ×ˢ U))
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : F → ℝ, ContDiffOn ℝ m φ W →
      ∀ B : ℝ, 0 ≤ B →
      (∀ y ∈ (fun z : P × E => Y z.1 z.2) '' (univ ×ˢ K), ∀ q : ℕ, q ≤ m →
        ‖iteratedFDeriv ℝ q φ y‖ ≤ B) →
      ∀ p x, x ∈ K → ∀ q : ℕ, q ≤ m →
        ‖iteratedFDeriv ℝ q (fun y => A p y * φ (Y p y)) x‖ ≤ C * B := by
  classical
  have hb (q : Fin (m + 1)) : ∃ C : ℝ, ∀ z ∈ (univ : Set P) ×ˢ K,
      ‖iteratedFDeriv ℝ q (A z.1) z.2‖ + ‖iteratedFDeriv ℝ q (Y z.1) z.2‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_univ.prod hK).exists_bound_of_continuousOn
      (((hAj q (by omega)).norm.add (hYj q (by omega)).norm).mono
        (fun _ hz => ⟨hz.1, hKU hz.2⟩))
    refine ⟨C, ?_⟩
    intro z hz
    have h := hC z hz
    simp only [Pi.add_apply, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  choose c hc using hb
  let M : ℝ := 1 + ∑ q : Fin (m + 1), max 0 (c q)
  have hM : 1 ≤ M := by
    have hsum := Finset.sum_nonneg (fun q (_ : q ∈ (Finset.univ : Finset (Fin (m + 1)))) =>
      le_max_left 0 (c q))
    dsimp only [M]
    linarith
  have hMn : 0 ≤ M := le_trans zero_le_one hM
  have hbound (p : P) (x : E) (hx : x ∈ K) (q : ℕ) (hq : q ≤ m) :
      ‖iteratedFDeriv ℝ q (A p) x‖ ≤ M ∧ ‖iteratedFDeriv ℝ q (Y p) x‖ ≤ M := by
    let k : Fin (m + 1) := ⟨q, by omega⟩
    have h := hc k (p, x) ⟨mem_univ p, hx⟩
    have hsingle := Finset.single_le_sum (f := fun i : Fin (m + 1) => max 0 (c i))
      (fun _ _ => le_max_left _ _) (Finset.mem_univ k)
    have hcm : c k ≤ M := by dsimp only [M]; linarith [le_max_right 0 (c k)]
    change ‖iteratedFDeriv ℝ q (A p) x‖ + ‖iteratedFDeriv ℝ q (Y p) x‖ ≤ c k at h
    constructor <;> linarith [norm_nonneg (iteratedFDeriv ℝ q (A p) x),
      norm_nonneg (iteratedFDeriv ℝ q (Y p) x)]
  let T : ℝ := m.factorial * M ^ m
  have hT : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hMn _)
  refine ⟨(2 : ℝ) ^ m * M * T, by positivity, ?_⟩
  intro φ hφ B hB hBj p x hx q hq
  have hxU := hKU hx
  have hcomp (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (φ ∘ Y p) x‖ ≤ T * B := by
    have h := norm_iteratedFDerivWithin_comp_le hφ (hY p) (by exact_mod_cast hj)
      hW.uniqueDiffOn hU.uniqueDiffOn (hYW p) hxU
      (C := B) (D := M)
      (fun i hi => by
        rw [iteratedFDerivWithin_of_isOpen i hW (hYW p hxU)]
        exact hBj _ ⟨(p, x), ⟨mem_univ p, hx⟩, rfl⟩ i (hi.trans hj))
      (fun i hi hij => by
        rw [iteratedFDerivWithin_of_isOpen i hU hxU]
        exact (hbound p x hx i (hij.trans hj)).2.trans (le_self_pow₀ hM (by omega)))
    rw [iteratedFDerivWithin_of_isOpen j hU hxU] at h
    have hcoef : (j.factorial : ℝ) * M ^ j ≤ T :=
      mul_le_mul (by exact_mod_cast Nat.factorial_le hj) (pow_le_pow_right₀ hM hj)
        (pow_nonneg hMn _) (Nat.cast_nonneg _)
    calc
      _ ≤ j.factorial * B * M ^ j := h
      _ = ((j.factorial : ℝ) * M ^ j) * B := by ring
      _ ≤ T * B := mul_le_mul_of_nonneg_right hcoef hB
  have hprod := norm_iteratedFDerivWithin_mul_le (hA p) (hφ.comp (hY p) (hYW p))
    hU.uniqueDiffOn hxU (by exact_mod_cast hq)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hxU] at hprod
  have hchoose : (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ)) = (2 : ℝ) ^ q := by
    exact_mod_cast Nat.sum_range_choose q
  calc
    _ ≤ ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (A p) x‖ * ‖iteratedFDeriv ℝ (q - i) (φ ∘ Y p) x‖ := hprod
    _ ≤ ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * M * (T * B) := by
      apply Finset.sum_le_sum
      intro i hi
      have him : i ≤ m := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hq
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hbound p x hx i him).1 (Nat.cast_nonneg _))
        (hcomp (q - i) ((Nat.sub_le q i).trans hq))
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMn)
    _ = (2 : ℝ) ^ q * M * T * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, hchoose]
      ring
    _ ≤ (2 : ℝ) ^ m * M * T * B := by
      gcongr
      norm_num
    _ = ((2 : ℝ) ^ m * M * T) * B := rfl
