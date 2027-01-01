/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.FiniteJetBounds
import RicciFlow.Analysis.Calculus.PartialDerivative.FiniteRegularity

/-!
# Finite jet bounds for coordinate differential operators

The operator is the actual sum of second, first, and zeroth coordinate
derivatives. Bounds retain the actual coordinate basis norms and use exactly
two more derivatives of the scalar input.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff BigOperators
open DifferentialGeometry.Tensor.Coordinates

namespace DifferentialGeometry.Analysis.Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A scalar second-order differential operator in the fixed coordinate basis. -/
def coordinateSecondOrderOperator
    (a : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (b : Fin (Module.finrank ℝ E) → E → ℝ) (c u : E → ℝ) : E → ℝ := fun x =>
  (∑ i, ∑ j, a i j x * partialDeriv i (partialDeriv j u) x) +
    (∑ i, b i x * partialDeriv i u x) + c x * u x

/-- Differences of coefficient families give the difference of the actual
coordinate operators on the same scalar input. -/
theorem coordinateSecondOrderOperator_sub_coefficients
    (a a' : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (b b' : Fin (Module.finrank ℝ E) → E → ℝ) (c c' u : E → ℝ) (x : E) :
    coordinateSecondOrderOperator (fun i j y => a i j y - a' i j y)
      (fun i y => b i y - b' i y) (fun y => c y - c' y) u x =
      coordinateSecondOrderOperator a b c u x - coordinateSecondOrderOperator a' b' c' u x := by
  simp only [coordinateSecondOrderOperator, sub_mul, Finset.sum_sub_distrib]
  ring

/-- The coordinate expression loses exactly two finite derivatives. -/
theorem contDiffOn_coordinateSecondOrderOperator
    {s : Set E} (hs : IsOpen s) (m : ℕ)
    {a : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ}
    {b : Fin (Module.finrank ℝ E) → E → ℝ} {c u : E → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ m (a i j) s)
    (hb : ∀ i, ContDiffOn ℝ m (b i) s) (hc : ContDiffOn ℝ m c s)
    (hu : ContDiffOn ℝ (m + 2) u s) :
    ContDiffOn ℝ m (coordinateSecondOrderOperator a b c u) s := by
  have hfirst (i : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ (m + 1) (partialDeriv i u) s := by
    apply contDiffOn_partialDeriv_of_isOpen hs (m + 1)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two]
      using hu
  exact ((ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (ha i j).mul (contDiffOn_partialDeriv_of_isOpen hs m (hfirst j) i)).add
    (ContDiffOn.sum fun i _ => (hb i).mul ((hfirst i).of_le (by simp)))).add
      (hc.mul (hu.of_le (by simp)))

/-- The fixed basis cost for a second-order scalar coordinate operator. -/
def coordinateSecondOrderJetConstant (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (m : ℕ) : ℝ :=
  (2 : ℝ) ^ m * ((∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E), ‖chartModelBasis E i‖ * ‖chartModelBasis E j‖) +
    (∑ i : Fin (Module.finrank ℝ E), ‖chartModelBasis E i‖) + 1)

/-- The basis cost is nonnegative, including in dimension zero. -/
theorem coordinateSecondOrderJetConstant_nonneg (m : ℕ) :
    0 ≤ coordinateSecondOrderJetConstant E m := by
  unfold coordinateSecondOrderJetConstant
  positivity

/-- A quantitative C^(m+2) to C^m estimate on the same point of the same open
coordinate domain. The coefficient bound C remains a separate factor. -/
theorem norm_iteratedFDeriv_coordinateSecondOrderOperator_le
    {s : Set E} (hs : IsOpen s) (m : ℕ)
    {a : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ}
    {b : Fin (Module.finrank ℝ E) → E → ℝ} {c u : E → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ m (a i j) s)
    (hb : ∀ i, ContDiffOn ℝ m (b i) s) (hc : ContDiffOn ℝ m c s)
    (hu : ContDiffOn ℝ (m + 2) u s) {x : E} (hx : x ∈ s)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (haj : ∀ i j q, q ≤ m → ‖iteratedFDeriv ℝ q (a i j) x‖ ≤ C)
    (hbj : ∀ i q, q ≤ m → ‖iteratedFDeriv ℝ q (b i) x‖ ≤ C)
    (hcj : ∀ q, q ≤ m → ‖iteratedFDeriv ℝ q c x‖ ≤ C)
    (huj : ∀ q, q ≤ m + 2 → ‖iteratedFDeriv ℝ q u x‖ ≤ B)
    (q : ℕ) (hq : q ≤ m) :
    ‖iteratedFDeriv ℝ q (coordinateSecondOrderOperator a b c u) x‖ ≤
      coordinateSecondOrderJetConstant E m * C * B := by
  classical
  have hfirst (i : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ (m + 1) (partialDeriv i u) s := by
    apply contDiffOn_partialDeriv_of_isOpen hs (m + 1)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two]
      using hu
  have hsecond (i j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ m (partialDeriv i (partialDeriv j u)) s :=
    contDiffOn_partialDeriv_of_isOpen hs m (hfirst j) i
  have hfirst_bound (i : Fin (Module.finrank ℝ E)) (r : ℕ) (hr : r ≤ m) :
      ‖iteratedFDeriv ℝ r (partialDeriv i u) x‖ ≤ ‖chartModelBasis E i‖ * B := by
    have hh := norm_iteratedFDerivWithin_partialDeriv_le_of_contDiffOn hs r
      (hu.of_le (by exact_mod_cast (show r + 1 ≤ m + 2 by omega))) i hx
    simp only [iteratedFDerivWithin_of_isOpen _ hs hx] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (huj (r + 1) (by omega)) (norm_nonneg _))
  have hsecond_bound (i j : Fin (Module.finrank ℝ E)) (r : ℕ) (hr : r ≤ m) :
      ‖iteratedFDeriv ℝ r (partialDeriv i (partialDeriv j u)) x‖ ≤
        (‖chartModelBasis E i‖ * ‖chartModelBasis E j‖) * B := by
    have hh := norm_iteratedFDerivWithin_two_partialDeriv_le_of_contDiffOn hs r
      (hu.of_le (by exact_mod_cast (show r + 2 ≤ m + 2 by omega))) i j hx
    simp only [iteratedFDerivWithin_of_isOpen _ hs hx] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (huj (r + 2) (by omega)) (by positivity))
  let A : E → ℝ := fun y => ∑ i, ∑ j, a i j y * partialDeriv i (partialDeriv j u) y
  let D : E → ℝ := fun y => ∑ i, b i y * partialDeriv i u y
  let Z : E → ℝ := fun y => c y * u y
  have hA : ContDiffOn ℝ m A s := ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (ha i j).mul (hsecond i j)
  have hD : ContDiffOn ℝ m D s := ContDiffOn.sum fun i _ =>
    (hb i).mul ((hfirst i).of_le (by simp))
  have hZ : ContDiffOn ℝ m Z s := hc.mul (hu.of_le (by simp))
  have hA_bound : ‖iteratedFDeriv ℝ q A x‖ ≤
      ∑ i, ∑ j, (2 : ℝ) ^ m * C * ((‖chartModelBasis E i‖ * ‖chartModelBasis E j‖) * B) := by
    apply norm_iteratedFDeriv_sum_le_of_bounds hs q Finset.univ
      (fun i _ => (ContDiffOn.sum fun j _ => (ha i j).mul (hsecond i j)).of_le
        (by exact_mod_cast hq)) hx
    intro i _
    apply norm_iteratedFDeriv_sum_le_of_bounds hs q Finset.univ
      (fun j _ => ((ha i j).mul (hsecond i j)).of_le (by exact_mod_cast hq)) hx
    intro j _
    exact norm_iteratedFDeriv_mul_le_of_jet_bounds hs m (ha i j) (hsecond i j) hx hC
      (by positivity) (haj i j) (hsecond_bound i j) q hq
  have hD_bound : ‖iteratedFDeriv ℝ q D x‖ ≤
      ∑ i, (2 : ℝ) ^ m * C * (‖chartModelBasis E i‖ * B) := by
    apply norm_iteratedFDeriv_sum_le_of_bounds hs q Finset.univ
      (fun i _ => ((hb i).mul ((hfirst i).of_le (by simp))).of_le
        (by exact_mod_cast hq)) hx
    intro i _
    exact norm_iteratedFDeriv_mul_le_of_jet_bounds hs m (hb i)
      ((hfirst i).of_le (by simp)) hx hC (by positivity) (hbj i) (hfirst_bound i) q hq
  have hZ_bound : ‖iteratedFDeriv ℝ q Z x‖ ≤ (2 : ℝ) ^ m * C * B :=
    norm_iteratedFDeriv_mul_le_of_jet_bounds hs m hc (hu.of_le (by simp)) hx hC hB hcj
      (fun r hr => huj r (by omega)) q hq
  have hAm := ((hA.contDiffAt (hs.mem_nhds hx)).of_le
    (show (q : ℕ∞ω) ≤ m by exact_mod_cast hq))
  have hDm := ((hD.contDiffAt (hs.mem_nhds hx)).of_le
    (show (q : ℕ∞ω) ≤ m by exact_mod_cast hq))
  have hZm := ((hZ.contDiffAt (hs.mem_nhds hx)).of_le
    (show (q : ℕ∞ω) ≤ m by exact_mod_cast hq))
  change ‖iteratedFDeriv ℝ q (fun y => A y + D y + Z y) x‖ ≤ _
  rw [fun_iteratedFDeriv_add_apply (hAm.add hDm) hZm,
    fun_iteratedFDeriv_add_apply hAm hDm]
  calc
    _ ≤ (‖iteratedFDeriv ℝ q A x‖ + ‖iteratedFDeriv ℝ q D x‖) +
        ‖iteratedFDeriv ℝ q Z x‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hA_bound hD_bound) hZ_bound
    _ = coordinateSecondOrderJetConstant E m * C * B := by
      simp only [coordinateSecondOrderJetConstant, mul_add, add_mul, Finset.mul_sum,
        Finset.sum_mul, mul_one]
      simp only [mul_assoc, mul_left_comm, mul_comm]

end DifferentialGeometry.Analysis.Calculus
