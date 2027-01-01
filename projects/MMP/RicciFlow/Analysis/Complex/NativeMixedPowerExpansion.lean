/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.MixedPowerTranspose
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.SubtypeRestriction

/-!
# Exact native mixed powers and original open restriction

Finite monomials, power concatenation and restriction preserve the original
unnormalized smooth forms, including the degree-zero unit.
-/
noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold.PotentialCurrent ComplexManifold.PotentialCurrent.PositivityStokes
open scoped Manifold ContDiff
open ComplexManifold.MixedPowerTranspose
namespace ComplexManifold.NativeMixedPowerExpansion
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold

private def twoMul (S : Form E M 2) {k : ℕ} :
    Form E M (2 * k) →ₗ[ℝ] Form E M (2 * (k + 1)) where
  toFun T := castForm (by omega) (wedge S T)
  map_add' A B := by rw [wedge_add, castForm_add]
  map_smul' c A := by
    change castForm _ (wedge S (c • A)) = c • castForm _ (wedge S A)
    rw [wedge_smul, castForm_smul]

private theorem cast_assoc {a b c N : ℕ} (h : a + b + c = N)
    (A : Form E M a) (B : Form E M b) (T : Form E M c) :
    castForm h (wedge (wedge A B) T) =
      castForm (by omega) (wedge A (wedge B T)) := by
  have he := wedge_assoc A B T
  change castForm (by omega : a + (b + c) = a + b + c)
    (wedge A (wedge B T)) = wedge (wedge A B) T at he
  rw [← he, castForm_castForm]

private theorem even_comm {p q : ℕ} (A : Form E M (2 * p)) (B : Form E M q) :
    wedge A B = castForm (by omega) (wedge B A) := by
  have he := wedge_comm A B
  have hs : (-1 : ℝ) ^ (2 * p * q) = 1 := by
    rw [Nat.mul_assoc, pow_mul]
    norm_num
  rw [hs, one_smul] at he
  exact he

/-- Original unnormalized wedge powers concatenate exactly. -/
theorem formWedgePow_add (A : Form E M 2) (p q : ℕ) :
    castForm (by omega : 2 * p + 2 * q = 2 * (p + q))
      (wedge (formWedgePow A p) (formWedgePow A q)) = formWedgePow A (p + q) := by
  induction q with
  | zero => simp only [Nat.add_zero, formWedgePow, castForm_rfl, wedge_oneForm]
  | succ q ih =>
    simp only [Nat.add_succ]
    rw [formWedgePow, castForm_wedge_right, castForm_castForm,
      ← cast_assoc (by omega), even_comm (formWedgePow A p) A,
      castForm_wedge_left, castForm_castForm, cast_assoc]
    conv_rhs => rw [formWedgePow]
    rw [← ih, castForm_wedge_right, castForm_castForm]

private theorem one_wedge {k : ℕ} (T : Form E M k) :
    castForm (by omega : 0 + k = k) (wedge (oneForm E M) T) = T := by
  have h := wedge_comm (oneForm E M) T
  simp only [zero_mul, pow_zero, one_smul, wedge_oneForm] at h
  change wedge (oneForm E M) T = castForm (by omega : k = 0 + k) T at h
  rw [h, castForm_castForm, castForm_rfl]

private theorem wedge_power_cast_congr {a q r N : ℕ} (hq : q = r)
    (h : a + 2 * q = N) (h' : a + 2 * r = N) (A : Form E M a) (W : Form E M 2) :
    castForm h (wedge A (formWedgePow W q)) =
      castForm h' (wedge A (formWedgePow W r)) := by
  subst r
  rfl

/-- The recursive mixed sum is the finite sum of its original monomials. -/
theorem mixedPowerSum_eq_sum (S W : Form E M 2) (k : ℕ) :
    mixedPowerSum S W k = ∑ l : Fin (k + 1),
      castForm (by have := l.isLt; omega : 2 * l.val + 2 * (k - l.val) = 2 * k)
        (wedge (formWedgePow S l.val) (formWedgePow W (k - l.val))) := by
  induction k with
  | zero => simp [mixedPowerSum, formWedgePow, wedge_oneForm, castForm_rfl]
  | succ k ih =>
    change formWedgePow W (k + 1) + twoMul S (mixedPowerSum S W k) = _
    rw [ih, map_sum]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, formWedgePow.eq_1,
      castForm_rfl, one_wedge]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    simp only [Fin.val_succ]
    have he : k + 1-(l.val + 1) = k - l.val := by omega
    have hh : l.succ.val = l.val + 1 := rfl
    rw [wedge_power_cast_congr he _ (by have := l.isLt; omega)]
    simp only [formWedgePow.eq_2]
    change castForm _ (wedge S (castForm _
      (wedge (formWedgePow S l.val) (formWedgePow W (k - l.val))))) = _
    rw [castForm_wedge_right, castForm_castForm, castForm_wedge_left,
      castForm_castForm, cast_assoc]

private theorem one_pullback (U : TopologicalSpace.Opens M) :
    pullback (Subtype.val : U → M) contMDiff_subtype_val (oneForm E M) = oneForm E U := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

/-- Original wedge powers commute with the actual open inclusion. -/
theorem formWedgePow_pullback_subtypeVal (U : TopologicalSpace.Opens M)
    (A : Form E M 2) (k : ℕ) :
    formWedgePow (pullback (Subtype.val : U → M) contMDiff_subtype_val A) k =
      pullback (Subtype.val : U → M) contMDiff_subtype_val (formWedgePow A k) := by
  induction k with
  | zero => simp only [formWedgePow, castForm_rfl, one_pullback]
  | succ k ih =>
    simp only [formWedgePow, ← castForm_pullback_subtypeVal, pullback_wedge, ih]

/-- The actual mixed sum commutes with the same open inclusion. -/
theorem mixedPowerSum_pullback_subtypeVal (U : TopologicalSpace.Opens M)
    (S W : Form E M 2) (k : ℕ) :
    mixedPowerSum
      (pullback (Subtype.val : U → M) contMDiff_subtype_val S)
      (pullback (Subtype.val : U → M) contMDiff_subtype_val W) k =
      pullback (Subtype.val : U → M) contMDiff_subtype_val (mixedPowerSum S W k) := by
  induction k with
  | zero => simp only [mixedPowerSum, castForm_rfl, one_pullback]
  | succ k ih =>
    simp only [mixedPowerSum, formWedgePow_pullback_subtypeVal,
      pullback_add, ← castForm_pullback_subtypeVal, pullback_wedge, ih]

end ComplexManifold.NativeMixedPowerExpansion
