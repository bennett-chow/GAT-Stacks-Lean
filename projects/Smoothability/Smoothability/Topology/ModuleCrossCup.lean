/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCrossProduct
public import Mathlib.Algebra.CharP.Two

/-! # Projection cup actions on original external products -/

public section

noncomputable section
namespace Smoothability
variable (k : Type) [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Cupping on the left by the first projection acts on the first factor of the actual cross. -/
theorem singularModuleCup_fst_cross (p q r m t n : ℕ)
    (hqr : q + r = m) (hpq : p + q = t) (hpm : p + m = n) (htr : t + r = n)
    (a : singularModuleCohomology k p X) (b : singularModuleCohomology k q X)
    (c : singularModuleCohomology k r Y) :
    singularModuleCup k p m n hpm
      (singularModuleCohomologyMap k p (ContinuousMap.fst : C(X × Y, X)) a)
      (singularModuleCross k q r m hqr b c) =
    singularModuleCross k t r n htr (singularModuleCup k p q t hpq a b) c := by
  simp only [singularModuleCross_apply, singularModuleCohomologyMap_cup]
  exact (singularModuleCup_assoc k hpq htr hqr hpm _ _ _).symm

/-- The original mod-two singular cup product commutes in all degrees. -/
theorem singularModuleCup_comm_modTwo {p q n : ℕ} (h : p + q = n)
    (a : singularModuleCohomology (ZMod 2) p X) (b : singularModuleCohomology (ZMod 2) q X) :
    singularModuleCup (ZMod 2) q p n (by omega) b a =
      singularModuleCup (ZMod 2) p q n h a b := by
  have he := singularModuleCup_gradedComm (ZMod 2) h a b
  rw [← Int.cast_smul_eq_zsmul (ZMod 2)] at he
  simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one, ZMod.neg_eq_self_mod_two,
    one_pow, one_smul] using he

/-- Modulo two, the second projection cup action acts on the second factor of the actual cross. -/
theorem singularModuleCup_snd_cross_modTwo (p q r m t n : ℕ)
    (hqr : q + r = m) (hpr : p + r = t) (hpm : p + m = n) (hqt : q + t = n)
    (a : singularModuleCohomology (ZMod 2) p Y) (b : singularModuleCohomology (ZMod 2) q X)
    (c : singularModuleCohomology (ZMod 2) r Y) :
    singularModuleCup (ZMod 2) p m n hpm
      (singularModuleCohomologyMap (ZMod 2) p (ContinuousMap.snd : C(X × Y, Y)) a)
      (singularModuleCross (ZMod 2) q r m hqr b c) =
    singularModuleCross (ZMod 2) q t n hqt b (singularModuleCup (ZMod 2) p r t hpr a c) := by
  simp only [singularModuleCross_apply, singularModuleCohomologyMap_cup]
  rw [← singularModuleCup_assoc (ZMod 2) (rfl : p + q = p + q)
    (show p + q + r = n by omega) hqr hpm]
  rw [singularModuleCup_comm_modTwo (show q + p = p + q by omega)]
  exact singularModuleCup_assoc (ZMod 2) (show q + p = p + q by omega)
    (show p + q + r = n by omega) hpr hqt _ _ _

end Smoothability
