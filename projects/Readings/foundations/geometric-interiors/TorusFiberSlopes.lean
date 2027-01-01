/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Ring

/-! # Circle fibers on a common boundary torus

A primitive integer pair gives an embedded straight circle in the torus.
For arbitrary translates, a nonzero determinant counts the intersection points.
-/

set_option autoImplicit false
noncomputable section

open Function Set

namespace RicciFlow.Geometrization.TorusFiberSlopes

abbrev Torus := Circle × Circle
abbrev Slope := ℤ × ℤ

/-- The parametrized circle with the two specified integer windings. -/
def direction (u : Slope) (t : Circle) : Torus := (t ^ u.1, t ^ u.2)

/-- The straight circle through the marked point with the indicated slope. -/
def fiber (a : Torus) (u : Slope) : Set Torus := range fun t : Circle => a * direction u t

/-- The signed intersection of two winding columns in oriented coordinates. -/
def determinant (u v : Slope) : ℤ := u.1 * v.2 - u.2 * v.1

/-- This character is constant along circles of slope v. -/
def transverse (v : Slope) (z : Torus) : Circle := z.1 ^ v.2 / z.2 ^ v.1

private theorem transverse_mul (v : Slope) (x y : Torus) :
    transverse v (x * y) = transverse v x * transverse v y := by
  simp only [transverse, Prod.fst_mul, Prod.snd_mul, mul_zpow, div_eq_mul_inv, mul_inv_rev]
  ac_rfl

theorem transverse_direction (u v : Slope) (t : Circle) :
    transverse v (direction u t) = t ^ determinant u v := by
  simp [transverse, direction, determinant, zpow_sub, zpow_mul, div_eq_mul_inv]

private theorem recover_parameter {u : Slope} {j k : ℤ} (h : j * u.1 + k * u.2 = 1)
    (t : Circle) : (direction u t).1 ^ j * (direction u t).2 ^ k = t := by
  change (t ^ u.1) ^ j * (t ^ u.2) ^ k = t
  rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm u.1 j, mul_comm u.2 k, h, zpow_one]

/-- Coprime windings ensure each point of the fiber is reached only once. -/
theorem direction_injective {u : Slope} (hu : IsCoprime u.1 u.2) : Injective (direction u) := by
  obtain ⟨j,k,h⟩ := hu
  intro t s eq
  rw [← recover_parameter h t, ← recover_parameter h s, eq]

private theorem transverse_eq_one_iff {v : Slope} (hv : IsCoprime v.1 v.2) (z : Torus) :
    transverse v z = 1 ↔ ∃ t, direction v t = z := by
  constructor
  · intro eq
    obtain ⟨j,k,h⟩ := hv
    have powers : z.1 ^ v.2 = z.2 ^ v.1 := div_eq_one.mp eq
    refine ⟨z.1 ^ j * z.2 ^ k, Prod.ext ?_ ?_⟩
    · change (z.1 ^ j * z.2 ^ k) ^ v.1 = z.1
      have off : (z.2 ^ k) ^ v.1 = (z.1 ^ v.2) ^ k := by
        rw [powers, ← zpow_mul, ← zpow_mul, mul_comm k v.1]
      rw [mul_zpow, off, ← zpow_mul, ← zpow_mul, mul_comm v.2 k, ← zpow_add, h, zpow_one]
    · change (z.1 ^ j * z.2 ^ k) ^ v.2 = z.2
      rw [mul_zpow, ← zpow_mul, mul_comm j v.2, zpow_mul, powers, ← zpow_mul,
        mul_comm v.1 j, ← zpow_mul, ← zpow_add, h, zpow_one]
  · rintro ⟨t,rfl⟩
    simp [transverse_direction, determinant, mul_comm v.1 v.2]

/-- A transverse coordinate identifies every fiber, including every translate. -/
theorem mem_fiber_iff {v : Slope} (hv : IsCoprime v.1 v.2) (b z : Torus) :
    z ∈ fiber b v ↔ transverse v z = transverse v b := by
  constructor
  · rintro ⟨t,rfl⟩
    simp [transverse_mul, transverse_direction, determinant, mul_comm v.1 v.2]
  · intro eq
    have hx : b * (b⁻¹ * z) = z := by simp
    have one : transverse v (b⁻¹ * z) = 1 := by
      apply mul_left_cancel (a := transverse v b)
      rw [← transverse_mul, hx, mul_one, eq]
    obtain ⟨t, ht⟩ := (transverse_eq_one_iff hv _).mp one
    exact ⟨t, (congrArg (b * ·) ht).trans hx⟩

private theorem surjective_power {n : ℤ} (hn : n ≠ 0) : Surjective (fun t : Circle => t ^ n) := by
  intro z
  obtain ⟨θ,rfl⟩ := Circle.exp_surjective z
  refine ⟨Circle.exp (θ / n), ?_⟩
  change Circle.exp (θ / (n : ℝ)) ^ n = Circle.exp θ
  rw [← Circle.exp_intCast_mul, mul_comm, div_mul_cancel₀ _ (by exact_mod_cast hn : (n : ℝ) ≠ 0)]

private theorem count_unit_powers {n : ℤ} (hn : n ≠ 0) :
    Nat.card {t : Circle // t ^ n = 1} = n.natAbs := by
  have convertPower (t : Circle) : t ^ n = 1 ↔ t ^ n.natAbs = 1 := by
    cases n <;> simp [zpow_negSucc]
  have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr hn⟩
  let e : {t : Circle // t ^ n = 1} ≃ rootsOfUnity n.natAbs Circle := {
    toFun t := rootsOfUnity.mkOfPowEq t.val ((convertPower t.val).mp t.property)
    invFun r := ⟨r.val,(convertPower r.val).mpr ((mem_rootsOfUnity' n.natAbs r.val).mp r.property)⟩
    left_inv _ := rfl
    right_inv r := Subtype.ext (Units.ext rfl) }
  exact (Nat.card_congr e).trans (HasEnoughRootsOfUnity.natCard_rootsOfUnity Circle n.natAbs)

/-- For two primitive slopes with nonzero determinant, count the actual points
of intersection of any two translated circle fibers in the torus. -/
theorem fiber_intersection_count {u v : Slope} (hu : IsCoprime u.1 u.2)
    (hv : IsCoprime v.1 v.2) (hne : determinant u v ≠ 0) (a b : Torus) :
    Nat.card ↥(fiber a u ∩ fiber b v) = (determinant u v).natAbs := by
  obtain ⟨s,hs⟩ := surjective_power hne (transverse v b / transverse v a)
  change s ^ determinant u v = _ at hs
  have mark : transverse v a * s ^ determinant u v = transverse v b := by
    rw [hs]; simp
  have hit (t : Circle) : a * direction u (s * t) ∈ fiber b v ↔ t ^ determinant u v = 1 := by
    rw [mem_fiber_iff hv, transverse_mul, transverse_direction, mul_zpow, ← mul_assoc, mark]
    simp
  let f (t : {t : Circle // t ^ determinant u v = 1}) : ↥(fiber a u ∩ fiber b v) :=
    ⟨a * direction u (s * t.val), ⟨s * t.val, rfl⟩, (hit t.val).mpr t.property⟩
  have inj : Injective f := by
    intro x y eq
    have equal : a * direction u (s * x.val) = a * direction u (s * y.val) :=
      congrArg Subtype.val eq
    exact Subtype.ext (mul_left_cancel (direction_injective hu (mul_left_cancel equal)))
  have surj : Surjective f := by
    rintro ⟨z,⟨t,rfl⟩,hz⟩
    have move : s * (s⁻¹ * t) = t := by simp
    refine ⟨⟨s⁻¹ * t, (hit _).mp (by rw [move]; exact hz)⟩,Subtype.ext ?_⟩
    change a * direction u (s * (s⁻¹ * t)) = a * direction u t
    rw [move]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩).symm).trans (count_unit_powers hne)

/-- The two straight fibers through one point coincide exactly when the
primitive winding columns have zero determinant. -/
theorem same_fiber_iff {u v : Slope} (hu : IsCoprime u.1 u.2) (hv : IsCoprime v.1 v.2)
    (a : Torus) : fiber a u = fiber a v ↔ determinant u v = 0 := by
  constructor
  · intro eq
    by_contra h
    obtain ⟨t,ht⟩ := surjective_power h (-1 : Circle)
    change t ^ determinant u v = _ at ht
    have mem : a * direction u t ∈ fiber a v := eq ▸ ⟨t,rfl⟩
    have one := (mem_fiber_iff hv _ _).mp mem
    rw [transverse_mul, transverse_direction, ht] at one
    have neg : (-1 : Circle) = 1 := mul_left_cancel (one.trans (mul_one _).symm)
    exact Circle.neg_ne_self 1 neg
  · intro h
    have rev : determinant v u = 0 := by
      unfold determinant at h ⊢
      linear_combination -h
    apply le_antisymm
    · rintro z ⟨t,rfl⟩
      rw [mem_fiber_iff hv, transverse_mul, transverse_direction, h, zpow_zero, mul_one]
    · rintro z ⟨t,rfl⟩
      rw [mem_fiber_iff hu, transverse_mul, transverse_direction, rev, zpow_zero, mul_one]

/-- Reverse the boundary coordinate and shear by the chosen number of turns
in the fiber coordinate. The same map gives the inverse. -/
def shearGluing (k : ℤ) : Torus ≃ₜ Torus where
  toFun x := (x.2 ^ k / x.1, x.2)
  invFun x := (x.2 ^ k / x.1, x.2)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The actual image of a vertical circle is the straight circle of slope
(k,1) through the transported marked point. -/
theorem image_vertical (k : ℤ) (a : Torus) :
    shearGluing k '' fiber a (0,1) = fiber (shearGluing k a) (k,1) := by
  have calcImage (t : Circle) :
      shearGluing k (a * direction (0,1) t) = shearGluing k a * direction (k,1) t := by
    apply Prod.ext
    · simp [shearGluing, direction, mul_zpow, div_eq_mul_inv, mul_comm, mul_assoc]
    · simp [shearGluing, direction]
  ext z
  constructor
  · rintro ⟨_, ⟨t,rfl⟩,rfl⟩
    exact ⟨t,(calcImage t).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨_,⟨t,rfl⟩,calcImage t⟩

/-- The transported source fiber and the target fiber through its marked
point coincide precisely for the gluing with zero shear. -/
theorem shear_matches_iff (k : ℤ) (a : Torus) :
    shearGluing k '' fiber a (0,1) = fiber (shearGluing k a) (0,1) ↔ k = 0 := by
  rw [image_vertical, same_fiber_iff (u := (k,1)) (v := (0,1))
    (by exact ⟨0,1,by simp⟩) (by exact ⟨0,1,by simp⟩)]
  simp [determinant]

/-- With nonzero shear the image of any source fiber meets any target fiber
in exactly the absolute value of the gluing coefficient. -/
theorem shear_crossings {k : ℤ} (hk : k ≠ 0) (a b : Torus) :
    Nat.card ↥((shearGluing k '' fiber a (0,1)) ∩ fiber b (0,1)) = k.natAbs := by
  rw [image_vertical]
  simpa [determinant] using fiber_intersection_count (u := (k,1)) (v := (0,1))
    (by exact ⟨0,1,by simp⟩) (by exact ⟨0,1,by simp⟩)
    (by simpa [determinant] using hk) (shearGluing k a) b

end RicciFlow.Geometrization.TorusFiberSlopes

#print axioms RicciFlow.Geometrization.TorusFiberSlopes.direction_injective
#print axioms RicciFlow.Geometrization.TorusFiberSlopes.transverse_direction
#print axioms RicciFlow.Geometrization.TorusFiberSlopes.mem_fiber_iff
#print axioms RicciFlow.Geometrization.TorusFiberSlopes.fiber_intersection_count
#print axioms RicciFlow.Geometrization.TorusFiberSlopes.same_fiber_iff
#print axioms RicciFlow.Geometrization.TorusFiberSlopes.image_vertical
#print axioms RicciFlow.Geometrization.TorusFiberSlopes.shear_matches_iff
#print axioms RicciFlow.Geometrization.TorusFiberSlopes.shear_crossings
