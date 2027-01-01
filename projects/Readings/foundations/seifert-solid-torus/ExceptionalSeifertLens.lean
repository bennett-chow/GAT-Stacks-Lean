/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic

/-! # Extending a primitive boundary slope over a solid torus

The integer `b` is the meridional winding and the natural number `n` is the
longitudinal winding. Orient a nonmeridional slope so that `n > 0`.
-/

set_option autoImplicit false
noncomputable section

open Function Set
open scoped Manifold ContDiff
namespace RicciFlow.Geometrization.SeifertSolidTorus

abbrev Disk := Metric.closedBall (0 : ℂ) 1
abbrev SolidTorus := Disk × Circle

private theorem disk_norm (z : Disk) : ‖(z : ℂ)‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using z.property

/-- Rotate the meridian disk by the unit complex number `a`. -/
def rotate (a : Circle) (z : Disk) : Disk :=
  ⟨(a : ℂ) * z, by simpa [Metric.mem_closedBall, norm_mul] using disk_norm z⟩

/-- The orbit on the chosen solid torus, including its core and boundary. -/
def move (b : ℤ) (n : ℕ) (t : Circle) (x : SolidTorus) : SolidTorus :=
  (rotate (t ^ b) x.1, t ^ n * x.2)


end RicciFlow.Geometrization.SeifertSolidTorus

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


end RicciFlow.Geometrization.TorusFiberSlopes

/-!
# Unequal cone multiplicities and the lens-space gluing

The common regular fiber distinguishes the two meridians. We compute the
periods on the quotient boundary torus, the two solid-torus quotient charts,
and freeness of the weighted action on the actual unit three-sphere.
-/

noncomputable section
open Function Set
open scoped Topology
namespace RicciFlow.Geometrization.ExceptionalSeifertLens
open TorusFiberSlopes SeifertSolidTorus

/-- If the common regular fiber meets the two actual meridian circles in
different numbers of points, those meridians have nonzero determinant. -/
theorem unequal_orders_separate_meridians {u v h : Slope}
    (hu : IsCoprime u.1 u.2) (hv : IsCoprime v.1 v.2)
    (hne : Nat.card ↥(fiber 1 u ∩ fiber 1 h) ≠ Nat.card ↥(fiber 1 v ∩ fiber 1 h)) :
    determinant u v ≠ 0 := by
  intro hd
  exact hne (by rw [(same_fiber_iff hu hv 1).2 hd])

/-- In the pictured lens space the regular fiber meets the meridians once
and twice, while the two meridians themselves meet five times. -/
theorem pictured_crossings (a b : Torus) :
    Nat.card ↥(fiber a (1,0) ∩ fiber b (0,1)) = 1 ∧
    Nat.card ↥(fiber a (-2,5) ∩ fiber b (0,1)) = 2 ∧
    Nat.card ↥(fiber a (-2,5) ∩ fiber b (1,0)) = 5 := by
  have h₁ : IsCoprime (1:ℤ) 0 := ⟨1,0,by norm_num⟩
  have h₂ : IsCoprime (-2:ℤ) 5 := ⟨2,1,by norm_num⟩
  have hf : IsCoprime (0:ℤ) 1 := ⟨0,1,by norm_num⟩
  constructor
  · exact fiber_intersection_count (u := (1,0)) (v := (0,1)) h₁ hf (by decide) a b
  constructor
  · exact fiber_intersection_count (u := (-2,5)) (v := (0,1)) h₂ hf (by decide) a b
  · exact fiber_intersection_count (u := (-2,5)) (v := (1,0)) h₂ h₁ (by decide) a b

/-- The angle increments produced by full turns and a deck translation. -/
def periods (p : ℕ) (q : ℤ) : Set (ℝ × ℝ) :=
  {v | ∃ i j k : ℤ, v = ((i:ℝ) + k/p, (j:ℝ) + k*q/p)}

/-- In the quotient torus the first meridian and the rational diagonal
longitude are an integral basis for all boundary periods. -/
theorem period_basis (p : ℕ) [NeZero p] (q : ℤ) (v : ℝ × ℝ) :
    v ∈ periods p q ↔ ∃ m n : ℤ, v = ((n:ℝ)/p, (m:ℝ) + n*q/p) := by
  constructor
  · rintro ⟨i,j,k,rfl⟩
    refine ⟨j-i*q, i*p+k, Prod.ext ?_ ?_⟩
    all_goals
      dsimp
      push_cast
      field_simp [show (p:ℝ) ≠ 0 by exact_mod_cast NeZero.ne p]
      <;> ring
  · rintro ⟨m,n,rfl⟩
    exact ⟨0,m,n, by simp⟩

/-- The meridian turning in the first angular coordinate decomposes as
minus q first meridians plus p first longitudes. -/
theorem second_meridian (p : ℕ) [NeZero p] (q : ℤ) :
    (-q:ℝ) • ((0,1) : ℝ × ℝ) + (p:ℝ) • ((1/(p:ℝ), q/(p:ℝ)) : ℝ × ℝ) = (1,0) := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  ext <;> simp [smul_eq_mul, hp]
  field_simp
  ring

private theorem rotate_mul_disk (a b : Circle) (z : Disk) :
    rotate a (rotate b z) = rotate (a*b) z := by
  apply Subtype.ext
  simp [rotate, mul_assoc]

private theorem rotate_one_disk (z : Disk) : rotate 1 z = z := by
  apply Subtype.ext
  simp [rotate]

/-- Invariant coordinates on the solid torus where the core circle has
weight one. A p-th root of unity acts by the already defined move q 1. -/
def quotientCoordinates (p : ℕ) (q : ℤ) (x : SolidTorus) : SolidTorus :=
  (rotate (x.2 ^ (-q)) x.1, x.2 ^ p)

private theorem undo_disk (p : ℕ) (q : ℤ) (x : SolidTorus) :
    rotate (x.2 ^ q) (quotientCoordinates p q x).1 = x.1 := by
  rw [quotientCoordinates, rotate_mul_disk, zpow_neg, mul_inv_cancel, rotate_one_disk]

/-- The fibers of the coordinates are precisely the orbits of the p-th roots
of unity, on the entire solid torus including its core and boundary. -/
theorem quotient_coordinates_fibers (p : ℕ) (q : ℤ) (x y : SolidTorus) :
    quotientCoordinates p q x = quotientCoordinates p q y ↔
      ∃ a : Circle, a^p = 1 ∧ move q 1 a x = y := by
  constructor
  · intro eq
    have hw := congrArg Prod.snd eq
    change x.2^p = y.2^p at hw
    refine ⟨y.2/x.2, by simp [div_pow, hw], Prod.ext ?_ ?_⟩
    · change rotate ((y.2/x.2)^q) x.1 = y.1
      calc
        _ = rotate ((y.2/x.2)^q) (rotate (x.2^q) (quotientCoordinates p q x).1) := by
          rw [undo_disk]
        _ = rotate (y.2^q) (quotientCoordinates p q x).1 := by
          rw [rotate_mul_disk, div_zpow, div_mul_cancel]
        _ = y.1 := by rw [eq, undo_disk]
    · simp [move]
  · rintro ⟨a,ha,rfl⟩
    apply Prod.ext
    · change rotate (x.2^(-q)) x.1 = rotate ((a^1*x.2)^(-q)) (rotate (a^q) x.1)
      rw [pow_one, rotate_mul_disk, mul_zpow]
      congr 1
      simp [zpow_neg, mul_comm]
    · change x.2^p = (a^1*x.2)^p
      simp [mul_pow, ha]

/-- The quotient chart is a homeomorphism to a solid torus. A local smooth
choice of a circle p-th root gives its smooth local inverses in the book. -/
theorem each_half_is_solid (p : ℕ) [NeZero p] (q : ℤ) :
    ∃ H : Quotient (Setoid.ker (quotientCoordinates p q)) ≃ₜ SolidTorus,
      ∀ x, H (Quotient.mk _ x) = quotientCoordinates p q x := by
  let _ : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:ℂ) 1)
  let f : Quotient (Setoid.ker (quotientCoordinates p q)) → SolidTorus :=
    Quotient.lift (quotientCoordinates p q) (fun _ _ h => h)
  have cont : Continuous (quotientCoordinates p q) := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      have power : Continuous (fun w : Circle => w ^ (-q)) := continuous_zpow _
      exact (continuous_subtype_val.comp (power.comp continuous_snd)).mul
        (continuous_subtype_val.comp continuous_fst)
    · exact continuous_snd.pow p
  have cf : Continuous f := continuous_quot_lift _ cont
  have bij : Bijective f := by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with | _ x =>
        induction y using Quotient.inductionOn with | _ y =>
          exact fun h => Quotient.sound h
    · intro y
      obtain ⟨w,hw⟩ := (Circle.isQuotientCoveringMap_npow p).surjective y.2
      change w^p = y.2 at hw
      refine ⟨Quotient.mk _ (rotate (w^q) y.1,w), Prod.ext ?_ hw⟩
      change rotate (w^(-q)) (rotate (w^q) y.1) = y.1
      rw [rotate_mul_disk, zpow_neg, inv_mul_cancel, rotate_one_disk]
  exact ⟨(Equiv.ofBijective f bij).toHomeomorphOfContinuousClosed cf cf.isClosedMap, fun _ => rfl⟩

abbrev Ambient := WithLp 2 (ℂ × ℂ)
abbrev RoundSphere := Metric.sphere (0 : Ambient) 1

/-- Rotate the two complex coordinate planes by the weights 1 and q. -/
def deckIsometry {p : ℕ} [NeZero p] (q k : ZMod p) : Ambient ≃ₗᵢ[ℝ] Ambient :=
  LinearIsometryEquiv.withLpProdCongr (p := 2) (𝕜 := ℝ)
    (rotation (ZMod.toCircle k)) (rotation (ZMod.toCircle (q*k)))

private theorem phase_fixed {p : ℕ} [NeZero p] (k : ZMod p) (z : ℂ) (hz : z ≠ 0)
    (he : ((ZMod.toCircle k : Circle) : ℂ) * z = z) : k = 0 := by
  apply ZMod.injective_toCircle
  apply Subtype.ext
  simpa using mul_right_cancel₀ hz (he.trans (one_mul z).symm)

/-- At a point of the unit three-sphere the two coordinates cannot both
vanish. A unit second weight makes every nonidentity deck isometry free. -/
theorem free_on_round_sphere {p : ℕ} [NeZero p] (q k : ZMod p) (hq : IsUnit q)
    (x : RoundSphere) (h : deckIsometry q k x.val = x.val) : k = 0 := by
  have h1 := congrArg (fun b : Ambient => b.fst) h
  have h2 := congrArg (fun b : Ambient => b.snd) h
  change ((ZMod.toCircle k : Circle) : ℂ) * x.val.fst = x.val.fst at h1
  change ((ZMod.toCircle (q*k) : Circle) : ℂ) * x.val.snd = x.val.snd at h2
  by_cases hz : x.val.fst = 0
  · have hn : x.val.snd ≠ 0 := by
      intro hs
      have zero : x.val = 0 := by
        rw [WithLp.ext_iff]
        exact Prod.ext hz hs
      have hnorm := mem_sphere_zero_iff_norm.mp x.property
      simp [zero] at hnorm
    exact hq.mul_left_cancel (by simpa using phase_fixed (q*k) _ hn h2)
  · exact phase_fixed k _ hz h1

end RicciFlow.Geometrization.ExceptionalSeifertLens

#print axioms RicciFlow.Geometrization.ExceptionalSeifertLens.unequal_orders_separate_meridians
#print axioms RicciFlow.Geometrization.ExceptionalSeifertLens.pictured_crossings
#print axioms RicciFlow.Geometrization.ExceptionalSeifertLens.period_basis
#print axioms RicciFlow.Geometrization.ExceptionalSeifertLens.second_meridian
#print axioms RicciFlow.Geometrization.ExceptionalSeifertLens.quotient_coordinates_fibers
#print axioms RicciFlow.Geometrization.ExceptionalSeifertLens.each_half_is_solid
#print axioms RicciFlow.Geometrization.ExceptionalSeifertLens.free_on_round_sphere
