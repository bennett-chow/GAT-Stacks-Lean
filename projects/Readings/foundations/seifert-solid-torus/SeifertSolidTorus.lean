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

/-- These formulas form a continuous circle action. -/
theorem action_laws (b : ℤ) (n : ℕ) :
    Continuous (fun q : Circle × SolidTorus => move b n q.1 q.2) ∧
    (∀ x, move b n 1 x = x) ∧ ∀ a t x, move b n (a * t) x = move b n a (move b n t x) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Continuous.prodMk
    · apply Continuous.subtype_mk
      have power : Continuous (fun a : Circle => a ^ b) := continuous_zpow b
      exact (continuous_subtype_val.comp (power.comp continuous_fst)).mul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
    · exact ((continuous_fst.pow n).mul (continuous_snd.comp continuous_snd))
  · intro x
    apply Prod.ext
    · apply Subtype.ext
      simp [move, rotate]
    · simp [move]
  · intro a t x
    apply Prod.ext
    · apply Subtype.ext
      simp [move, rotate, mul_zpow, mul_assoc]
    · simp [move, mul_pow, mul_assoc]

/-- The rotations are the restriction of a smooth action on the ambient
complex plane times the circle, including at the disk center and the boundary. -/
theorem smooth_extension (b : ℤ) (n : ℕ) :
    ∃ A : Circle × (ℂ × Circle) → ℂ × Circle,
      ContMDiff ((𝓡 1).prod ((𝓘(ℝ, ℂ)).prod (𝓡 1))) ((𝓘(ℝ, ℂ)).prod (𝓡 1)) ∞ A ∧
      ∀ t x, A (t, (x.1 : ℂ), x.2) = ((move b n t x).1.val, (move b n t x).2) := by
  let A (q : Circle × (ℂ × Circle)) : ℂ × Circle :=
    (((q.1 ^ b : Circle) : ℂ) * q.2.1, q.1 ^ n * q.2.2)
  have circlePower : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun t : Circle => t ^ b) := by
    cases b with
    | ofNat j => exact contMDiff_pow j
    | negSucc j => exact (contMDiff_pow (j + 1)).inv
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have toPlane : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun t : Circle => (t : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  refine ⟨A, ?_, fun _ _ => rfl⟩
  apply ContMDiff.prodMk
  · have product : ContMDiff ((𝓘(ℝ, ℂ)).prod (𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ × ℂ => z.1 * z.2) := by
      rw [contMDiff_iff]
      exact ⟨continuous_mul, fun _ _ => contDiff_mul.contDiffOn⟩
    exact product.comp (((toPlane.comp circlePower).comp contMDiff_fst).prodMk
      (contMDiff_fst.comp contMDiff_snd))
  · exact ((contMDiff_pow n).comp contMDiff_fst).mul (contMDiff_snd.comp contMDiff_snd)

/-- The torus parametrized by its angular meridian and longitude coordinates. -/
def boundary (v u : Circle) : SolidTorus :=
  (⟨(v : ℂ), by simp [Metric.mem_closedBall]⟩, u)

/-- In the boundary coordinates the orbit has the prescribed slope (b, n). -/
theorem boundary_slope (b : ℤ) (n : ℕ) (t v u : Circle) :
    move b n t (boundary v u) = boundary (t ^ b * v) (t ^ n * u) := by
  rfl

/-- The angular coordinate determined by an integer row on a marked torus. -/
def character (p q : ℤ) (x : Circle × Circle) : Circle := x.1 ^ p * x.2 ^ q

private theorem character_comp (p q a c d e : ℤ) (x : Circle × Circle) :
    character p q (character a c x, character d e x) =
      character (a * p + d * q) (c * p + e * q) x := by
  simp only [character, mul_zpow, ← zpow_mul, zpow_add]
  ac_rfl

/-- A transverse circle completes the primitive fiber slope to a basis of the
marked boundary torus. In product coordinates the action changes only t. -/
theorem boundary_product {b : ℤ} {n : ℕ} (h : IsCoprime b (n : ℤ)) :
    ∃ e : Circle × Circle ≃ₜ Circle × Circle,
      (∀ (a t v : Circle), e (a * t, v) = (a ^ b * (e (t, v)).1, a ^ n * (e (t, v)).2)) ∧
      ∀ (t : Circle), e (t, 1) = (t ^ b, t ^ n) := by
  obtain ⟨j, k, bezout⟩ := h
  let f (x : Circle × Circle) := (character b (-k) x, character (n:ℤ) j x)
  let g (x : Circle × Circle) := (character j k x, character (-(n:ℤ)) b x)
  have leftInverse (x : Circle × Circle) : g (f x) = x := by
    apply Prod.ext
    · change character j k (character b (-k) x, character (n:ℤ) j x) = x.1
      rw [character_comp, show b * j + (n:ℤ) * k = 1 by linarith only [bezout],
        show (-k) * j + j * k = 0 by ring]
      simp [character]
    · change character (-(n:ℤ)) b (character b (-k) x, character (n:ℤ) j x) = x.2
      rw [character_comp, show b * (-(n:ℤ)) + (n:ℤ) * b = 0 by ring,
        show (-k) * (-(n:ℤ)) + j * b = 1 by linarith only [bezout]]
      simp [character]
  have rightInverse (x : Circle × Circle) : f (g x) = x := by
    apply Prod.ext
    · change character b (-k) (character j k x, character (-(n:ℤ)) b x) = x.1
      rw [character_comp, show j * b + (-(n:ℤ)) * (-k) = 1 by linarith only [bezout],
        show k * b + b * (-k) = 0 by ring]
      simp [character]
    · change character (n:ℤ) j (character j k x, character (-(n:ℤ)) b x) = x.2
      rw [character_comp, show j * (n:ℤ) + (-(n:ℤ)) * j = 0 by ring,
        show k * (n:ℤ) + b * j = 1 by linarith only [bezout]]
      simp [character]
  have cc (p q : ℤ) : Continuous (character p q) :=
    ((continuous_zpow p : Continuous (fun a : Circle => a ^ p)).comp continuous_fst).mul
      ((continuous_zpow q : Continuous (fun a : Circle => a ^ q)).comp continuous_snd)
  let e : Circle × Circle ≃ₜ Circle × Circle :=
    ⟨⟨f, g, leftInverse, rightInverse⟩, (cc _ _).prodMk (cc _ _), (cc _ _).prodMk (cc _ _)⟩
  refine ⟨e, ?_, ?_⟩
  · intro a t v
    change (character b (-k) (a * t, v), character (n:ℤ) j (a * t, v)) = _
    simp [e, f, character, mul_zpow, mul_pow, mul_assoc]
  · intro t
    change (character b (-k) (t, 1), character (n:ℤ) j (t, 1)) = _
    simp [character]

/-- Bézout recovers the circle parameter from its two powers. -/
theorem parameter_of_coprime_powers {b : ℤ} {n : ℕ} (h : IsCoprime b (n : ℤ))
    {t : Circle} (hb : t ^ b = 1) (hn : t ^ n = 1) : t = 1 := by
  obtain ⟨j, k, bezout⟩ := h
  calc t = t ^ (j * b + k * (n:ℤ)) := by rw [bezout, zpow_one]
       _ = (t ^ b) ^ j * (t ^ n) ^ k := by
         rw [zpow_add, mul_comm j, mul_comm k, zpow_mul, zpow_mul, zpow_natCast]
       _ = 1 := by rw [hb, hn]; simp

/-- Away from the core, a primitive boundary slope acts freely at every point. -/
theorem off_core_free {b : ℤ} {n : ℕ} (h : IsCoprime b (n : ℤ))
    (x : SolidTorus) (off : (x.1 : ℂ) ≠ 0) (t : Circle) :
    move b n t x = x ↔ t = 1 := by
  refine ⟨fun fix => parameter_of_coprime_powers h ?_ ?_, fun h => h ▸ (action_laws b n).2.1 x⟩
  · have hz : ((t ^ b : Circle) : ℂ) * x.1 = x.1 := congrArg (fun q : SolidTorus => (q.1 : ℂ)) fix
    exact Circle.coe_injective ((mul_right_cancel₀ off) (hz.trans (one_mul _).symm))
  · have hu : t ^ n * x.2 = x.2 := congrArg Prod.snd fix
    exact mul_right_cancel (hu.trans (one_mul _).symm)

def core (u : Circle) : SolidTorus := (⟨0, by simp [Metric.mem_closedBall]⟩, u)

/-- On the core only the longitude rotates. -/
theorem core_stabilizer (b : ℤ) (n : ℕ) (u t : Circle) :
    move b n t (core u) = core u ↔ t ^ n = 1 := by
  refine ⟨fun h => mul_right_cancel ((congrArg Prod.snd h).trans (one_mul u).symm), fun h => ?_⟩
  apply Prod.ext
  · apply Subtype.ext
    simp [move, rotate, core]
  · simp [move, core, h]

/-- The exceptional multiplicity is the longitudinal winding, measured on the
actual stabilizer of the action on the central circle. -/
theorem core_multiplicity (b : ℤ) (n : ℕ) [NeZero n] (u : Circle) :
    Nat.card {t : Circle // move b n t (core u) = core u} = n := by
  let e : {t : Circle // move b n t (core u) = core u} ≃ rootsOfUnity n Circle := {
    toFun t := rootsOfUnity.mkOfPowEq t.val ((core_stabilizer b n u t.val).mp t.property)
    invFun r := ⟨r.val,
      (core_stabilizer b n u r.val).mpr ((mem_rootsOfUnity' n r.val).mp r.property)⟩
    left_inv _ := rfl
    right_inv r := Subtype.ext (Units.ext rfl) }
  exact (Nat.card_congr e).trans (HasEnoughRootsOfUnity.natCard_rootsOfUnity Circle n)

/-- On the meridional slope the entire circle fixes each core point. -/
theorem meridional_core_fixed (u t : Circle) : move 1 0 t (core u) = core u := by
  exact (core_stabilizer 1 0 u t).mpr (pow_zero t)

/-- The disk coordinate transverse to the orbits. -/
def base (b : ℤ) (n : ℕ) (x : SolidTorus) : Disk :=
  ⟨(x.1 : ℂ) ^ n / ((x.2 ^ b : Circle) : ℂ), by
    simpa [Metric.mem_closedBall, norm_div] using
      pow_le_one₀ (norm_nonneg _) (disk_norm x.1) (n := n)⟩

theorem base_continuous (b : ℤ) (n : ℕ) : Continuous (base b n) := by
  apply Continuous.subtype_mk
  have power : Continuous (fun t : Circle => t ^ b) := continuous_zpow b
  apply Continuous.div ((continuous_subtype_val.comp continuous_fst).pow n)
    (continuous_subtype_val.comp (power.comp continuous_snd))
  exact fun x => Circle.coe_ne_zero (x.2 ^ b)

/-- The transverse disk coordinate is constant on each circle orbit. -/
theorem base_move (b : ℤ) (n : ℕ) (t : Circle) (x : SolidTorus) :
    base b n (move b n t x) = base b n x := by
  apply Subtype.ext
  change (((t ^ b : Circle) : ℂ) * x.1) ^ n / ((((t ^ n * x.2) ^ b : Circle)) : ℂ) =
    (x.1 : ℂ) ^ n / ((x.2 ^ b : Circle) : ℂ)
  have commute : (t ^ n) ^ b = (t ^ b) ^ n := by
    rw [← zpow_natCast t n, ← zpow_mul, ← zpow_natCast (t ^ b) n, ← zpow_mul, mul_comm]
  rw [mul_zpow, commute, Circle.coe_mul, mul_pow, Circle.coe_pow]
  field_simp [Circle.coe_ne_zero]

theorem base_surjective (b : ℤ) (n : ℕ) [NeZero n] : Surjective (base b n) := by
  intro y
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (y : ℂ) (NeZero.pos n)
  have hv' : v ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! big
    have := one_lt_pow₀ big (NeZero.ne n)
    rw [← norm_pow, hv] at this
    exact (not_lt_of_ge (disk_norm y)) this
  exact ⟨(⟨v, hv'⟩, 1), Subtype.ext (by simp [base, hv])⟩

private theorem rotate_equal_powers (n : ℕ) [NeZero n] {v w : ℂ} (same : v ^ n = w ^ n) :
    ∃ c : Circle, c ^ n = 1 ∧ (c : ℂ) * v = w := by
  by_cases hv : v = 0
  · subst v
    have hw : w = 0 := by simpa [NeZero.ne n] using same.symm
    exact ⟨1, one_pow n, by simp [hw]⟩
  let q := w / v
  have qn : q ^ n = 1 := by rw [div_pow, ← same, div_self (pow_ne_zero n hv)]
  have unit : ‖q‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg q) zero_le_one (NeZero.ne n)).mp
    rw [← norm_pow, qn, norm_one, one_pow]
  let c : Circle := ⟨q, mem_sphere_zero_iff_norm.mpr unit⟩
  exact ⟨c, Circle.coe_injective (by rw [Circle.coe_pow]; exact qn), div_mul_cancel₀ w hv⟩

private theorem recover_root {b : ℤ} {n : ℕ} (h : IsCoprime b (n : ℤ)) (c : Circle)
    (root : c ^ n = 1) : ∃ t : Circle, t ^ b = c ∧ t ^ n = 1 := by
  obtain ⟨j, k, bezout⟩ := h
  refine ⟨c ^ j, ?_, ?_⟩
  · have eq : c ^ (j * b + k * (n:ℤ)) = c := by rw [bezout, zpow_one]
    rw [zpow_add, zpow_mul, mul_comm k, zpow_mul, zpow_natCast, root, one_zpow, mul_one] at eq
    exact eq
  · rw [← zpow_natCast (c ^ j) n, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, root, one_zpow]

/-- Two points have the same disk coordinate precisely when one circle
parameter carries the first point to the second. This includes the central fiber. -/
theorem same_base_iff_one_orbit {b : ℤ} {n : ℕ} [NeZero n] (h : IsCoprime b (n : ℤ))
    (x y : SolidTorus) : base b n x = base b n y ↔ ∃ t : Circle, move b n t x = y := by
  refine ⟨fun eq => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := (Circle.isQuotientCoveringMap_npow n).surjective (y.2 / x.2)
    change a ^ n = y.2 / x.2 at ha
    let w := move b n a x
    have wu : w.2 = y.2 := by change a ^ n * x.2 = y.2; rw [ha, div_mul_cancel]
    have beq : base b n w = base b n y := (base_move b n a x).trans eq
    have power : (w.1 : ℂ) ^ n = (y.1 : ℂ) ^ n := by
      have same := congrArg (fun z : Disk => (z : ℂ)) beq
      change (w.1 : ℂ) ^ n / ((w.2 ^ b : Circle) : ℂ) =
        (y.1 : ℂ) ^ n / ((y.2 ^ b : Circle) : ℂ) at same
      rw [wu] at same
      exact (div_left_inj' (Circle.coe_ne_zero (y.2 ^ b))).mp same
    obtain ⟨c, cn, shift⟩ := rotate_equal_powers n power
    obtain ⟨t, hb, hn⟩ := recover_root h c cn
    refine ⟨t * a, ((action_laws b n).2.2 t a x).trans ?_⟩
    change move b n t w = y
    apply Prod.ext
    · apply Subtype.ext
      change ((t ^ b : Circle) : ℂ) * w.1 = y.1
      rwa [hb]
    · change t ^ n * w.2 = y.2
      rw [hn, one_mul, wu]
  · rintro ⟨t, rfl⟩
    exact (base_move b n t x).symm

/-- Use the actual circle action to identify the orbit space as a topological disk. -/
theorem orbit_space_is_disk {b : ℤ} {n : ℕ} [NeZero n] (h : IsCoprime b (n : ℤ)) :
    let _action : MulAction Circle SolidTorus :=
      { smul := move b n, one_smul := (action_laws b n).2.1, mul_smul := (action_laws b n).2.2 }
    ∃ e : MulAction.orbitRel.Quotient Circle SolidTorus ≃ₜ Disk,
      ∀ x, e (Quotient.mk (MulAction.orbitRel Circle SolidTorus) x) = base b n x := by
  let _action : MulAction Circle SolidTorus :=
    { smul := move b n, one_smul := (action_laws b n).2.1, mul_smul := (action_laws b n).2.2 }
  let _ : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  let q : MulAction.orbitRel.Quotient Circle SolidTorus → Disk :=
    Quotient.lift (base b n) (by
      intro x y related
      exact ((same_base_iff_one_orbit h y x).mpr (MulAction.mem_orbit_iff.mp related)).symm)
  have cont : Continuous q := continuous_quot_lift _ (base_continuous b n)
  have bij : Bijective q := by
    constructor
    · intro X Y
      induction X using Quotient.inductionOn with | _ x =>
        induction Y using Quotient.inductionOn with | _ y =>
          intro eq
          exact Quotient.sound ((same_base_iff_one_orbit h y x).mp eq.symm)
    · intro z
      obtain ⟨x, hx⟩ := base_surjective b n z
      exact ⟨Quotient.mk _ x, hx⟩
  exact ⟨(Equiv.ofBijective q bij).toHomeomorphOfContinuousClosed cont cont.isClosedMap,
    fun _ => rfl⟩

/-- The disk with longitude one is a transverse slice. Its returning group
is precisely the n-th roots of unity, rotating the disk by their b-th powers. -/
theorem meridian_returns {b : ℤ} {n : ℕ} [NeZero n] (h : IsCoprime b (n : ℤ))
    (v w : Disk) : (v : ℂ) ^ n = (w : ℂ) ^ n ↔
      ∃ t : Circle, t ^ n = 1 ∧ rotate (t ^ b) v = w := by
  have eq : base b n (v, 1) = base b n (w, 1) ↔ (v : ℂ) ^ n = (w : ℂ) ^ n := by
    rw [Subtype.ext_iff]
    simp [base]
  rw [← eq, same_base_iff_one_orbit h]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by simpa [move] using congrArg Prod.snd ht, congrArg Prod.fst ht⟩
  · rintro ⟨t, hn, hw⟩
    exact ⟨t, Prod.ext hw (by simp [move, hn])⟩

/-- With slope (1, 2) the half-turn already fixes the center, whereas on each
noncentral torus the same parameter gives the opposite disk point. -/
theorem slope_one_two (u : Circle) (x : SolidTorus) (hx : (x.1 : ℂ) ≠ 0) :
    move 1 2 (-1) (core u) = core u ∧ move 1 2 (-1) x ≠ x ∧
    Nat.card {t : Circle // move 1 2 t (core u) = core u} = 2 := by
  refine ⟨(core_stabilizer 1 2 u (-1)).mpr (by norm_num), ?_, core_multiplicity 1 2 u⟩
  intro fix
  have eq := (off_core_free (n := 2) isCoprime_one_left x hx (-1)).mp fix
  have contradiction_in_complex := congrArg (fun t : Circle => (t : ℂ)) eq
  norm_num at contradiction_in_complex

end RicciFlow.Geometrization.SeifertSolidTorus

#print axioms RicciFlow.Geometrization.SeifertSolidTorus.action_laws
#print axioms RicciFlow.Geometrization.SeifertSolidTorus.smooth_extension
#print axioms RicciFlow.Geometrization.SeifertSolidTorus.boundary_slope
#print axioms RicciFlow.Geometrization.SeifertSolidTorus.boundary_product
#print axioms RicciFlow.Geometrization.SeifertSolidTorus.parameter_of_coprime_powers
#print axioms RicciFlow.Geometrization.SeifertSolidTorus.off_core_free
#print axioms RicciFlow.Geometrization.SeifertSolidTorus.core_stabilizer
#print axioms RicciFlow.Geometrization.SeifertSolidTorus.core_multiplicity
#print axioms RicciFlow.Geometrization.SeifertSolidTorus.meridional_core_fixed
#print axioms RicciFlow.Geometrization.SeifertSolidTorus.base_continuous
#print axioms RicciFlow.Geometrization.SeifertSolidTorus.base_move
#print axioms RicciFlow.Geometrization.SeifertSolidTorus.base_surjective
#print axioms RicciFlow.Geometrization.SeifertSolidTorus.same_base_iff_one_orbit
#print axioms RicciFlow.Geometrization.SeifertSolidTorus.orbit_space_is_disk
#print axioms RicciFlow.Geometrization.SeifertSolidTorus.meridian_returns
#print axioms RicciFlow.Geometrization.SeifertSolidTorus.slope_one_two
