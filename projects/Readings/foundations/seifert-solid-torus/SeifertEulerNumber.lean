/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.Connected

/-! # Boundary windings and the sixth-turn quotient of the hexagonal torus

The coefficients use the disk-positive section loop q and the positive regular
fiber h. The meridian is α q + β h. The regular filling, if distinguished, has
α = 1. In the hexagonal example the two circle variables are the phases of
the two real coordinates in the triangular lattice basis (1, exp(πi/3)).
-/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Geometrization.SeifertEulerNumber

/-- Sum the obstructions measured using disk-positive boundary orientations. -/
def eulerSum {I : Type*} [Fintype I] (order : I → ℕ) (twist : I → ℤ) : ℚ :=
  -∑ i, (twist i : ℚ) / order i

/-- The new section adds winding n to q, so the new coefficient of h is
β − α n. The boundary sum of the windings vanishes. -/
-- BEGIN READER section_independence
theorem section_independence {I : Type*} [Fintype I] (order : I → ℕ)
    (positive : ∀ i, 0 < order i) (twist wind : I → ℤ) (boundary : ∑ i, wind i = 0) :
    eulerSum order (fun i => twist i - order i * wind i) = eulerSum order twist := by
  have term (i : I) :
      ((twist i - (order i : ℤ) * wind i : ℤ) : ℚ) / order i =
        (twist i : ℚ) / order i - wind i := by
    have hi : (order i : ℚ) ≠ 0 := by exact_mod_cast (positive i).ne'
    push_cast
    field_simp
  simp only [eulerSum, term, Finset.sum_sub_distrib]
  have zero : (∑ i, (wind i : ℚ)) = 0 := by exact_mod_cast boundary
  rw [zero, sub_zero]
-- END READER section_independence

/-- Each lifted disk of type i contributes its winding −βᵢ. The local
base degree αᵢ times the number of lifted centers is the total degree. -/
-- BEGIN READER lifted_obstruction
theorem lifted_obstruction {I : Type*} [Fintype I] (order lifts : I → ℕ)
    (positive : ∀ i, 0 < order i) (twist : I → ℤ) (degree : ℕ)
    (sheets : ∀ i, lifts i * order i = degree) :
    ((∑ i, -(lifts i : ℤ) * twist i : ℤ) : ℚ) = degree * eulerSum order twist := by
  simp only [eulerSum, mul_neg, Finset.mul_sum, Int.cast_sum, Int.cast_mul, Int.cast_neg,
    Int.cast_natCast, ← Finset.sum_neg_distrib, neg_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sheets i, Nat.cast_mul]
  have hi : (order i : ℚ) ≠ 0 := by exact_mod_cast (positive i).ne'
  field_simp
-- END READER lifted_obstruction

/-- The point of the closed disk on its unit-circle boundary. -/
def rim (z : Circle) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨z.val, by simp [Metric.mem_closedBall]⟩

private theorem continuous_rim : Continuous rim :=
  continuous_subtype_val.subtype_mk _

/-- An angle lift of a disk map along its boundary returns to its
starting real angle. The proof lifts the entire disk through the circle
exponential covering and compares the two real lifts on the rim. -/
-- BEGIN READER disk_boundary_angles
theorem disk_boundary_angles (F : C(Metric.closedBall (0 : ℂ) 1, Circle))
    (angle : C(ℝ, ℝ)) (trace : ∀ t, Circle.exp (angle t) = F (rim (Circle.exp t))) :
    angle (2 * Real.pi) = angle 0 := by
  let : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    Metric.contractibleSpace_closedBall zero_le_one
  let : LocallyPathConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  obtain ⟨G, ⟨base, project⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    F (rim (Circle.exp 0)) (angle 0) (trace 0)
  have same : (fun t => G (rim (Circle.exp t))) = angle :=
    Circle.isCoveringMap_exp.eq_of_comp_eq
      (G.continuous.comp (continuous_rim.comp Circle.isCoveringMap_exp.continuous)) angle.continuous
      (funext fun t => (congrFun project (rim (Circle.exp t))).trans (trace t).symm) 0 base
  calc
    angle (2 * Real.pi) = G (rim (Circle.exp (2 * Real.pi))) := (congrFun same _).symm
    _ = G (rim (Circle.exp 0)) := by rw [Circle.exp_two_pi, Circle.exp_zero]
    _ = angle 0 := base
-- END READER disk_boundary_angles

/-- The boundary loop of signed winding k extends across the actual
unit disk as a circle-valued map exactly when k is zero. -/
-- BEGIN READER power_extends_over_disk_iff
theorem power_extends_over_disk_iff (k : ℤ) :
    (∃ F : C(Metric.closedBall (0 : ℂ) 1, Circle), ∀ z : Circle, F (rim z) = z ^ k) ↔ k = 0 := by
  constructor
  · rintro ⟨F, hF⟩
    let angle : C(ℝ,ℝ) := ⟨fun t => (k : ℝ) * t, continuous_const.mul continuous_id⟩
    have ret := disk_boundary_angles F angle (fun t => by
      change Circle.exp ((k : ℝ) * t) = _
      rw [Circle.exp_intCast_mul, hF])
    change (k : ℝ) * (2 * Real.pi) = (k : ℝ) * 0 at ret
    rw [mul_zero] at ret
    exact_mod_cast (mul_eq_zero.mp ret).resolve_right (by positivity)
  · rintro rfl
    exact ⟨ContinuousMap.const _ 1, fun z => by simp⟩
-- END READER power_extends_over_disk_iff

/-- A positive sixth-turn in lattice coordinates on the geometric torus.
An additive base coordinate modulo one is represented by its unit phase. -/
def turn (p : Circle × Circle) : Circle × Circle := (p.2⁻¹, p.1 * p.2)

private theorem twice (p : Circle × Circle) :
    turn (turn p) = ((p.1 * p.2)⁻¹, p.1) := by
  ext <;> simp [turn, mul_comm]

private theorem thrice (p : Circle × Circle) :
    turn (turn (turn p)) = (p.1⁻¹, p.2⁻¹) := by
  rw [twice]
  ext <;> simp [turn, mul_comm]

/-- The rotation has period six. Its fixed points and those of its two
proper nontrivial divisor powers are described on the entire torus. -/
-- BEGIN READER sixth_turn_stabilizers
theorem sixth_turn_stabilizers (p : Circle × Circle) :
    turn (turn (turn (turn (turn (turn p))))) = p ∧
    (turn p = p ↔ p = (1,1)) ∧
    (turn (turn p) = p ↔ p.2 = p.1 ∧ p.1 ^ 3 = 1) ∧
    (turn (turn (turn p)) = p ↔ p.1 ^ 2 = 1 ∧ p.2 ^ 2 = 1) := by
  rcases p with ⟨u,v⟩
  refine ⟨by rw [thrice, thrice]; simp, ?_, ?_, ?_⟩
  · change ((v⁻¹, u * v) = (u,v)) ↔ _
    rw [Prod.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h₁,h₂⟩
      have hu : u = 1 := by simpa using h₂
      simpa [hu] using h₁
    · rintro ⟨rfl,rfl⟩
      simp
  · rw [twice, Prod.mk.injEq]
    change ((u * v)⁻¹ = u ∧ u = v) ↔ v = u ∧ u ^ 3 = 1
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨rfl, by calc
        u ^ 3 = (u * u) * u := by rw [pow_succ, pow_two]
        _ = (u * u) * (u * u)⁻¹ := congrArg ((u * u) * ·) h.symm
        _ = 1 := mul_inv_cancel _⟩
    · rintro ⟨hv,h⟩
      subst v
      refine ⟨?_,rfl⟩
      rw [inv_eq_iff_mul_eq_one]
      simpa [pow_succ] using h
  · rw [thrice, Prod.mk.injEq]
    have inv_iff (x : Circle) : x⁻¹ = x ↔ x ^ 2 = 1 := by
      rw [inv_eq_iff_mul_eq_one, pow_two]
    rw [inv_iff, inv_iff]
-- END READER sixth_turn_stabilizers

private def phaseRoot (n : ℕ) [NeZero n] : {u : Circle // u ^ n = 1} ≃ rootsOfUnity n Circle where
  toFun u := rootsOfUnity.mkOfPowEq u.val u.property
  invFun u := ⟨u.val.val, (mem_rootsOfUnity' n u.val).mp u.property⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Units.ext rfl)

/-- The actual fixed sets on the torus have cardinalities 1, 3, and 4.
The center is common; the other two and the other three points give
the two shorter exceptional orbits in the hexagon diagram. -/
-- BEGIN READER sixth_turn_fixed_counts
theorem sixth_turn_fixed_counts :
    Nat.card {p : Circle × Circle // turn p = p} = 1 ∧
    Nat.card {p : Circle × Circle // turn (turn p) = p} = 3 ∧
    Nat.card {p : Circle × Circle // turn (turn (turn p)) = p} = 4 := by
  let center : {p : Circle × Circle // turn p = p} ≃ Unit := {
    toFun _ := ()
    invFun _ := ⟨(1,1), by simp [turn]⟩
    left_inv p := Subtype.ext ((sixth_turn_stabilizers p).2.1.mp p.property).symm
    right_inv _ := rfl }
  let thirds : {p : Circle × Circle // turn (turn p) = p} ≃ {u : Circle // u ^ 3 = 1} := {
    toFun p := ⟨p.val.1, ((sixth_turn_stabilizers p).2.2.1.mp p.property).2⟩
    invFun u := ⟨(u.val,u.val), (sixth_turn_stabilizers _).2.2.1.mpr ⟨rfl,u.property⟩⟩
    left_inv p := Subtype.ext (Prod.ext rfl
      ((sixth_turn_stabilizers p).2.2.1.mp p.property).1.symm)
    right_inv _ := rfl }
  let halves : {p : Circle × Circle // turn (turn (turn p)) = p} ≃
      {u : Circle // u ^ 2 = 1} × {v : Circle // v ^ 2 = 1} := {
    toFun p := let h := (sixth_turn_stabilizers p).2.2.2.mp p.property
               (⟨p.val.1,h.1⟩, ⟨p.val.2,h.2⟩)
    invFun p := ⟨(p.1.val,p.2.val), (sixth_turn_stabilizers _).2.2.2.mpr
      ⟨p.1.property,p.2.property⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  refine ⟨(Nat.card_congr center).trans (by simp), ?_, ?_⟩
  · rw [Nat.card_congr (thirds.trans (phaseRoot 3))]
    exact HasEnoughRootsOfUnity.natCard_rootsOfUnity Circle 3
  · rw [Nat.card_congr (halves.trans (Equiv.prodCongr (phaseRoot 2) (phaseRoot 2))),
      Nat.card_prod, HasEnoughRootsOfUnity.natCard_rootsOfUnity Circle 2]
-- END READER sixth_turn_fixed_counts

end RicciFlow.Geometrization.SeifertEulerNumber

#print axioms RicciFlow.Geometrization.SeifertEulerNumber.section_independence
#print axioms RicciFlow.Geometrization.SeifertEulerNumber.lifted_obstruction
#print axioms RicciFlow.Geometrization.SeifertEulerNumber.disk_boundary_angles
#print axioms RicciFlow.Geometrization.SeifertEulerNumber.power_extends_over_disk_iff
#print axioms RicciFlow.Geometrization.SeifertEulerNumber.sixth_turn_stabilizers
#print axioms RicciFlow.Geometrization.SeifertEulerNumber.sixth_turn_fixed_counts
