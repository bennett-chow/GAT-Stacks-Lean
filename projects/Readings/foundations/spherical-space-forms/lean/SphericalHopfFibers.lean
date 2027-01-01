/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Complex.Circle
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The Hopf circles of a spherical space form

On the actual unit quaternions, left multiplication by each complex phase
traces a Hopf circle. We identify the full fibers and compute exactly how
two-sided rotations act on them. The conjugacy criterion is the geometric
input in the finite-group argument of Scott's Theorem 4.9.
-/

set_option autoImplicit false
noncomputable section

open Metric Quaternion
open scoped Quaternion
namespace RicciFlow.Geometrization.SphericalHopfFibers

/-- Unit quaternions with their norm-one group structure. -/
abbrev UnitQ := Metric.sphere (0 : ℍ[ℝ]) 1

private theorem on_unit_sphere (q : ℍ[ℝ]) (h : Quaternion.normSq q = 1) :
    q ∈ Metric.sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm]
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg q]

private theorem normSq_unit (q : UnitQ) : Quaternion.normSq (q : ℍ[ℝ]) = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self, mem_sphere_zero_iff_norm.mp q.property, one_mul]

/-- The chosen imaginary direction. -/
def axis : UnitQ := ⟨⟨0,1,0,0⟩, on_unit_sphere _ (by norm_num [Quaternion.normSq_def'])⟩

/-- The usual complex phases in the real-i plane of the quaternions. -/
def phase (z : Circle) : UnitQ :=
  ⟨⟨(z : ℂ).re, (z : ℂ).im, 0, 0⟩, on_unit_sphere _ (by
    have h := Complex.normSq_eq_norm_sq (z : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
    simp only [Quaternion.normSq_def', zero_pow (by decide : 2 ≠ 0), add_zero]
    nlinarith)⟩

/-- Exactly the quaternionic phases in the real-i plane commute with i. -/
-- BEGIN READER centralizer_axis
theorem centralizer_axis (a : UnitQ) :
    Commute a axis ↔ ∃ z : Circle, phase z = a := by
  constructor
  · intro h
    have comm := congrArg (fun x : UnitQ => (x : ℍ[ℝ])) h.eq
    change (a : ℍ[ℝ]) * ⟨0,1,0,0⟩ = ⟨0,1,0,0⟩ * (a : ℍ[ℝ]) at comm
    have hj := congrArg (fun x : ℍ[ℝ] => x.imJ) comm
    have hk := congrArg (fun x : ℍ[ℝ] => x.imK) comm
    simp at hj
    simp at hk
    have zeroK : (a : ℍ[ℝ]).imK = 0 := by linarith
    have zeroJ : (a : ℍ[ℝ]).imJ = 0 := by linarith
    let z : ℂ := ⟨(a : ℍ[ℝ]).re, (a : ℍ[ℝ]).imI⟩
    have hunit : ‖z‖ = 1 := by
      have hu := normSq_unit a
      rw [Quaternion.normSq_def', zeroJ, zeroK] at hu
      have hz := Complex.normSq_eq_norm_sq z
      simp [z, Complex.normSq_apply] at hz
      nlinarith [norm_nonneg z]
    refine ⟨⟨z, mem_sphere_zero_iff_norm.mpr hunit⟩, Subtype.ext ?_⟩
    apply Quaternion.ext <;> simp [phase, z, zeroJ, zeroK]
  · rintro ⟨z, rfl⟩
    apply Subtype.ext
    change (⟨(z : ℂ).re, (z : ℂ).im,0,0⟩ : ℍ[ℝ]) * ⟨0,1,0,0⟩ =
      ⟨0,1,0,0⟩ * (⟨(z : ℂ).re, (z : ℂ).im,0,0⟩ : ℍ[ℝ])
    apply Quaternion.ext <;> simp
-- END READER centralizer_axis

/-- The quaternionic Hopf map, with the chosen pure unit i. -/
def hopf (q : UnitQ) : UnitQ := q⁻¹ * axis * q

/-- Points in the same Hopf fiber differ by an actual complex unit phase. -/
-- BEGIN READER same_hopf_fiber
theorem same_hopf_fiber (p q : UnitQ) :
    hopf p = hopf q ↔ ∃ z : Circle, p = phase z * q := by
  constructor
  · intro h
    have moved := congrArg (fun x => p * x * q⁻¹) h
    have central : Commute (p * q⁻¹) axis := by
      change p * q⁻¹ * axis = axis * (p * q⁻¹)
      simpa [hopf, mul_assoc] using moved.symm
    obtain ⟨z, hz⟩ := (centralizer_axis _).1 central
    exact ⟨z, by simp [hz, mul_assoc]⟩
  · rintro ⟨z, rfl⟩
    have h := ((centralizer_axis (phase z)).2 ⟨z, rfl⟩).eq
    have hc : (phase z)⁻¹ * axis * phase z = axis := by
      rw [mul_assoc, ← h, inv_mul_cancel_left]
    simp only [hopf, mul_inv_rev]
    calc
      _ = q⁻¹ * ((phase z)⁻¹ * axis * phase z) * q := by group
      _ = _ := by rw [hc]
-- END READER same_hopf_fiber

/-- A unit quaternion a acts on the left and b acts on the right. -/
def rotate (a b q : UnitQ) : UnitQ := a * q * b⁻¹

/-- The left-right action fixes a point exactly for conjugate unit quaternions. -/
-- BEGIN READER rotation_fixed_point
theorem rotation_fixed_point (a b : UnitQ) :
    (∃ q, rotate a b q = q) ↔ ∃ q : UnitQ, a = q * b * q⁻¹ := by
  constructor
  · rintro ⟨q, h⟩
    have moved := congrArg (fun x => x * b * q⁻¹) h
    exact ⟨q, by simpa [rotate, mul_assoc] using moved⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q, by simp [rotate, mul_assoc]⟩
-- END READER rotation_fixed_point

/-- For every left phase and every right unit quaternion, the indicated base
rotation carries the whole Hopf circle to a Hopf circle. -/
-- BEGIN READER hopf_equivariance
theorem hopf_equivariance (a b q : UnitQ) (ha : Commute a axis) :
    hopf (rotate a b q) = b * hopf q * b⁻¹ := by
  have hc : a⁻¹ * axis * a = axis := by
    rw [mul_assoc, ← ha.eq, inv_mul_cancel_left]
  simp only [hopf, rotate, mul_inv_rev, inv_inv]
  calc
    _ = b * q⁻¹ * (a⁻¹ * axis * a) * q * b⁻¹ := by group
    _ = _ := by rw [hc]; group
-- END READER hopf_equivariance

/-- The finite-group step of the cyclic projection argument. If the left
kernel has elements of odd order and no pair of nontrivial involutions
occurs, every right-hand involution which occurs as a projection already
occurs with trivial left component. -/
-- BEGIN READER involution_in_pure_factor
theorem involution_in_pure_factor {A B : Type*} [Group A] [Group B]
    (H : Subgroup (A × B))
    (oddKernel : ∀ u : A, (u, (1 : B)) ∈ H → Odd (orderOf u))
    (noPair : ∀ (u : A) (v : B), (u, v) ∈ H → u ^ 2 = 1 → v ^ 2 = 1 → u = 1 ∨ v = 1)
    (b : B) (hb : b ^ 2 = 1) (occur : ∃ a : A, (a, b) ∈ H) : ((1 : A), b) ∈ H := by
  obtain ⟨a, ha⟩ := occur
  by_cases trivial : b = 1
  · subst b
    exact H.one_mem
  have square : (a ^ 2, (1 : B)) ∈ H := by
    rw [← hb]
    exact H.pow_mem ha 2
  let r := orderOf (a ^ 2)
  obtain ⟨k, hk⟩ := oddKernel (a ^ 2) square
  have right : b ^ r = b := by
    change b ^ orderOf (a ^ 2) = b
    rw [hk, pow_add, pow_mul, hb, one_pow, pow_one, one_mul]
  have pair : (a ^ r, b) ∈ H := by
    have power : (a ^ r, b ^ r) ∈ H := H.pow_mem ha r
    rwa [right] at power
  have left : (a ^ r) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_orderOf_eq_one (a ^ 2)
  rcases noPair _ _ pair left hb with hu | held
  · simpa [hu] using pair
  · exact (trivial held).elim
-- END READER involution_in_pure_factor

/-- The eight distinct quaternion translations, with ± partners adjacent. -/
def eight (t : Fin 8) : UnitQ :=
  let j : UnitQ := ⟨⟨0,0,1,0⟩, on_unit_sphere _ (by norm_num [Quaternion.normSq_def'])⟩
  let k : UnitQ := ⟨⟨0,0,0,1⟩, on_unit_sphere _ (by norm_num [Quaternion.normSq_def'])⟩
  ![1, -1, axis, -axis, j, -j, k, -k] t

/-- Indices of those Q₈ deck images of q which lie on its own Hopf circle. -/
def fiberIndices (q : UnitQ) : Finset (Fin 8) := by
  classical
  exact Finset.univ.filter (fun t => hopf (rotate 1 (eight t) q) = hopf q)

private theorem indices_iff (q : UnitQ) (t : Fin 8) :
    t ∈ fiberIndices q ↔ (eight t : ℍ[ℝ]) * (hopf q : ℍ[ℝ]) =
        (hopf q : ℍ[ℝ]) * (eight t : ℍ[ℝ]) := by
  classical
  simp only [fiberIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hopf_equivariance _ _ _ (Commute.one_left _)]
  simp only [mul_inv_eq_iff_eq_mul]
  exact Subtype.coe_inj.symm

private theorem coe_neg (x : UnitQ) : ((-x : UnitQ) : ℍ[ℝ]) = -(x : ℍ[ℝ]) := rfl

/-- In the interior of any octant the two antipodal lifts are the entire
intersection with this circle. At the chosen i-axis the four quarter-circle
lifts are the entire intersection. These are the actual Q₈ images of q. -/
-- BEGIN READER quaternion_eight_lifts
theorem quaternion_eight_lifts (q : UnitQ) :
    (((hopf q : ℍ[ℝ]).imI ≠ 0 ∧ (hopf q : ℍ[ℝ]).imJ ≠ 0 ∧ (hopf q : ℍ[ℝ]).imK ≠ 0) →
      fiberIndices q = {0, 1}) ∧
    (hopf q = axis → fiberIndices q = {0, 1, 2, 3}) := by
  classical
  constructor
  · rintro ⟨hi,hj,hk⟩
    ext t
    rw [indices_iff]
    fin_cases t <;> simp [eight, axis, QuaternionAlgebra.ext_iff] <;> grind
  · intro chosen
    ext t
    rw [indices_iff, chosen]
    fin_cases t <;> norm_num [eight, axis, coe_neg, QuaternionAlgebra.ext_iff]
-- END READER quaternion_eight_lifts

end RicciFlow.Geometrization.SphericalHopfFibers

#print axioms RicciFlow.Geometrization.SphericalHopfFibers.centralizer_axis
#print axioms RicciFlow.Geometrization.SphericalHopfFibers.same_hopf_fiber
#print axioms RicciFlow.Geometrization.SphericalHopfFibers.rotation_fixed_point
#print axioms RicciFlow.Geometrization.SphericalHopfFibers.hopf_equivariance
#print axioms RicciFlow.Geometrization.SphericalHopfFibers.involution_in_pure_factor
#print axioms RicciFlow.Geometrization.SphericalHopfFibers.quaternion_eight_lifts
