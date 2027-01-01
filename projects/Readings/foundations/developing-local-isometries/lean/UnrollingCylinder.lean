import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-! # Winding once around a flat cylinder

A loop of winding number n unrolls to a horizontal segment of displacement nL.
This includes all starting lifts and both directions around the cylinder. -/

noncomputable section
open scoped Topology unitInterval
open Set

namespace RicciFlowStacksProject.CylinderDevelopment

/-- The covering coordinates are horizontal arclength modulo L and height. -/
def projection (L : ℝ) (z : ℝ × ℝ) : AddCircle L × ℝ := (z.1, z.2)

/-- The horizontal position after n circuits, starting at the given lift. -/
def translate (L : ℝ) (n : ℤ) (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + n • L, z.2)

theorem same_projection (L : ℝ) (n : ℤ) (z : ℝ × ℝ) :
    projection L (translate L n z) = projection L z := by
  refine Prod.ext ?_ rfl
  change ((z.1 + n • L : ℝ) : AddCircle L) = z.1
  rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

/-- Every fiber consists exactly of integer translates by the circumference. -/
theorem projection_eq_iff (L : ℝ) (z w : ℝ × ℝ) :
    projection L z = projection L w ↔ ∃ n : ℤ, translate L n z = w := by
  constructor
  · intro h
    have h₁ : (w.1 : AddCircle L) = z.1 := (congrArg Prod.fst h).symm
    have hz : ((w.1 - z.1 : ℝ) : AddCircle L) = 0 := by
      rw [AddCircle.coe_sub, h₁, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff L).mp hz
    refine ⟨n, Prod.ext ?_ (congrArg (Prod.snd : AddCircle L × ℝ → ℝ) h)⟩
    change z.1 + n • L = w.1
    rw [hn]
    abel
  · rintro ⟨n, rfl⟩
    exact (same_projection L n z).symm

/-- A lifted path starting at z has a linearly increasing arclength coordinate.
The integer n may be negative or zero. -/
def segment (L : ℝ) (n : ℤ) (z : ℝ × ℝ) : Path z (translate L n z) where
  toFun t := (z.1 + (t : ℝ) * (n • L), z.2)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [translate]

/-- Its projection is a closed loop at the indicated point of the cylinder. -/
def circuit (L : ℝ) (n : ℤ) (z : ℝ × ℝ) : Path (projection L z) (projection L z) :=
  ((segment L n z).map (by
    change Continuous (fun p : ℝ × ℝ => ((p.1 : AddCircle L), p.2))
    fun_prop)).cast rfl (same_projection L n z).symm

/-- Every continuous lift of the projected circuit with the prescribed starting
point is that straight segment. Its horizontal endpoint is displaced by nL. -/
theorem unroll_circuit (L : ℝ) (n : ℤ) (z : ℝ × ℝ) (q : C(I, ℝ × ℝ))
    (start : q 0 = z) (lift : ∀ t, projection L (q t) = circuit L n z t) :
    (∀ t, q t = segment L n z t) ∧ q 1 = translate L n z := by
  let cov := AddCircle.isCoveringMap_coe L
  have h₁ : (fun t => (q t).1) = fun t => (segment L n z t).1 := by
    apply cov.eq_of_comp_eq (continuous_fst.comp q.continuous)
      (continuous_fst.comp (segment L n z).continuous) _ 0
    · change (q 0).1 = (segment L n z 0).1
      rw [start, (segment L n z).source]
    · exact funext fun t => congrArg (Prod.fst : AddCircle L × ℝ → AddCircle L) (lift t)
  have allEq (t : I) : q t = segment L n z t :=
    Prod.ext (congrFun h₁ t) (congrArg (Prod.snd : AddCircle L × ℝ → ℝ) (lift t))
  exact ⟨allEq, (allEq 1).trans (segment L n z).target⟩

/-- For positive circumference the developed endpoint returns to the original
lift precisely when the winding number is zero. -/
theorem lift_closes_iff (L : ℝ) (hL : 0 < L) (n : ℤ) (z : ℝ × ℝ)
    (q : C(I, ℝ × ℝ)) (start : q 0 = z)
    (lift : ∀ t, projection L (q t) = circuit L n z t) :
    q 1 = z ↔ n = 0 := by
  rw [(unroll_circuit L n z q start lift).2]
  constructor
  · intro h
    have hp : z.1 + n • L = z.1 := congrArg Prod.fst h
    rw [add_eq_left, zsmul_eq_mul, mul_eq_zero] at hp
    exact_mod_cast hp.resolve_right hL.ne'
  · rintro rfl
    simp [translate]

end RicciFlowStacksProject.CylinderDevelopment
end

#print axioms RicciFlowStacksProject.CylinderDevelopment.same_projection
#print axioms RicciFlowStacksProject.CylinderDevelopment.projection_eq_iff
#print axioms RicciFlowStacksProject.CylinderDevelopment.unroll_circuit
#print axioms RicciFlowStacksProject.CylinderDevelopment.lift_closes_iff
