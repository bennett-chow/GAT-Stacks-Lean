/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic

/-! # Why a cusped hyperbolic core cannot be Seifert fibered

The circle-transport homotopy intertwines its two end loops in the
fundamental groupoid. A normal cyclic generator of infinite order is
conjugated to itself or its inverse. We test that condition on actual
determinant-one matrices over the complex numbers, modulo sign, and measure
the infinite-volume direction of the resulting translation quotient.
-/

set_option autoImplicit false
noncomputable section

open Matrix Real Set Filter CategoryTheory
open scoped MatrixGroups Interval
namespace RicciFlow.Geometrization.SeifertFiberHolonomy

abbrev Angle := AddCircle (1 : ℝ)

/-- Naturality of the actual cylinder of parametrized circles. The path
traced by the marked angle intertwines the two images of each source loop. -/
-- BEGIN READER transported_circle
theorem transported_circle {M : Type*} [TopologicalSpace M] {f g : C(Angle, M)}
    (H : f.Homotopy g) (q : Path (0 : Angle) 0) :
    ((q.map f.continuous).trans (H.evalAt 0)).Homotopic
      ((H.evalAt 0).trans (q.map g.continuous)) := by
  exact Path.Homotopic.map_trans_evalAt H q
-- END READER transported_circle

/-- Conjugation preserving an infinite cyclic subgroup sends its generator
to one of its two primitive generators, including the orientation reversal. -/
-- BEGIN READER signed_conjugate
theorem signed_conjugate {G : Type*} [Group G] {x : G} (hx : ¬ IsOfFinOrder x)
    (hn : (Subgroup.zpowers x).Normal) (g : G) :
    g*x*g⁻¹ = x ∨ g*x*g⁻¹ = x⁻¹ := by
  have hxg : x ∈ Subgroup.zpowers x := ⟨1, zpow_one x⟩
  obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp (hn.conj_mem x hxg g)
  obtain ⟨n,hn'⟩ := Subgroup.mem_zpowers_iff.mp (hn.conj_mem x hxg g⁻¹)
  have hnm : n*m = 1 := by
    apply (injective_zpow_iff_not_isOfFinOrder.mpr hx)
    change x^(n*m) = x^(1 : ℤ)
    rw [zpow_mul, hn', conj_zpow, hm, zpow_one]
    group
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm m n ▸ hnm) with h | h
  · left
    simpa [h] using hm.symm
  · right
    simpa [h] using hm.symm
-- END READER signed_conjugate

/-- Matrix of the horizontal boundary translation z ↦ z+v. -/
def translation (v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1,v;0,1]

/-- Normalizing the projective parabolic generator gives an upper triangular
matrix with complex similarity multiplier +1 or -1. Both signs of an
SL representative for the same projective transformation are allowed. -/
-- BEGIN READER projective_normalizer
theorem projective_normalizer (A : SL(2, ℂ)) {v w : ℂ} (hv : v ≠ 0)
    (hw : w = v ∨ w = -v)
    (hproj : A.val * translation v = translation w * A.val ∨
      A.val * translation v = -(translation w * A.val)) :
    A 1 0 = 0 ∧ A 1 1 ≠ 0 ∧ (A 0 0 / A 1 1 = 1 ∨ A 0 0 / A 1 1 = -1) := by
  have det : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have h := A.property
    rw [Matrix.det_fin_two] at h
    exact h
  have wn : w ≠ 0 := by rcases hw with rfl | rfl <;> simpa using hv
  rcases hproj with h | h
  · have top := congrFun (congrFun h 0) 0
    have off := congrFun (congrFun h 0) 1
    simp [translation, Matrix.mul_apply, Fin.sum_univ_two] at top off
    have c : A 1 0 = 0 := top.resolve_left wn
    have d : A 1 1 ≠ 0 := by intro hd; simp [c,hd] at det
    refine ⟨c,d,?_⟩
    rcases hw with rfl | rfl
    · left
      apply (div_eq_iff d).mpr
      apply mul_right_cancel₀ hv
      linear_combination off
    · right
      apply (div_eq_iff d).mpr
      apply mul_right_cancel₀ hv
      linear_combination off
  · have low : A 1 0 = -A 1 0 := by
      simpa [translation, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        using congrFun (congrFun h 1) 0
    have diag : A 1 0*v+A 1 1 = -A 1 1 := by
      simpa [translation, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        using congrFun (congrFun h 1) 1
    have c : A 1 0 = 0 := by linear_combination low/2
    have d : A 1 1 = 0 := by rw [c] at diag; linear_combination diag/2
    simp [c,d] at det
-- END READER projective_normalizer

/-- An orientation-preserving similarity fixing infinity acts on upper
half-space by scaling Euclidean height by the absolute complex multiplier. -/
def liftAffine (a b : ℂ) (ha : a ≠ 0) (p : ℂ × Set.Ioi (0 : ℝ)) :
    ℂ × Set.Ioi (0 : ℝ) :=
  (a*p.1+b, ⟨‖a‖*p.2.1, mul_pos (norm_pos_iff.mpr ha) p.2.2⟩)

/-- Multiplier -1 fixes every point of the vertical geodesic above b/2
and moves a point off that geodesic, so the action cannot be free. -/
-- BEGIN READER reversing_multiplier_axis
theorem reversing_multiplier_axis (b : ℂ) (y : Set.Ioi (0 : ℝ)) :
    liftAffine (-1) b (by norm_num) (b/2,y) = (b/2,y) ∧
    liftAffine (-1) b (by norm_num) (b/2+1,y) ≠ (b/2+1,y) := by
  constructor
  · apply Prod.ext
    · change -1*(b/2)+b = b/2
      ring
    · apply Subtype.ext
      simp [liftAffine]
  · intro h
    have he := congrArg Prod.fst h
    change -1*(b/2+1)+b = b/2+1 at he
    have htwo : (2 : ℂ) = 0 := by linear_combination -he
    norm_num at htwo
-- END READER reversing_multiplier_axis

/-- Integrate the actual curvature -1 volume density over the slab in one
Euclidean fundamental parallelogram, from height 1/R to height one. -/
-- BEGIN READER lower_slab_volume
theorem lower_slab_volume (area : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    (∫ y in (1/R)..1, area * y^(-3 : ℤ)) = area/2*(R^2-1) := by
  have hpos : 0 < R := by linarith
  have hbound : 1/R ≤ 1 := (div_le_one hpos).mpr hR
  have hn : (0:ℝ) ∉ [[1/R,1]] := by
    rw [uIcc_of_le hbound]
    exact fun h => (not_le_of_gt (one_div_pos.mpr hpos)) h.1
  rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, hn⟩)]
  norm_num [zpow_neg, hpos.ne']
  ring
-- END READER lower_slab_volume

/-- For positive Euclidean base area those finite slab volumes grow beyond
every bound. This is the wide direction of the full translation quotient. -/
-- BEGIN READER lower_slab_unbounded
theorem lower_slab_unbounded {area : ℝ} (hA : 0 < area) :
    Tendsto (fun R : ℝ => ∫ y in (1/R)..1, area * y^(-3 : ℤ)) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [eventually_ge_atTop (max 1 (2*B/area+1))] with R hR
  have hR1 : 1 ≤ R := (le_max_left ..).trans hR
  have hRB : 2*B/area ≤ R-1 := by
    linarith [(le_max_right 1 (2*B/area+1)).trans hR]
  rw [lower_slab_volume area hR1]
  have hlin := (div_le_iff₀ hA).mp hRB
  have hquad : 0 ≤ area*(R*(R-1)) := by positivity
  nlinarith
-- END READER lower_slab_unbounded

end RicciFlow.Geometrization.SeifertFiberHolonomy

#print axioms RicciFlow.Geometrization.SeifertFiberHolonomy.transported_circle
#print axioms RicciFlow.Geometrization.SeifertFiberHolonomy.signed_conjugate
#print axioms RicciFlow.Geometrization.SeifertFiberHolonomy.projective_normalizer
#print axioms RicciFlow.Geometrization.SeifertFiberHolonomy.reversing_multiplier_axis
#print axioms RicciFlow.Geometrization.SeifertFiberHolonomy.lower_slab_volume
#print axioms RicciFlow.Geometrization.SeifertFiberHolonomy.lower_slab_unbounded
