import TwoRadius.InvariantFrame
import TwoRadius.OrbitSymmetry

open Bundle Set Filter Topology VectorField
open scoped Manifold ContDiff RealInnerProductSpace
noncomputable section
namespace TwoRadius.Orbit
open TwoRadius.Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- Unit fields made from the radial field and the bracket-normalized generators. -/
def unitOrbitFields (Y : Fields I (M := M)) (s : M → ℝ) (a b c : ℝ → ℝ) : Fields I (M := M) :=
  fun u p => (frameLength a b c u (s p))⁻¹ • Y u p

/-- Construct the diagonal manifold chart from unnormalized fields. The tangent
half turns force their orthogonality. Dimension four gives spanning after
normalization, and the Lie brackets are imposed as vector-field identities. -/
theorem PrincipalPatch.of_half_turn_generators
    {Y : Fields I (M := M)} {U : Set M} {s : M → ℝ} {a b c : ℝ → ℝ}
    (dim : Module.finrank ℝ E=4) (op : IsOpen U) (reg : ∀ p∈U, ∀ u, MDiffAt (T% (Y u)) p)
    (ds : ∀ p∈U, MDiffAt s p) (normal : ∀ p∈U, ∀ u, mvfderiv I s p (Y u p)=if u=.r then 1 else 0)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c)
    (positive : ∀ p∈U, 0<a (s p) ∧ 0<b (s p) ∧ 0<c (s p))
    (lengths : ∀ p∈U, ∀ u, ‖Y u p‖=frameLength a b c u (s p))
    (turn : ∀ p∈U, ∀ ax : Axis, ax≠.r → ∃ L : TangentSpace I p →ₗᵢ[ℝ] TangentSpace I p,
      ∀ u, L (Y u p)=halfSign ax u • Y u p)
    (brackets : ∀ p∈U, ∀ u v, mlieBracket I (Y u) (Y v) p=∑ l, standardBracket u v l • Y l p) :
    PrincipalPatch I (unitOrbitFields I Y s a b c) U s a b c := by
  let X := unitOrbitFields I Y s a b c
  let len := frameLength a b c
  have pos {p : M} (hp : p∈U) (u : Axis) : 0<len u (s p) := by
    cases u <;> first | exact zero_lt_one | exact (positive p hp).1 |
      exact (positive p hp).2.1 | exact (positive p hp).2.2
  have undo {p : M} (hp : p∈U) (u : Axis) : len u (s p) • X u p=Y u p := by
    change len u (s p) • ((len u (s p))⁻¹ • Y u p)=_
    rw [smul_smul,mul_inv_cancel₀ (pos hp u).ne',one_smul]
  have basis {p : M} (hp : p∈U) : ∃ B : OrthonormalBasis Axis ℝ (TangentSpace I p), ∀ u, B u=X u p := by
    have on : Orthonormal ℝ (fun u => X u p) := by
      constructor
      · intro u
        change ‖(len u (s p))⁻¹ • Y u p‖=1
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pos hp u)),lengths p hp u]
        exact inv_mul_cancel₀ (pos hp u).ne'
      · intro u v ne
        change inner ℝ (_ • Y u p) (_ • Y v p)=0
        rw [real_inner_smul_left,real_inner_smul_right,diagonal_of_half_turns _ (turn p hp) ne]
        ring
    have card : Fintype.card Axis=Module.finrank ℝ (TangentSpace I p) :=
      (show Fintype.card Axis=4 by decide).trans dim.symm
    have full := on.linearIndependent.span_eq_top_of_card_eq_finrank' card
    exact ⟨OrthonormalBasis.mk on full.ge,fun u => congrFun (OrthonormalBasis.coe_mk on full.ge) u⟩
  have ortho : OrthonormalPatch I X U := by
    refine ⟨op,?_,fun _ hp => basis hp⟩
    intro p hp u
    have dl : DifferentiableAt ℝ (len u) (s p) := by
      cases u <;> first | exact differentiableAt_const _ | exact sa.differentiable (by simp) _ |
        exact sb.differentiable (by simp) _ | exact sc.differentiable (by simp) _
    exact ((dl.inv (pos hp u).ne').mdifferentiableAt.comp p (ds p hp)).smul_section (reg p hp u)
  refine PrincipalPatch.of_invariant_fields I ortho ds ?_ sa sb sc positive ?_
  · intro p hp u
    change mvfderiv I s p ((len u (s p))⁻¹ • Y u p)=_
    rw [map_smul,smul_eq_mul,normal p hp]
    by_cases h : u=.r
    · subst u; simp [len,frameLength]
    · simp [h]
  · intro p hp u v l
    have eq (slot : Axis) : invariantFields I X s a b c slot =ᶠ[𝓝 p] Y slot :=
      Filter.eventuallyEq_of_mem (op.mem_nhds hp) (fun _ h => undo h slot)
    rw [(eq u).mlieBracket_vectorField_eq (eq v),brackets p hp,inner_sum]
    obtain ⟨B,hB⟩ := basis hp
    have prod (slot : Axis) : inner ℝ (X l p) (Y slot p)=len slot (s p)*(if l=slot then 1 else 0) := by
      rw [← undo hp slot,real_inner_smul_right,← hB,← hB,B.inner_eq_ite]
    change ∑ slot, inner ℝ (X l p) (standardBracket u v slot • Y slot p)=_
    simp [real_inner_smul_right,prod,mul_ite,len]

end TwoRadius.Orbit
