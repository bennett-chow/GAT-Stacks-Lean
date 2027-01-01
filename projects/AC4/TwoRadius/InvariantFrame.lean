import TwoRadius.PrincipalOrbit

/-! Normalize fixed Lie algebra generators by their orbit lengths.
The unnormalized frame has constant SU(2) brackets and commutes with
the radial coordinate field. -/
open Bundle Set Filter Topology VectorField
open scoped Manifold ContDiff RealInnerProductSpace
noncomputable section
namespace TwoRadius.Orbit
open TwoRadius.Frame
open TwoRadius.Frame.Axis

def frameLength (a b c : ℝ → ℝ) : Axis → ℝ → ℝ
  | r => fun _ => 1
  | i => a
  | j => b
  | k => c

def standardBracket := (Frame.Rates.mk 0 0 0 2 2 2).bracket

private theorem normalized_coefficients {a b c : ℝ → ℝ} {t : ℝ}
    (pa : 0<a t) (pb : 0<b t) (pc : 0<c t) (u v l : Axis) (C : ℝ)
    (eqn : -(frameLength a b c v t * (deriv (frameLength a b c u) t * (if v=r then 1 else 0))) *
      (if l=u then 1 else 0) + frameLength a b c u t *
      (deriv (frameLength a b c v) t * (if u=r then 1 else 0) * (if l=v then 1 else 0) +
      frameLength a b c v t*C) = standardBracket u v l*frameLength a b c l t) :
    C=(orbitRates a b c t).bracket u v l := by
  cases u <;> cases v <;> cases l <;>
    simp [frameLength,standardBracket,Frame.Rates.bracket,orbitRates,logRate,pa.ne',pb.ne',pc.ne'] at eqn ⊢ <;>
    first | assumption | (field_simp [pa.ne',pb.ne',pc.ne']; linear_combination eqn)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

def invariantFields (X : Fields I (M := M)) (s : M → ℝ) (a b c : ℝ → ℝ) : Fields I (M := M) :=
  fun u => (frameLength a b c u ∘ s) • X u

/-- An orthonormal frame whose unnormalized fields satisfy the constant
SU(2) Lie brackets yields the principal patch used by the curvature
calculation. No derivatives of the orbit coefficients occur in the
bracket hypothesis. -/
theorem PrincipalPatch.of_invariant_fields
    {X : Fields I (M := M)} {U : Set M} {s : M → ℝ} {a b c : ℝ → ℝ}
    (O : OrthonormalPatch I X U) (ds : ∀ p∈U, MDiffAt s p)
    (normal : ∀ p∈U, ∀ u, mvfderiv I s p (X u p)=if u=r then 1 else 0)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c)
    (positive : ∀ p∈U, 0<a (s p) ∧ 0<b (s p) ∧ 0<c (s p))
    (brackets : ∀ p∈U, ∀ u v l, inner ℝ (X l p)
      (mlieBracket I (invariantFields I X s a b c u) (invariantFields I X s a b c v) p)=
      standardBracket u v l*frameLength a b c l (s p)) : PrincipalPatch I X U s a b c := by
  refine ⟨O,ds,normal,?_⟩
  intro p hp
  funext u v l
  let len := frameLength a b c
  have lenReg (u : Axis) : DifferentiableAt ℝ (len u) (s p) := by
    cases u <;> first | exact differentiableAt_const _ | exact sa.differentiable (by simp) _ |
      exact sb.differentiable (by simp) _ | exact sc.differentiable (by simp) _
  have Lreg (u : Axis) : MDiffAt (len u ∘ s) p :=
    (lenReg u).mdifferentiableAt.comp p (ds p hp)
  have dL (u v : Axis) : mvfderiv I (len u ∘ s) p (X v p)=deriv (len u) (s p)*(if v=r then 1 else 0) := by
    rw [radial_chain_rule I (ds p hp) (lenReg u).hasDerivAt,normal p hp v]
  obtain ⟨B,hB⟩ := O.basis p hp
  have gram (u v : Axis) : inner ℝ (X u p) (X v p)=if u=v then 1 else 0 := by rw [← hB,← hB,B.inner_eq_ite]
  have eqn := brackets p hp u v l
  change inner ℝ (X l p) (mlieBracket I ((len u ∘ s) • X u) ((len v ∘ s) • X v) p)=_ at eqn
  rw [mlieBracket_smul_left (Lreg u) (O.regular p hp u),
    mlieBracket_smul_right (Lreg v) (O.regular p hp v)] at eqn
  simp only [Pi.smul_apply',map_smul,smul_eq_mul,inner_add_right,real_inner_smul_right,gram,dL,
    Function.comp_apply] at eqn
  exact normalized_coefficients (positive p hp).1 (positive p hp).2.1 (positive p hp).2.2 u v l _ eqn

end TwoRadius.Orbit
