import IndexTheory.Index.SpinCDeterminantOrbitBase4
import IndexTheory.Index.OrbitAssociatedLine
import IndexTheory.Index.SpinCDeterminantConnection4
import Mathlib.Tactic.Linter

/-! The determinant line is the weight minus one associated line of its
actual unit-circle bundle. The fiber map evaluates an equivariant function
and multiplies by the SAME original unit vector, independently of its choice. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.DeterminantAssociatedFiber4
open Bundle Set Topology
open scoped Manifold ContDiff
open DeterminantCircle4 DeterminantOrbitBase4 OrbitPrincipalFiber OrbitAssociatedLine
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

def valueAt (q : QuotientBase (X := (circleCore C).TotalSpace))
    (p : Fiber q) (a : Line (-1) q) : ℂ :=
  a p * (p.val.snd : Circle).val

theorem valueAt_independent (q : QuotientBase (X := (circleCore C).TotalSpace))
    (p r : Fiber q) (a : Line (-1) q) :
    valueAt C q p a = valueAt C q r a := by
  obtain ⟨z,hz⟩ := exists_fiber_smul_eq p r
  rw [← hz]
  unfold valueAt
  rw [map_smulₛₗ]
  change (((z : ℂ)^(-1 : ℤ)) * a r) *
    ((z : ℂ) * (r.val.snd : Circle).val) = a r * (r.val.snd : Circle).val
  rw [zpow_neg_one]
  calc
    _ = ((z : ℂ)⁻¹ * (z : ℂ)) * (a r * (r.val.snd : Circle).val) := by ring
    _ = _ := by rw [inv_mul_cancel₀ z.coe_ne_zero,one_mul]

def fiberEquiv (q : QuotientBase (X := (circleCore C).TotalSpace)) :
    Line (-1) q ≃L[ℂ] C.determinantCore.Fiber (baseHomeomorph C q) :=
  (evaluation (-1) q ⟨q.out,Quotient.out_eq q⟩).trans
    ((ContinuousLinearEquiv.unitsEquivAut ℂ
      (Units.mk0 (q.out.snd : Circle).val (q.out.snd : Circle).coe_ne_zero)).trans
      (show ℂ ≃L[ℂ] C.determinantCore.Fiber (baseHomeomorph C q) from
        ContinuousLinearEquiv.refl ℂ ℂ))

theorem fiberEquiv_apply (q : QuotientBase (X := (circleCore C).TotalSpace))
    (p : Fiber q) (a : Line (-1) q) :
    (show ℂ from fiberEquiv C q a) = a p * (p.val.snd : Circle).val :=
  valueAt_independent C q ⟨q.out,Quotient.out_eq q⟩ p a

theorem fiberEquiv_zero (q : QuotientBase (X := (circleCore C).TotalSpace)) :
    fiberEquiv C q 0 = 0 := map_zero _

theorem fiberEquiv_ne_zero_iff (q : QuotientBase (X := (circleCore C).TotalSpace))
    (a : Line (-1) q) : fiberEquiv C q a ≠ 0 ↔ a ≠ 0 :=
  (fiberEquiv C q).map_ne_zero_iff

end IndexTheory.Index.Spin4.DeterminantAssociatedFiber4
#lint- only unusedArguments simpNF checkType synTaut
