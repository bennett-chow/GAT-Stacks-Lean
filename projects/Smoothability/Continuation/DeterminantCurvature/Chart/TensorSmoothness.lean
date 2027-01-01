import Continuation.DeterminantCurvature.Chart.CurvatureTwoForm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import TauCeti.Analysis.Normed.Module.Alternating.Alternatization

/-! Selected original chart-curvature slice. See the project notes and provenance.json. -/

open DifferentialGeometry.Geometry.Connection
open scoped ContDiff
namespace IndexTheory.Index
noncomputable section
variable {P V F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem contDiffAt_multilinear_of_pointwise {k : ℕ} {n : ℕ∞ω}
    {T : P → ContinuousMultilinearMap ℝ (fun _ : Fin k => V) F} {x : P}
    (hT : ∀ v, ContDiffAt ℝ n (fun y => T y v) x) : ContDiffAt ℝ n T x := by
  induction k with
  | zero =>
    have h := (continuousMultilinearCurryFin0 ℝ V F).symm.contDiff.contDiffAt.comp x (hT 0)
    convert h using 1
    ext y v
    exact congrArg (T y) (Subsingleton.elim _ _)
  | succ k ih =>
    have hc : ContDiffAt ℝ n (fun y => (T y).curryLeft) x := by
      rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
      intro u
      exact (ih (fun v => hT (Fin.cons u v))).contDiffWithinAt
    have h := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k+1) => V) F).symm.contDiff.contDiffAt.comp x hc
    convert h using 1
    funext y
    exact ((continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k+1) => V) F).symm_apply_apply (T y)).symm

/-- Pointwise smoothness of a finite-dimensional alternating form implies
smoothness in the normed space of continuous alternating maps. -/
theorem contDiffAt_alternating_of_pointwise {k : ℕ} {n : ℕ∞ω}
    {T : P → V [⋀^Fin k]→L[ℝ] F} {x : P}
    (hT : ∀ v, ContDiffAt ℝ n (fun y => T y v) x) : ContDiffAt ℝ n T x := by
  let : NeZero ((Fintype.card (Fin k)).factorial : ℝ) :=
    ⟨by exact_mod_cast Nat.factorial_ne_zero (Fintype.card (Fin k))⟩
  let L := ((Fintype.card (Fin k)).factorial : ℝ)⁻¹ •
    (ContinuousMultilinearMap.alternatizationCLM (𝕜 := ℝ) (ι := Fin k) (E := V) (F := F))
  have h := L.contDiff.contDiffAt.comp x
    (contDiffAt_multilinear_of_pointwise (T := fun y => (T y).toContinuousMultilinearMap) hT)
  simpa only [L, Function.comp_def, smul_apply,
    ContinuousAlternatingMap.inv_factorial_smul_alternatizationCLM] using h

omit [FiniteDimensional ℝ V] in
/-- Curvature loses one derivative from its connection coefficients. -/
theorem contDiffAt_connectionFormCurvature_apply {n : ℕ∞ω}
    {A : V → V →L[ℝ] F →L[ℝ] F} {x : V}
    (hA : ContDiffAt ℝ (n + 1) A x) (X Y : V) (u : F) :
    ContDiffAt ℝ n (fun y => connectionFormCurvature A y X Y u) x := by
  have hA0 : ContDiffAt ℝ n A x := hA.of_le (by exact le_self_add)
  have hd := hA.fderiv_right (m := n) le_rfl
  have hdXY : ContDiffAt ℝ n (fun y => fderiv ℝ A y X Y u) x :=
    ((hd.clm_apply (contDiffAt_const (c := X))).clm_apply (contDiffAt_const (c := Y))).clm_apply
    (contDiffAt_const (c := u))
  have hdYX : ContDiffAt ℝ n (fun y => fderiv ℝ A y Y X u) x :=
    ((hd.clm_apply (contDiffAt_const (c := Y))).clm_apply (contDiffAt_const (c := X))).clm_apply
    (contDiffAt_const (c := u))
  have hAX : ContDiffAt ℝ n (fun y => A y X) x := hA0.clm_apply (contDiffAt_const (c := X))
  have hAY : ContDiffAt ℝ n (fun y => A y Y) x := hA0.clm_apply (contDiffAt_const (c := Y))
  exact ((hdXY.sub hdYX).add (hAX.clm_apply (hAY.clm_apply contDiffAt_const))).sub
    (hAY.clm_apply (hAX.clm_apply contDiffAt_const))

end
end IndexTheory.Index
