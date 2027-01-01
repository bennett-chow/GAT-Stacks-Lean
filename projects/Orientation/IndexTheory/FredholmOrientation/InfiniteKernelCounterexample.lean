import IndexTheory.FredholmOrientation.S06FieldInterface
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Tactic.Linter

/-! Why Fredholm hypotheses cannot be dropped from R5. For an infinite
real-dimensional complex normed space E, the SW-shaped maps G=0 and f=-p
have a surjective joint derivative but infinite-dimensional kernels. Every
nonzero circle orbit is compact, invariant and irreducible. Consequently
the requested finite-model neighborhood package is impossible. This uses
B=0, an even simpler quadratic term than the norm-square counterexample. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.FredholmOrientation.InfiniteKernelCounterexample

open Set Topology IndexTheory.Index S06FieldInterface

abbrev ZeroSpace := Fin 0 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def equation : (ℝ × E) →L[ℝ] ZeroSpace := 0

def curvature : (ℝ × E) →L[ℝ] ℝ := -(ContinuousLinearMap.fst ℝ ℝ E)

def orbit (v : E) (z : Circle) : ℝ × E := (0, (z : ℂ) • v)

/-- Every joint derivative is onto, regardless of the spinor dimension. -/
theorem joint_surjective (x : ℝ × E) :
    Function.Surjective ((fderiv ℝ equation x).prod (fderiv ℝ curvature x)) := by
  intro y
  refine ⟨(-y.2, 0), ?_⟩
  rw [(equation (E := E)).fderiv, (curvature (E := E)).fderiv]
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · exact neg_neg y.2

/-- A finite model of the actual joint kernel would force E to be finite. -/
theorem no_finite_model (hinfinite : ¬ FiniteDimensional ℝ E) (x : ℝ × E) (n : ℕ) :
    IsEmpty ((Fin n → ℝ) ≃L[ℝ]
      ((fderiv ℝ equation x).prod (fderiv ℝ curvature x)).ker) := by
  constructor
  intro e
  let A := (fderiv ℝ equation x).prod (fderiv ℝ curvature x)
  let : FiniteDimensional ℝ A.ker := Module.Finite.of_surjective
    e.toLinearEquiv.toLinearMap e.surjective
  let j : E →ₗ[ℝ] A.ker :=
    (LinearMap.inr ℝ ℝ E).codRestrict A.ker (by
      intro v
      change (fderiv ℝ equation x (0, v), fderiv ℝ curvature x (0, v)) = 0
      rw [(equation (E := E)).fderiv, (curvature (E := E)).fderiv]
      simp [equation, curvature])
  apply hinfinite
  exact FiniteDimensional.of_injective j (by
    intro v w h
    exact congrArg (fun y : A.ker => y.val.2) h)

/-- The original R5 conclusion is false without finite-kernel/Fredholm
control, even on one nonempty compact physical circle orbit. -/
theorem no_neighborhood (hinfinite : ¬ FiniteDimensional ℝ E)
    (v : E) (hv : v ≠ 0) :
    ¬ KernelOrientationNear equation curvature (0 : E) 0 := by
  intro h
  have hc : IsCompact (range (orbit v)) := isCompact_range (by unfold orbit; fun_prop)
  have hf : range (orbit v) ⊆ equationFiber equation curvature 0 := by
    rintro x ⟨z, rfl⟩
    simp [equationFiber, equation, curvature, orbit]
  have hn : ∀ x ∈ range (orbit v), (0 : E) + x.2 ≠ 0 := by
    rintro x ⟨z, rfl⟩
    simpa [orbit, smul_eq_zero, Circle.coe_ne_zero] using hv
  have hi : ∀ (z : Circle) x, x ∈ range (orbit v) →
      UniversalCircle4.shiftCircle 0 z x ∈ range (orbit v) := by
    rintro z x ⟨t, rfl⟩
    refine ⟨z * t, ?_⟩
    simp [orbit, UniversalCircle4.shiftCircle, Circle.coe_mul, mul_smul]
  obtain ⟨O, _, hKO, _, _, n, _, eK, _⟩ :=
    h (range (orbit v)) hc hf hn hi (fun x _ => joint_surjective x)
  let x : ↥(O ∩ equationFiber equation curvature 0) :=
    ⟨orbit v 1, hKO (mem_range_self 1), hf (mem_range_self 1)⟩
  exact (no_finite_model hinfinite x.val n).false (eK x)

end IndexTheory.FredholmOrientation.InfiniteKernelCounterexample

#lint- only unusedArguments simpNF checkType synTaut
