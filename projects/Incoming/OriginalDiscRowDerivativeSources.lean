/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRowDerivative
import OriginalDiscRowLiftSources

/-! # Kernel on an exceptional branch from its affine evaluations -/
noncomputable section
open scoped nonZeroDivisors Topology
open Set Filter DifferentialGeometry.ComplexDifferential
namespace DifferentialGeometry.PDE.RicciFlow

variable (A : Type*) [CommRing A] {K : Type*} [Field K] [Algebra A K]
variable {ι : Type*}

/-- An exceptional branch over an affine target of dimension
at most n+1. Assume vanishing only for the individual cleared entries.
Each entry may use its own neighborhood. -/
def nativeDiscRowKernelContract [Algebra ℂ A] (x : ι → K) : Prop :=
  (∃ i, x i = 1) →
  ∀ n : ℕ, Algebra.trdeg ℂ A ≤ ↑(n + 1) →
    ∀ (m : ℕ) (e : Model n → A →ₐ[ℂ] ℂ) (z : Fin m → A) (y : Model n)
      (L : Model n →L[ℂ] (Fin m → ℂ)),
      HasStrictFDerivAt (fun w i => e w (z i)) L y →
      (∀ a ∈ nativeDiscDenominators A x, ∀ i, ∀ b : A, algebraMap A K b = a • x i →
        ∀ᶠ w in 𝓝 y, e w b = 0) →
      ∃ v : Model n, v ≠ 0 ∧ L v = 0

/-- At the fixed branch point the elements vanishing as germs
form an ideal. This lets us use the polynomial relation without
intersecting a potentially infinite collection of neighborhoods. -/
theorem native_disc_row_kernel [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [IsFractionRing A K] [Finite ι] [Algebra ℂ A] (x : ι → K) :
    nativeDiscRowKernelContract A x := by
  intro hx n hn m e z y L hd h
  let I : Ideal A :=
    { carrier := {a | ∀ᶠ w in 𝓝 y, e w a = 0}
      zero_mem' := Eventually.of_forall fun w => map_zero _
      add_mem' := by
        intro a b ha hb
        exact (Filter.Eventually.and ha hb).mono fun w hw => by
          rw [map_add, hw.1, hw.2, add_zero]
      smul_mem' := by
        intro a b hb
        exact Filter.Eventually.mono hb fun w hw => by
          rw [smul_eq_mul, map_mul, hw, mul_zero] }
  have hi : nativeDiscEntryIdeal A x ≤ I := by
    apply Ideal.span_le.mpr
    rintro b ⟨a, ha, i, hi⟩
    exact h a ha i b hi
  apply native_disc_row_derivative A n m e z y L hd
  intro t
  obtain ⟨p, hp, he⟩ := native_disc_row_relation A x hx n hn t
  exact ⟨p, hp, hi he⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_row_kernel))

end DifferentialGeometry.PDE.RicciFlow
end
