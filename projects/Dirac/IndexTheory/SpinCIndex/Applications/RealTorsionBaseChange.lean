import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Real scalar extension of a map with torsion kernel

Flatness of R over Z identifies the new kernel with the image of the
realification of the old kernel. Every pure tensor with a torsion vector
vanishes. This proves injectivity without replacing the original modules
by chosen torsion-free quotients or assuming finite generation.
-/

noncomputable section
open TensorProduct
namespace IndexTheory.SpinCIndex.RealTorsionBaseChange
local instance (priority := 2000) submoduleIntModule
    {A : Type*} [AddCommGroup A] [Module ℤ A] (P : Submodule ℤ A) :
    Module ℤ P := P.module

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℤ A] [Module ℤ B]

private theorem tmul_torsion (r : ℝ) (x : A) (n : ℤ) (hn : n ≠ 0) (hx : n • x = 0) :
    r ⊗ₜ[ℤ] x = 0 := by
  let f : A →+ (ℝ ⊗[ℤ] A) := (TensorProduct.mk ℤ ℝ A r).toAddMonoidHom
  have hz : n • f x = 0 := by rw [← map_zsmul, hx, map_zero]
  have h : (n : ℝ) • f x = 0 := by
    rw [Int.cast_smul_eq_zsmul]
    exact hz
  exact (smul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr hn)

/-- Real scalar extension kills a torsion kernel. -/
theorem injective_of_kernel_torsion (f : A →ₗ[ℤ] B)
    (hker : ∀ x : A, f x = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • x = 0) :
    Function.Injective (f.baseChange ℝ) := by
  have hz : AlgebraTensorModule.lTensor ℝ ℝ f.ker.subtype = 0 := by
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul r x =>
      obtain ⟨n, hn, hx⟩ := hker x.val x.property
      exact tmul_torsion r x.val n hn hx
    | add a b ha hb => simp_all
  apply (LinearMap.ker_eq_bot).mp
  change LinearMap.ker (AlgebraTensorModule.lTensor ℝ ℝ f) = ⊥
  rw [Module.Flat.ker_lTensor_eq, hz, LinearMap.range_zero]

end IndexTheory.SpinCIndex.RealTorsionBaseChange
