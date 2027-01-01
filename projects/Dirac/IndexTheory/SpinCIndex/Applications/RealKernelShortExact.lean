import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! Generic kernel-sequence snake argument, retained in a disjoint Air module.
Adapted from the owner integral gluing source; no owner file is changed. -/

noncomputable section
namespace IndexTheory.SpinCIndex.RealKernelShortExact
open CategoryTheory CategoryTheory.Limits
universe u

/-- For a morphism of short exact sequences whose LEFT component is epi,
the sequence of kernels is short exact. The last surjectivity comes from the
snake lemma and the vanishing cokernel of that actual left component. -/
theorem kernel_shortExact {C : Type*} [Category* C] [Abelian C]
    {S T : ShortComplex C} (φ : S ⟶ T) [Epi φ.τ₁]
    (hS : S.ShortExact) (hT : T.ShortExact) : (kernel φ).ShortExact := by
  let Q : ShortComplex.SnakeInput C :=
    { L₀ := kernel φ
      L₁ := S
      L₂ := T
      L₃ := cokernel φ
      v₀₁ := kernel.ι φ
      v₁₂ := φ
      v₂₃ := cokernel.π φ
      w₀₂ := kernel.condition φ
      w₁₃ := cokernel.condition φ
      h₀ := kernelIsKernel φ
      h₃ := cokernelIsCokernel φ
      L₁_exact := hS.exact
      epi_L₁_g := hS.epi_g
      L₂_exact := hT.exact
      mono_L₂_f := hT.mono_f }
  have hz : IsZero Q.L₃.X₁ := CokernelCofork.IsColimit.isZero_of_epi Q.h₃τ₁
  have : Mono Q.L₁.f := hS.mono_f
  refine
    { exact := Q.L₀_exact
      mono_f := Q.mono_L₀_f
      epi_g := ?_ }
  exact (Q.L₁'.exact_iff_epi (hz.eq_zero_of_tgt Q.δ)).mp Q.L₁'_exact

/-- In a short-exact comparison, quasi-isomorphisms in positions two and
three imply one in position one, using the actual opposite homology sequence. -/
theorem quasiIso_first {c : ComplexShape ℕ}
    {S T : ShortComplex (HomologicalComplex (ModuleCat.{u} ℝ) c)} (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact)
    (h₂ : QuasiIso φ.τ₂) (h₃ : QuasiIso φ.τ₃) : QuasiIso φ.τ₁ := by
  let F := HomologicalComplex.opFunctor (ModuleCat.{u} ℝ) c
  have h := HomologicalComplex.HomologySequence.quasiIso_τ₃
    (F.mapShortComplex.map (ShortComplex.opMap φ))
    (hT.op.map_of_exact F) (hS.op.map_of_exact F)
    (inferInstanceAs (QuasiIso (F.map φ.τ₃.op)))
    (inferInstanceAs (QuasiIso (F.map φ.τ₂.op)))
  exact (HomologicalComplex.quasiIso_opFunctor_map_iff φ.τ₁).mp h

end IndexTheory.SpinCIndex.RealKernelShortExact
