/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! # KernelShortExact
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.KernelShortExact
open CategoryTheory CategoryTheory.Limits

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

end IndexTheory.Index.KernelShortExact
