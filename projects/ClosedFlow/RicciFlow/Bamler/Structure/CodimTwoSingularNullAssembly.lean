/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BadRowOriginalTransport
import RicciFlow.Bamler.Structure.ModelChangeTransportAssembly
import RicciFlow.Bamler.Structure.CodimTwoKernelTail
import RicciFlow.Bamler.Structure.CodimTwoKernelTailAtAge
import RicciFlow.Bamler.Structure.CodimTwoConeTightness

/-! # `ν(𝒮) = 0` for `𝔽`-limits of bad rows, unconditionally

Bamler III, arXiv:2009.03243v2, proof of `Prop_eps_reg_codim_2` (Proposition 16.1): the
singular part of an `𝔽`-limit of bad rows is null below the top. The proof composes
`codimTwoLimitSingularNullGen_of_transport` (original radius covers transported to bad
rows) with Lane B's `originalToBadRowTransport`, which is proved. The input atlas comes from
the proved `canonicalSplittingRegularity_one`. The good-region step and the cone tightness
step then lose their `ν(𝒮) = 0` and kernel-tail inputs. Composition only.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

open Filter

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`ν(𝒮) = 0` for `𝔽`-limits of bad rows, unconditionally** (every dimension; `n = 0` is
vacuous because `finrank ℝ E ≠ 0`). -/
theorem codimTwoLimitSingularNullGen (n : ℕ) : CodimTwoLimitSingularNullGen.{u} E n := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · intro hne hdim
    exact absurd (hdim.trans h0) hne.out
  · have : NeZero n := ⟨by omega⟩
    intro hne
    exact codimTwoLimitSingularNullGen_of_transport (E := E) (n := n)
      originalToBadRowTransport

/-- **The good-region step over the regular-part smooth convergence and the flatness of the
regular part alone.** -/
theorem codimTwoGoodRegionGen_of_smooth_flat {n : ℕ}
    (hSmooth : RegularPartSmoothConvergenceStatement.{u} E n)
    (hFlat : CodimTwoLimitRegularFlatGen.{u} E n) :
    CodimTwoGoodRegionStatementGen.{u} E n :=
  codimTwoGoodRegionGen_of_limitChildren hSmooth hFlat (codimTwoLimitSingularNullGen (E := E) n)
    (codimTwoKernelTailGen E n)

/-- **The generic flat-limit scalar step over the same two inputs.** -/
theorem codimTwoFlatLimitScalarGen_of_smooth_flat {n : ℕ}
    (hSmooth : RegularPartSmoothConvergenceStatement.{u} E n)
    (hFlat : CodimTwoLimitRegularFlatGen.{u} E n) :
    CodimTwoFlatLimitScalarStatementGen.{u} E n :=
  codimTwoFlatLimitScalarGen_of_limitChildren hSmooth hFlat
    (codimTwoLimitSingularNullGen (E := E) n)
    (codimTwoKernelTailGen E n)

/-- **Cone tightness over the small-radius capture and the radial nullity alone.** -/
theorem codimTwoConeTightnessGen_of_radius_radial {n : ℕ}
    (hRad : RegularPartSmallRadiusAtAgeStatement.{u} E n)
    (hQ : CodimTwoRadialNullAtAgeGen.{u} E n) :
    CodimTwoConeTightnessStatementGen.{u} E n :=
  codimTwoConeTightnessGen_of_children (codimTwoLimitSingularNullGen (E := E) n) hRad
    (codimTwoKernelTailAtAgeGen E n) hQ

end RicciFlow.Bamler.Structure
