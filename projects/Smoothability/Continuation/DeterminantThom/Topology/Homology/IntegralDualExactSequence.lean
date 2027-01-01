/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.IntegralSmallCochainComparison
import Continuation.DeterminantThom.Topology.Homology.IntegralSmallChainSplitting
import Mathlib.CategoryTheory.Limits.Yoneda

/-! # IntegralDualExactSequence
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralDualExactSequence
open CategoryTheory CategoryTheory.Limits Opposite DifferentialGeometry.Topology
open IntegralSmallCochainComparison
universe u

/-- The same integral linear-Yoneda dual, applied to an actual short chain
sequence with the contravariant order reversed. -/
def dualSequence (S : ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ)) :
    ShortComplex (CochainComplex (ModuleCat.{u} ℤ) ℕ) :=
  (S.op.map (HomologicalComplex.opFunctor (ModuleCat.{u} ℤ) (.down ℕ))).map
    (((linearYoneda ℤ (ModuleCat.{u} ℤ)).obj integralSingularCoefficients).mapHomologicalComplex
      (ComplexShape.down ℕ).symm)

/-- Integral dual exactness requires, and here explicitly consumes, actual
degreewise surjectivity of the dual restriction. -/
theorem shortExact_of_surjective (S : ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ))
    (hS : S.ShortExact)
    (hsurj : ∀ n, Function.Surjective ((dualSequence S).g.f n)) :
    (dualSequence S).ShortExact := by
  let F := (linearYoneda ℤ (ModuleCat.{u} ℤ)).obj integralSingularCoefficients
  have : PreservesLimits (F ⋙ forget (ModuleCat.{u} ℤ)) :=
    inferInstanceAs (PreservesLimits (yoneda.obj integralSingularCoefficients))
  have : PreservesLimits F := preservesLimits_of_reflects_of_preserves F (forget _)
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let T := (S.map (HomologicalComplex.eval (ModuleCat.{u} ℤ) (.down ℕ) n)).op
  have hT : T.ShortExact :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS n).op
  have := hT.mono_f
  change (T.map F).ShortExact
  exact
    { exact := hT.exact.map_of_mono_of_preservesKernel F hT.mono_f inferInstance
      mono_f := inferInstanceAs (Mono (F.map T.f))
      epi_g := (ModuleCat.epi_iff_surjective _).mpr (hsurj n) }

/-- A genuine degreewise projective quotient produces a splitting and hence
the required integral dual surjectivity. No Hom(-, Z) exactness is assumed. -/
theorem shortExact_of_projective (S : ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ))
    (hS : S.ShortExact) (hP : ∀ n, Projective (S.X₃.X n)) :
    (dualSequence S).ShortExact := by
  apply shortExact_of_surjective S hS
  intro n φ
  let F := HomologicalComplex.eval (ModuleCat.{u} ℤ) (.down ℕ) n
  let T := S.map F
  let : Projective T.X₃ := hP n
  let s := (hS.map_of_exact F).splittingOfProjective
  refine ⟨s.r ≫ φ, ?_⟩
  change T.f ≫ (s.r ≫ φ) = φ
  rw [← Category.assoc, s.f_r, Category.id_comp]

end IndexTheory.Index.IntegralDualExactSequence
