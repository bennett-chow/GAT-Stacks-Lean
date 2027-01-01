import Mathlib.Algebra.Category.ModuleCat.AB

/-! # Exact coproducts of modules with independent ring and carrier universes

The standard forgetful-functor proof of exactness works without requiring the ring and its
module carriers to live in the same universe. In particular it applies to large real modules.
-/

open CategoryTheory CategoryTheory.Limits

universe uModule uRing

namespace ModuleCat

/-- Coproducts of modules are exact, with the ring universe independent of the module universe. -/
theorem hasExactColimitsOfShape_discrete (R : Type uRing) [Ring R] (ι : Type uModule) :
    HasExactColimitsOfShape (Discrete ι) (ModuleCat.{uModule} R) :=
  HasExactColimitsOfShape.domain_of_functor (Discrete ι)
    (forget₂ (ModuleCat.{uModule} R) AddCommGrpCat.{uModule})

end ModuleCat
