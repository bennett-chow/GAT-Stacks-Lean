/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.AlternativeLink

/-! # Computable odd-parameter splitting of the alternative quaternion links -/

namespace QuaternionGroup.AlternativeLink

/-- For every positive odd left parameter, the actual effective quotient splits
by central sign absorption. Coprimality and freeness are not required. -/
def oddEquiv (m n : ℕ) [NeZero m] (hm : Odd m) (hn : Even n) (ε : ZMod 2) :
    Effective m n hn ε ≃* Multiplicative (ZMod m) × QuaternionGroup n :=
  CyclicCharacterLink.effectiveOddEquiv m hm (alternativeCharacter n hn ε)
    ⟨a n, a_half_mem_center n⟩ (a_half_sq n) (alternativeCharacter_half n hn ε)

/-- The forward map absorbs exactly the original diagonal sign on raw coordinates. -/
theorem oddEquiv_apply_mk (m n : ℕ) [NeZero m] (hm : Odd m) (hn : Even n) (ε : ZMod 2)
    (g : Raw m n hn ε) :
    oddEquiv m n hm hn ε (QuotientGroup.mk' (centralKernel m n hn ε) g) =
      CentralCyclicQuotient.centralMap m hm (a n) (a_half_sq n) (a_half_commute n) g.val := rfl

/-- The explicit raw representative underlying the computable inverse. -/
def oddRepresentative (m n : ℕ) [NeZero m] (hm : Odd m) (hn : Even n) (ε : ZMod 2)
    (x : Multiplicative (ZMod m) × QuaternionGroup n) : Raw m n hn ε :=
  (CyclicCharacterLink.oddEquiv m hm (alternativeCharacter n hn ε)
    ⟨a n, a_half_mem_center n⟩ (a_half_sq n) (alternativeCharacter_half n hn ε)).symm x

/-- Double the cyclic coordinate, then correct its character by the shared diagonal. -/
theorem oddRepresentative_val (m n : ℕ) [NeZero m] (hm : Odd m) (hn : Even n) (ε : ZMod 2)
    (x : Multiplicative (ZMod m) × QuaternionGroup n) :
    (oddRepresentative m n hm hn ε x).val =
      CentralCyclicQuotient.sectionMap m x *
        (Multiplicative.ofAdd (m : ZMod (2 * m)), a n) ^
          (alternativeCharacter n hn ε x.2).toAdd.val := rfl

/-- The inverse sends a product element to the quotient class of its explicit corrected section. -/
theorem oddEquiv_symm_apply (m n : ℕ) [NeZero m] (hm : Odd m) (hn : Even n) (ε : ZMod 2)
    (x : Multiplicative (ZMod m) × QuaternionGroup n) :
    (oddEquiv m n hm hn ε).symm x =
      QuotientGroup.mk' (centralKernel m n hn ε) (oddRepresentative m n hm hn ε x) := rfl

end QuaternionGroup.AlternativeLink
