import IndexTheory.Donaldson.CharacteristicCoset

/-! Conditional integral algebra for the calibrated-target alternative.
The integers below must be supplied by genuine analytic indices and their
numerical formulas. No index is defined by a characteristic-number expression,
no spin-c lift or line bundle is constructed, and no formula is proved here.
This downstream Donaldson module stays outside the common index aggregate. -/
namespace IndexTheory.Index.TwistIndexCharacteristic
open IndexTheory.Donaldson
variable {V : Type*} [AddCommGroup V] [Module ℤ V]

/-- Integral relative twist formulas force the actual determinant anchor to be
characteristic. No freeness, unimodularity, definiteness or rank assumption. -/
theorem isCharacteristic_of_relative_twist_indices
    (B : LinearMap.BilinForm ℤ V) (hS : B.IsSymm) (c₀ : V)
    (hrelative : ∀ a : V, ∃ d : ℤ,
      8*d = B (c₀ + (2 : ℤ) • a) (c₀ + (2 : ℤ) • a) - B c₀ c₀) :
    IsCharacteristic B c₀ := by
  intro a
  obtain ⟨d,hd⟩ := hrelative a
  rw [show (2 : ℤ) • a = a+a by simpa using two_zsmul a] at hd
  simp only [map_add,LinearMap.add_apply,hS.eq a c₀] at hd
  refine ⟨d - B a a, ?_⟩
  linarith

/-- Absolute index formulas with the same signature supply the relative input.
The integer for each twist is existential; no choice of a family is needed. -/
theorem isCharacteristic_of_twist_index_identities
    (B : LinearMap.BilinForm ℤ V) (hS : B.IsSymm) (c₀ : V) (sigma k₀ : ℤ)
    (h₀ : 8*k₀ = B c₀ c₀ - sigma)
    (hTwist : ∀ a : V, ∃ k : ℤ,
      8*k = B (c₀ + (2 : ℤ) • a) (c₀ + (2 : ℤ) • a) - sigma) :
    IsCharacteristic B c₀ := by
  apply isCharacteristic_of_relative_twist_indices B hS c₀
  intro a
  obtain ⟨k,hk⟩ := hTwist a
  exact ⟨k-k₀,by linarith⟩

/-- A common real curvature term cancels before it is identified with signature.
All twist indices are supplied integers, and the pairing is still integral. -/
theorem isCharacteristic_of_common_real_twist_term
    (B : LinearMap.BilinForm ℤ V) (hS : B.IsSymm) (c₀ : V) (k₀ : ℤ) (r : ℝ)
    (h₀ : (k₀ : ℝ) = (B c₀ c₀ : ℝ)/8 + r)
    (hTwist : ∀ a : V, ∃ k : ℤ,
      (k : ℝ) = (B (c₀ + (2 : ℤ) • a) (c₀ + (2 : ℤ) • a) : ℝ)/8 + r) :
    IsCharacteristic B c₀ := by
  apply isCharacteristic_of_relative_twist_indices B hS c₀
  intro a
  obtain ⟨k,hk⟩ := hTwist a
  refine ⟨k-k₀,?_⟩
  have heq : (8 : ℝ) * ((k : ℝ) - (k₀ : ℝ)) =
      (B (c₀ + (2 : ℤ) • a) (c₀ + (2 : ℤ) • a) : ℝ) - (B c₀ c₀ : ℝ) := by linarith
  exact_mod_cast heq

/-- The existing anchored coset theorem applies to THIS determinant anchor once
its characteristic property is obtained from the supplied integer formulas. -/
theorem characteristic_iff_twist_of_index_identities [Module.Free ℤ V]
    (B : LinearMap.BilinForm ℤ V) (hS : B.IsSymm) (hU : IsUnimodular B)
    (c₀ : V) (sigma k₀ : ℤ) (h₀ : 8*k₀ = B c₀ c₀ - sigma)
    (hTwist : ∀ a : V, ∃ k : ℤ,
      8*k = B (c₀ + (2 : ℤ) • a) (c₀ + (2 : ℤ) • a) - sigma) (c : V) :
    IsCharacteristic B c ↔ ∃ a : V, c = c₀ + (2 : ℤ) • a :=
  isCharacteristic_iff_add_two_smul B hU
    (isCharacteristic_of_twist_index_identities B hS c₀ sigma k₀ h₀ hTwist) c

end IndexTheory.Index.TwistIndexCharacteristic
