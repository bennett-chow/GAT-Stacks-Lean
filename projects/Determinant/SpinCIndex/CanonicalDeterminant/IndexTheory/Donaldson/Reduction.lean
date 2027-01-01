import IndexTheory.Donaldson.IntegralForm

/-!
# The SW-to-lattice reduction

`ElkiesStatement` and `SWIndexBound` below are unproved specifications. Every
proved reduction takes its mathematical input explicitly; no axiom or opaque
moduli-space record is introduced.
-/
namespace IndexTheory.Donaldson
universe u
variable {V : Type u} [AddCommGroup V] [Module ℤ V]

/-- The precise bound needed on a positive lattice. -/
def CharacteristicBound (B : LinearMap.BilinForm ℤ V) : Prop :=
  ∀ c : V, IsCharacteristic B c → (Module.finrank ℤ V : ℤ) ≤ B c c

/-- Target arithmetic theorem. This is a proposition, not a proved theorem.
Rank zero is allowed. Symmetry and integral perfectness are explicit. -/
def ElkiesStatement : Prop :=
  ∀ (L : Type) [AddCommGroup L] [Module ℤ L]
    [Module.Free ℤ L] [Module.Finite ℤ L],
    ∀ B : LinearMap.BilinForm ℤ L,
      B.IsSymm → IsUnimodular B → PositiveDefinite B →
        CharacteristicBound B → IsStandard B

/-- Interface to be proved by geometry for a negative definite intersection
form. `k` is the complex Dirac index. Its integrality and index identity must
be proved; integer division is deliberately absent. -/
def SWIndexBound (B : LinearMap.BilinForm ℤ V) : Prop :=
  ∀ c : V, IsCharacteristic B c → ∃ k : ℤ,
    8 * k = B c c + (Module.finrank ℤ V : ℤ) ∧ k ≤ 0

/-- Exact integer arithmetic at the gauge-theory/lattice boundary. -/
theorem index_bound_implies_norm_bound (q n k : ℤ)
    (hindex : 8 * k = q + n) (hk : k ≤ 0) : n ≤ -q := by
  omega

/-- A short characteristic vector would force a positive complex index. -/
theorem short_vector_implies_positive_index (q n k : ℤ)
    (hindex : 8 * k = q + n) (hshort : -q < n) : 0 < k := by
  omega

/-- Expected real dimension after the residual circle quotient. -/
theorem positive_index_dimension (k : ℤ) (hk : 0 < k) :
    1 ≤ 2 * k - 1 ∧ (2 * k - 1) % 2 = 1 := by
  omega

/-- Corrected FS bubbling arithmetic, independent of the selected SW route. -/
theorem fs_bubbled_expected_dimension (k r bubbles : ℤ) (hb : 1 ≤ bubbles) :
    8 * (k - bubbles) + 2 * r - 3 - 2 * ((4 * k + r - 2) - 2 * bubbles) < 0 := by
  omega

/-- The analytic index bound gives precisely the hypothesis of Elkies for -B. -/
theorem characteristicBound_neg_of_SWIndexBound (B : LinearMap.BilinForm ℤ V)
    (h : SWIndexBound B) : CharacteristicBound (-B) := by
  intro c hc
  obtain ⟨k, hi, hk⟩ := h c ((isCharacteristic_neg_iff B c).mp hc)
  exact index_bound_implies_norm_bound (B c c) (Module.finrank ℤ V) k hi hk

/-- Negation preserves integral perfectness. -/
theorem isUnimodular_neg (B : LinearMap.BilinForm ℤ V)
    (h : IsUnimodular B) : IsUnimodular (-B) :=
  (Equiv.neg (V →ₗ[ℤ] ℤ)).bijective.comp h

/-- Conditional arithmetic assembly. This is not Donaldson's geometric theorem. -/
theorem negative_standard_of_elkies_and_SWIndexBound (hElkies : ElkiesStatement)
    {L : Type} [AddCommGroup L] [Module ℤ L]
    [Module.Free ℤ L] [Module.Finite ℤ L]
    (B : LinearMap.BilinForm ℤ L) (hB : B.IsSymm)
    (hU : IsUnimodular B) (hN : PositiveDefinite (-B)) (hSW : SWIndexBound B) :
    IsStandard (-B) := by
  exact hElkies L (-B) hB.neg (isUnimodular_neg B hU) hN
    (characteristicBound_neg_of_SWIndexBound B hSW)

end IndexTheory.Donaldson
