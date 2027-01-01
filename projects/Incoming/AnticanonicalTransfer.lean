/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import PrimeTransport
import PrimeSections

/-! # Extension across the exceptional locus of the outgoing model

Transfer the order inequality using the actual two pullbacks to the
prime stalks, then use normality on each affine trivialization.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace MMPCheck.Projective

/-- For both a flip and the identity on the plus side, the section has
one rational coefficient on the target field. It extends on the full
inverse image of the original base open, even at non-closed points. -/
theorem anticanonical_transfer : AnticanonicalTransfer := by
  intro X Z Y _ _ _ _ _ _ _ p r e f he hf hp small hy hz n Q m U A B hA hB s hs
  have regular : ∀ z ∈ r ⁻¹ᵁ U, f s ∈ cartierStalk B z := by
    by_cases h : s = 0
    · intro z _
      rw [h, map_zero]
      exact Submodule.zero_mem _
    apply extend_section ((map_ne_zero_iff f f.injective).mpr h) hz
    intro z hu hc
    have h₀ := small z hc
    obtain ⟨x, hx⟩ := hp (r z)
    have h₁ : Order.coheight (p x) = 1 := hx.symm ▸ h₀
    have h₂ : p x ∈ U := hx.symm ▸ (show r z ∈ U from hu)
    obtain ⟨hX, hsur, hOrd⟩ := transport_at_prime p e he x h₁ (hy _ h₁)
    obtain ⟨_, hsur', hOrd'⟩ := transport_at_prime r f hf z h₀ (hy _ h₀)
    have hmin := section_prime_order ((map_ne_zero_iff e e.injective).mpr h)
      hX (hA x h₂) (hs x h₂)
    have hm := frame_order_transport p e he Q x hsur.surjective hOrd
    have hplus := frame_order_transport r f hf Q z hsur'.surjective hOrd'
    change 0 ≤ Scheme.ord (e s) x + -(m : ℤ) * frameOrder e Q x at hmin
    change 0 ≤ Scheme.ord (f s) z + -(m : ℤ) * frameOrder f Q z
    rw [hOrd s h, hm, hx] at hmin
    rwa [hOrd' s h, hplus]
  intro z hu
  obtain ⟨d, hd⟩ := hB z hu
  obtain ⟨a, ha⟩ := regular z hu d hd
  exact ⟨regular z hu, d, a, hd, ha⟩

end MMPCheck.Projective
end
