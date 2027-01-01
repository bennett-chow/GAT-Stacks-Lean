/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of canonical coefficients at exceptional primes.
-/
import FrameOrder
import ExceptionalNormal

/-! # Reading a canonical divisor at one prime

The chosen generator of the local lattice and the generator obtained
from the differential minors differ by a unit. Its order is zero. We
need integral closedness only at the prime under consideration.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace MMPCheck.Projective

variable {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {K : Type*} [Field K] [Algebra ℂ K] {n : ℕ}
    {s : M ⟶ Spec (CommRingCat.of ℂ)} [LocallyOfFiniteType s]
    {e : K ≃+* M.functionField}
    {he : ∀ z : ℂ, e (algebraMap ℂ K z) =
      M.presheaf.germ ⊤ (genericPoint M) (by simp) (baseSection s z)}
    {Q : Module.Basis (Fin n) K (KaehlerDifferential ℂ K)} {D : AlgebraicCycle M ℤ}

/-- The canonical divisor of the given rational form has the order of
that frame at any codimension-one point with integrally closed stalk. -/
theorem frame_at_prime (h : IsCanonicalDivisorOf s e he Q D)
    (x : M) (hx : Order.coheight x = 1) (hn : IsIntegrallyClosed (M.presheaf.stalk x)) :
    D x = frameOrder e Q x := by
  obtain ⟨r, hr, hrspan, hrval⟩ := h.2 x hx
  obtain ⟨g, _, hspan, hord⟩ := canonical_order_at_prime s e he Q x hx hn
  have hspan := (top_differential_image s e he Q x).trans hspan
  obtain ⟨u, hu⟩ := Submodule.span_singleton_eq_span_singleton.mp (hspan.symm.trans hrspan)
  have : Ring.KrullDimLE 1 (M.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  have hnz := (u.isUnit.map (algebraMap (M.presheaf.stalk x) M.functionField)).ne_zero
  have hz := (Scheme.ord_eq_iff (X := M) hx hnz (n := 0)).mpr
    (Ring.ordFrac_of_isUnit u.isUnit)
  change u.val • g = r at hu
  rw [Algebra.smul_def] at hu
  have hinv : g⁻¹ = algebraMap (M.presheaf.stalk x) M.functionField u.val * r⁻¹ := by
    rw [← hu, mul_inv, ← mul_assoc, mul_inv_cancel₀ hnz, one_mul]
  unfold frameOrder
  rw [hrval, ← hord, hinv, Scheme.ord_mul hnz (inv_ne_zero hr), hz, zero_add]

/-- For an exceptional component the crossing equations supply integral
closedness at its generic point. -/
theorem frame_at_exceptional (h : IsCanonicalDivisorOf s e he Q D)
    {δ : Type*} {z : δ → M} {m : ℕ} (hc : CrossingParameters z m) (i : δ)
    (hi : Order.coheight (z i) = 1) : D (z i) = frameOrder e Q (z i) := by
  have := LocallyOfFiniteType.jacobsonSpace s
  exact frame_at_prime h (z i) hi (exceptional_normal hc i)

end MMPCheck.Projective
end
