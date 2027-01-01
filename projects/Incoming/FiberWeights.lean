/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted equivalence between Hermitian metrics and local squared norms.
-/
import CartierNormChange

/-! # The complex line metric and the weights on its trivializations

The local equations need only give the prescribed orders at the primes.
The norm at a point of the cover is computed in the same complex fiber
for every open containing the point.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory DifferentialGeometry.PDE.RicciFlow
namespace MMPCheck.Projective

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {κ V : Type*}

/-- Equality with the squared norm on every original patch. -/
def FrameSquares (v : X → ℤ) (r : V → (Sℂ ⟶ X)) (U : κ → X.Opens)
    (d : κ → X.functionField) (H : κ → (Sℂ ⟶ X) → ℝ)
    (h : ∀ q, CartierNorm v (r q)) : Prop :=
  ∀ j q, r q (IsLocalRing.closedPoint ℂ) ∈ U j → cartierNormValue (h q) (d j) = H j (r q)

variable [CompactSpace X]

/-- The fiber norms give both strict positivity and the transition law. -/
theorem weights_of_norms (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (v : X → ℤ) (r : V → (Sℂ ⟶ X)) (U : κ → X.Opens)
    (d : κ → X.functionField) (hd : ∀ j, d j ≠ 0)
    (ho : ∀ j, ∀ x ∈ U j, Order.coheight x = 1 → Scheme.ord (d j) x = v x)
    (H : κ → (Sℂ ⟶ X) → ℝ) (h : ∀ q, CartierNorm v (r q))
    (he : FrameSquares v r U d H h) :
    WeightTransitions r U d H ∧
    (∀ j q, r q (IsLocalRing.closedPoint ℂ) ∈ U j → 0 < H j (r q)) := by
  constructor
  · intro j k q x hj hk
    obtain ⟨a, ha, heq⟩ := principal_units hn U d hd v ho j k x hj hk
    refine ⟨a, ha, heq, ?_⟩
    rw [← he j q hj, ← he k q hk]
    exact cartier_norm_change hn v (r q) (d j) (d k) (h q)
      ⟨hd j, U j, hj, ho j⟩ ⟨hd k, U k, hk, ho k⟩ a heq
  intro j q hj
  rw [← he j q hj]
  exact cartier_norm_pos hn v (r q) (d j) ⟨hd j, U j, hj, ho j⟩ (h q)

/-- The usual overlap rule for positive weights is equivalent to the
existence of a unique family of squared norms on the actual fibers. -/
theorem weights_iff_norms (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (v : X → ℤ) (r : V → (Sℂ ⟶ X)) (U : κ → X.Opens) (d : κ → X.functionField)
    (cover : ∀ x : X, ∃ j, x ∈ U j) (hd : ∀ j, d j ≠ 0)
    (ho : ∀ j, ∀ x ∈ U j, Order.coheight x = 1 → Scheme.ord (d j) x = v x)
    (H : κ → (Sℂ ⟶ X) → ℝ) :
    (WeightTransitions r U d H ∧
      (∀ j q, r q (IsLocalRing.closedPoint ℂ) ∈ U j → 0 < H j (r q))) ↔
    ∃! h : ∀ q, CartierNorm v (r q), FrameSquares v r U d H h := by
  constructor
  · rintro ⟨ht, hp⟩
    let k := fun q => (cover (r q (IsLocalRing.closedPoint ℂ))).choose
    have hk (q) : r q (IsLocalRing.closedPoint ℂ) ∈ U (k q) := (cover _).choose_spec
    have hq (q) := cartier_norm_of_weight hn v (r q) (d (k q))
      ⟨hd _, U _, hk q, ho _⟩ (H (k q) (r q)) (hp _ q (hk q))
    let h := fun q => (hq q).exists.choose
    have hh (q) : cartierNormValue (h q) (d (k q)) = H (k q) (r q) :=
      (hq q).exists.choose_spec
    refine ⟨h, ?_, ?_⟩
    · intro j q hj
      obtain ⟨a, _, ha, he⟩ := ht (k q) j q (hk q) hj
      rw [he, ← hh q]
      exact cartier_norm_change hn v (r q) (d (k q)) (d j) (h q)
        ⟨hd _, U _, hk q, ho _⟩ ⟨hd j, U j, hj, ho j⟩ a ha
    intro h' he
    funext q
    exact (hq q).unique (he (k q) q (hk q)) (hh q)
  rintro ⟨h, he, _⟩
  exact weights_of_norms hn v r U d hd ho H h he

end MMPCheck.Projective
end
