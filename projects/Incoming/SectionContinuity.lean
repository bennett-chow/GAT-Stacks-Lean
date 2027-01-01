/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import SectionReading
import CompactLinesConsumer
import PullbackIndex

/-! # The squared norm of a regular section near an arbitrary complex point

The point may be singular. Ordinary continuity of the germ follows from
the previously verified projective linear tests, without differentiating
anything on the singular set.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Topology
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry.PDE.RicciFlow
namespace MMPCheck.Projective
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X]

/-- The ordinary topology from the projective point construction supplies
continuous evaluations on every affine chart. -/
theorem ordinary_section_values (s : X ⟶ Sℂ) {n : ℕ}
    (i : X ⟶ Proj (grading n)) [IsClosedImmersion i] (hi : i ≫ projectiveBase n = s) :
    letI := ordinaryTopology s
    nativeDiscLocalValues (fun x : OverPoint s => x.val (IsLocalRing.closedPoint ℂ))
      (fun x => nativeDiscPointEvaluation x.val) := by
  let := ordinaryTopology s
  have hx (x : OverPoint s) : x.val ≫ i ≫ projectiveBase n = 𝟙 _ := by rw [hi]; exact x.property
  exact native_disc_marking_pointreduction.{0}.1 n i _ hx
    (native_disc_marking_pointlines n i _ hx (ordinary_compact_lines s n i hi).2)

variable [IsLocallyNoetherian X]

/-- The local equation for the inverse power has the negative sign. -/
theorem inverse_equation {v : X → ℤ} {x : X} {d : X.functionField} {ℓ m : ℕ}
    (h : LocalEquation (fun y => (ℓ : ℤ) * v y) x d) (k : ℕ) (hk : ℓ * k = m) :
    LocalEquation (fun y => -(m : ℤ) * v y) x (d ^ k)⁻¹ := by
  obtain ⟨hd, U, hu, he⟩ := local_equation_power h k
  refine ⟨inv_ne_zero hd, U, hu, ?_⟩
  intro y hy hc
  have hz := order_power y hd 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at hz
  have hm := Scheme.ord_mul (x := y) (inv_ne_zero hd) hd
  rw [inv_mul_cancel₀ hd, hz, he y hy hc] at hm
  rw [← hk, Nat.cast_mul]
  linarith

omit [IsLocallyNoetherian X] in
/-- A section represented at the center yields a single continuous-at-center
norm function with that same rational coefficient at every nearby point. -/
theorem continuous_section_norm {V : Type*} [TopologicalSpace V]
    (r : V → (Sℂ ⟶ X))
    (hv : nativeDiscLocalValues (fun y => r y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (r y)))
    (x : V) (s d : X.functionField) (m k : ℕ) (C : ℝ) (hC : 0 < C)
    (H : V → ℝ) (hc : ContinuousAt H x) (hp : 0 < H x)
    (a : X.presheaf.stalk (r x (IsLocalRing.closedPoint ℂ)))
    (ha : algebraMap _ X.functionField a = s / d ^ k) :
    ∃ u : V → ℝ, ContinuousAt u x ∧ (IsUnit a → 0 < u x) ∧
      ∀ᶠ y in 𝓝 x, ∃ b : X.presheaf.stalk (r y (IsLocalRing.closedPoint ℂ)),
        algebraMap _ X.functionField b = s / d ^ k ∧
        u y = C ^ m * ‖nativeDiscPointEvaluation (r y) b‖ ^ 2 / H y ^ k := by
  let z := fun y => r y (IsLocalRing.closedPoint ℂ)
  obtain ⟨U, hx, g, hg⟩ := X.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨z x, hx⟩⟩
  obtain ⟨E, ce, he⟩ := hv.2 U x hx
  refine ⟨fun y => C ^ m * ‖E y g‖ ^ 2 / H y ^ k,
    (continuousAt_const.mul ((ce g).norm.pow 2)).div (hc.pow k) (pow_ne_zero _ hp.ne'), ?_, ?_⟩
  · intro hu
    change 0 < C ^ m * ‖E x g‖ ^ 2 / H x ^ k
    rw [he x hx, hg]
    exact div_pos (mul_pos (pow_pos hC _) (pow_pos
      (norm_pos_iff.mpr (hu.map (nativeDiscPointEvaluation (r x))).ne_zero) _)) (pow_pos hp _)
  have eq : X.germToFunctionField U g = s / d ^ k := by
    rw [← X.algebraMap_germ_eq_germToFunctionField hx, hg, ha]
  filter_upwards [hv.1.continuousAt.eventually (U.isOpen.eventually_mem hx)] with y hy
  refine ⟨X.presheaf.germ U (z y) hy g, ?_, ?_⟩
  · exact (X.algebraMap_germ_eq_germToFunctionField hy g).trans eq
  · rw [he y hy]

end MMPCheck.Projective
end
