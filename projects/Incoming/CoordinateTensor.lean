/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import TupleFactor

/-! # One actual vector for every differential product at the center -/

noncomputable section
open Set Filter Manifold ComplexManifold CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open MeasureTheory TensorProduct
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck.LocalFrame
open MMPCheck.Projective
attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ
variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

variable {r : V → (Sℂ ⟶ X)} {v : V} {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F}
    {ℓ : ℕ} {w : X → ℤ}

/-- Use the given unit and exhibit the element of the original fractional ideal
before specializing it. The norm identity is on the actual tensor product. -/
theorem frame_element [CompactSpace X]
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {y : Sℂ ⟶ X} (N : CartierNorm w y)
    (hℓ : 0 < ℓ) {d : X.functionField} (hd : LocalEquation w (y pt) d)
    (δ : X.functionField) (u : X.presheaf.stalk (y pt)) (hu : IsUnit u)
    (he : algebraMap _ X.functionField u = δ⁻¹ ^ ℓ / d) :
    letI : Algebra (X.presheaf.stalk (y pt)) ℂ := (nativeDiscPointEvaluation y).toAlgebra
    ∃ m : cartierStalk w (y pt), m.val = δ ^ ℓ ∧
      cartierNormValue N d = ‖nativeDiscPointEvaluation y u‖ ^ 2 *
        N.val ((1 : ℂ) ⊗ₜ[X.presheaf.stalk (y pt)] m) := by
  let x := y pt
  let : Algebra (X.presheaf.stalk x) ℂ := (nativeDiscPointEvaluation y).toAlgebra
  have hi := (hu.map (algebraMap (X.presheaf.stalk x) X.functionField)).ne_zero
  have hz : δ ≠ 0 := by
    intro h
    apply hi
    rw [he, h, inv_zero, zero_pow hℓ.ne', zero_div]
  have hprod : algebraMap (X.presheaf.stalk x) X.functionField u * δ ^ ℓ = d⁻¹ := by
    rw [he, div_mul_eq_mul_div, ← mul_pow, inv_mul_cancel₀ hz, one_pow, one_div]
  have hmem : d⁻¹ ∈ cartierStalk w x := by
    rw [cartier_stalk_eq hn w x d hd]
    exact Submodule.subset_span (Set.mem_singleton _)
  let e : cartierStalk w x := ⟨d⁻¹, hmem⟩
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  let m : cartierStalk w x := a • e
  have hem : u • m = e := by
    change u • (a • e) = e
    rw [smul_smul, ha, one_smul]
  have hval : (u • m).val = d⁻¹ :=
    congrArg (fun k : cartierStalk w x => k.val) hem
  change u • m.val = d⁻¹ at hval
  rw [Algebra.smul_def] at hval
  refine ⟨m, mul_left_cancel₀ hi (hval.trans hprod.symm), ?_⟩
  unfold cartierNormValue
  dsimp only
  rw [dite_eq_left hmem]
  change N.val ((1 : ℂ) ⊗ₜ[X.presheaf.stalk x] e) = _
  rw [← hem, fiber_smul]
  exact N.property.2 _ _

set_option maxHeartbeats 950000 in
-- Simultaneous scalar extension of the stalk and the analytic products uses two algebras.
/-- The coefficient-one tensor exists and is unique, also when the other
wedges are singular or the factors come from different open sets. -/
theorem coordinate_tensor [Algebra ℂ X.functionField]
    (Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField))
    (N : CartierNorm w (r v)) (c : KltChart (F := F) r E v)
    (hf : ∀ b : SectionTuple r F v, ∃ a : X.presheaf.stalk (r v pt),
      b.coeff Q = algebraMap _ X.functionField a * (fromChart c).coeff Q ∧
      b.jac E = nativeDiscPointEvaluation (r v) a * (fromChart c).jac E)
    (m : cartierStalk w (r v pt)) (hm : m.val = (fromChart c).coeff Q ^ ℓ) :
    let A := X.presheaf.stalk (r v pt)
    letI : Algebra A ℂ := (nativeDiscPointEvaluation (r v)).toAlgebra
    0 < N.val ((1 : ℂ) ⊗ₜ[A] m) →
    (∃! ξ, UnitCoordinate r Q E ℓ w v ξ) ∧
    ∀ ξ, UnitCoordinate r Q E ℓ w v ξ →
      (1 : ℂ) ⊗ₜ[A] m = (fromChart c).jac E ^ ℓ • ξ := by
  intro A
  let ε := nativeDiscPointEvaluation (r v)
  let : Algebra A ℂ := ε.toAlgebra
  intro hp
  let J := (fromChart c).jac E
  have hJ : J ^ ℓ ≠ 0 := pow_ne_zero _ c.nonsingular
  let b := (1 : ℂ) ⊗ₜ[A] m
  have anchor (ξ) (hξ : UnitCoordinate r Q E ℓ w v ξ) : b = J ^ ℓ • ξ := by
    obtain ⟨m', hm', hb⟩ := hξ.2 (fun _ => fromChart c)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hm' hb
    rwa [show m' = m from Subtype.ext (hm'.trans hm.symm)] at hb
  refine ⟨?_, anchor⟩
  let ξ := (J ^ ℓ)⁻¹ • b
  have hrec : J ^ ℓ • ξ = b := smul_inv_smul₀ hJ b
  have hx : ξ ≠ 0 := by
    intro h
    have hb : b = 0 := by rw [← hrec, h, smul_zero]
    have hz := N.property.2 (0 : ℂ) b
    change 0 < N.val b at hp
    rw [hb] at hp
    simp only [zero_smul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul] at hz
    exact hp.ne' hz
  refine ⟨ξ, ⟨hx, ?_⟩, fun η hη => ?_⟩
  · intro t
    choose a hc hj using fun i => hf (t i)
    refine ⟨(∏ i, a i) • m, ?_, ?_⟩
    · change (∏ i, a i) • m.val = _
      rw [Algebra.smul_def, map_prod, hm]
      simp only [hc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    · rw [fiber_smul, map_prod]
      simp only [hj, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_smul]
      change (∏ i, ε (a i)) • b = (∏ i, ε (a i)) • (J ^ ℓ • ξ)
      rw [hrec]
  · change η = (J ^ ℓ)⁻¹ • b
    rw [anchor η hη, inv_smul_smul₀ hJ]

end MMPCheck.LocalFrame
end
