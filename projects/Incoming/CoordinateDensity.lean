/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import CoordinateTensor

/-! # The frame coefficient in the original Haar normalization -/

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

private theorem cancel_norm {H Z : ℝ} {a b σ : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hσ : σ ≠ 0)
    (he : H = ‖a‖ ^ 2 * (‖b‖ ^ 2 * Z)) :
    ‖a * b‖ ^ 2 / H = ‖σ‖ ^ 2 / (‖σ‖ ^ 2 * Z) := by
  have h : ‖a‖ ^ 2 * ‖b‖ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr ha)) (pow_ne_zero _ (norm_ne_zero_iff.mpr hb))
  rw [he, norm_mul, mul_pow, ← mul_assoc, div_mul_eq_div_div, div_self h,
    div_mul_eq_div_div, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hσ))]

set_option maxHeartbeats 1400000 in
-- The local coefficient and both tensor specializations must use the same closed point.
/-- Identify the analytic coordinate tensor independently of the supplied
measure. The normalization formula holds for every nonzero frame coefficient. -/
theorem coordinate_density [CompactSpace X] (s : X ⟶ Sℂ) [IsProper s]
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hr : ∀ v, r v ≫ s = 𝟙 _) (hreg : ∀ v, IsRegularLocalRing (X.presheaf.stalk (r v pt)))
    (hdim : nativeDiscPointHeight s (Module.finrank ℂ F))
    (hj : nativeDiscPointStalkJets s F r)
    (N : ∀ v, CartierNorm w (r v)) (hℓ : 0 < ℓ)
    {κ : Type*} {U : κ → X.Opens} {d : κ → X.functionField} {H : κ → (Sℂ ⟶ X) → ℝ}
    (hd : ∀ j, d j ≠ 0)
    (ho : ∀ j, ∀ x ∈ U j, Order.coheight x = 1 → Scheme.ord (d j) x = w x)
    (hw : FrameSquares w r U d H N)
    (hp : ∀ j v, r v pt ∈ U j → 0 < H j (r v)) :
    letI : Algebra ℂ X.functionField := modelScalars s
    ∀ {Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField)}
      {C : ℝ} {D : V → ℝ}, HasCoverCoefficient r Q E ℓ U d H C D →
    ∀ v, (∃! ξ, UnitCoordinate r Q E ℓ w v ξ) ∧
    ∀ ξ, UnitCoordinate r Q E ℓ w v ξ →
      letI : Algebra (X.presheaf.stalk (r v pt)) ℂ := (nativeDiscPointEvaluation (r v)).toAlgebra
      ∀ σ : ℂ, σ ≠ 0 → D v = C * (‖σ‖ ^ 2 / (N v).val (σ • ξ)) ^ (1 / (ℓ : ℝ)) := by
  let : Algebra ℂ X.functionField := modelScalars s
  intro Q C D hD v
  let : Algebra (X.presheaf.stalk (r v pt)) ℂ := (nativeDiscPointEvaluation (r v)).toAlgebra
  obtain ⟨c, j, hj', u, hu, hunit, hval⟩ := hD v
  let a := nativeDiscPointEvaluation (r v) u
  let b := (fromChart c).jac E ^ ℓ
  have hloc : LocalEquation w (r v pt) (d j) := ⟨hd j, U j, hj', ho j⟩
  obtain ⟨m, hm, he⟩ := frame_element hn (N v) hℓ hloc ((fromChart c).coeff Q) u hu hunit
  have hH := (hw j v hj').symm.trans he
  have ha : a ≠ 0 := (hu.map (nativeDiscPointEvaluation (r v))).ne_zero
  have hb : b ≠ 0 := pow_ne_zero _ c.nonsingular
  have hpos := hp j v hj'
  rw [hH] at hpos
  obtain ⟨hex, eq⟩ := coordinate_tensor Q (N v) c
    (tuple_factor s (hr v) (hreg v) hdim hj c Q) m hm
    (pos_of_mul_pos_right hpos (sq_nonneg _))
  refine ⟨hex, ?_⟩
  intro ξ hξ σ hσ
  rw [eq ξ hξ, (N v).property.2] at hH
  change D v = C * (‖a * b‖ ^ 2 / H j (r v)) ^ (1 / (ℓ : ℝ)) at hval
  rw [hval, (N v).property.2 σ, cancel_norm ha hb hσ hH]

end MMPCheck.LocalFrame
end
