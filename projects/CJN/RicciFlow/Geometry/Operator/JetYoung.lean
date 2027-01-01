/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Operator.CorrectedJetEnergy

/-! Weighted Young inequalities for the full corrected Ricci–Hessian energy.
These retain a coefficient arbitrarily close to one on the principal term. -/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Curvature Tensor0SBundle Geometry.Riemannian.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The corrected energy is a nonnegative quadratic form on a Hessian-gradient pair. -/
theorem correctedJetEnergy_nonneg (g : SmoothRiemannianMetric I M)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : RicciBoundedBelow g (-κ)) (x : M)
    (A : Tensor0SSpace 2 I x) (v : TangentSpace I x) :
    0 ≤ correctedJetEnergy g κ x A v :=
  (normSq0S_nonneg g x 2 A).trans (normSq_le_correctedJetEnergy g hκ hRic x A v)

/-- Young's inequality for the actual corrected quadratic energy. -/
theorem correctedJetEnergy_add_le_young (g : SmoothRiemannianMetric I M)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : RicciBoundedBelow g (-κ)) {ε : ℝ} (hε : 0 < ε)
    (x : M) (A B : Tensor0SSpace 2 I x) (v w : TangentSpace I x) :
    correctedJetEnergy g κ x (A + B) (v + w) ≤
      (1 + ε) * correctedJetEnergy g κ x A v +
        (1 + ε⁻¹) * correctedJetEnergy g κ x B w := by
  have hp := correctedJetEnergy_nonneg g hκ hRic x (ε • A - B) (ε • v - w)
  have he : ε * ((1 + ε) * correctedJetEnergy g κ x A v +
      (1 + ε⁻¹) * correctedJetEnergy g κ x B w -
        correctedJetEnergy g κ x (A + B) (v + w)) =
      correctedJetEnergy g κ x (ε • A - B) (ε • v - w) := by
    unfold correctedJetEnergy correctedRicciQuadratic
    rw [normSq0S_add, normSq0S_sub, normSq0S_smul, inner0S_smul_left]
    simp only [map_add, add_apply, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
    field_simp [hε.ne']
    ring
  rw [← he] at hp
  nlinarith

/-- The same estimate for a difference, with the original remainder energy. -/
theorem correctedJetEnergy_sub_le_young (g : SmoothRiemannianMetric I M)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : RicciBoundedBelow g (-κ)) {ε : ℝ} (hε : 0 < ε)
    (x : M) (A B : Tensor0SSpace 2 I x) (v w : TangentSpace I x) :
    correctedJetEnergy g κ x (A - B) (v - w) ≤
      (1 + ε) * correctedJetEnergy g κ x A v +
        (1 + ε⁻¹) * correctedJetEnergy g κ x B w := by
  have he := correctedJetEnergy_smul g κ (-1) x B w
  simp only [neg_one_smul, neg_sq, one_pow, one_mul] at he
  simpa only [← sub_eq_add_neg, he] using
    correctedJetEnergy_add_le_young g hκ hRic hε x A (-B) v (-w)

end RicciFlow.Geometry.Operator
