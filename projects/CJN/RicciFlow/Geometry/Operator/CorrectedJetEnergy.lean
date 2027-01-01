/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBound
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling

/-! The nonnegative quadratic jet energy behind sharp Poisson-to-splitting
estimates. The signed Ricci tensor is retained, with its explicit correction. -/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Curvature Tensor0SBundle Geometry.Riemannian.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Corrected Ricci quadratic form for a Ricci lower bound `-κ g`. -/
def correctedRicciQuadratic (g : SmoothRiemannianMetric I M) (κ : ℝ) (x : M)
    (v : TangentSpace I x) : ℝ :=
  ricciTensor g x v v + 2 * κ * g.inner x v v

/-- Squared Hessian (or Hessian defect) plus the actual corrected Ricci term. -/
def correctedJetEnergy (g : SmoothRiemannianMetric I M) (κ : ℝ) (x : M)
    (A : Tensor0SSpace 2 I x) (v : TangentSpace I x) : ℝ :=
  normSq0S g x 2 A + correctedRicciQuadratic g κ x v

/-- The extra Ricci correction makes the quadratic form nonnegative. -/
theorem correctedRicciQuadratic_nonneg (g : SmoothRiemannianMetric I M)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : RicciBoundedBelow g (-κ)) (x : M)
    (v : TangentSpace I x) : 0 ≤ correctedRicciQuadratic g κ x v := by
  have h := hRic x v
  have hkv := mul_nonneg hκ (metric_inner_self_nonneg g x v)
  unfold correctedRicciQuadratic
  nlinarith only [h, hkv]

/-- The corrected energy controls the full squared tensor norm. -/
theorem normSq_le_correctedJetEnergy (g : SmoothRiemannianMetric I M)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : RicciBoundedBelow g (-κ)) (x : M)
    (A : Tensor0SSpace 2 I x) (v : TangentSpace I x) :
    normSq0S g x 2 A ≤ correctedJetEnergy g κ x A v :=
  le_add_of_nonneg_right (correctedRicciQuadratic_nonneg g hκ hRic x v)

/-- The parallelogram identity bounds a difference in the corrected Ricci
quadratic form, using only its proved nonnegativity. -/
theorem correctedRicciQuadratic_sub_le (g : SmoothRiemannianMetric I M)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : RicciBoundedBelow g (-κ)) (x : M)
    (v w : TangentSpace I x) :
    correctedRicciQuadratic g κ x (v - w) ≤
      2 * (correctedRicciQuadratic g κ x v + correctedRicciQuadratic g κ x w) := by
  have hp := correctedRicciQuadratic_nonneg g hκ hRic x (v + w)
  unfold correctedRicciQuadratic at hp ⊢
  simp only [map_sub, sub_apply, map_add, add_apply] at hp ⊢
  linarith

/-- The full sharp energy of a difference is bounded by twice the two source
energies, including the Ricci terms. -/
theorem correctedJetEnergy_sub_le (g : SmoothRiemannianMetric I M)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : RicciBoundedBelow g (-κ)) (x : M)
    (A B : Tensor0SSpace 2 I x) (v w : TangentSpace I x) :
    correctedJetEnergy g κ x (A - B) (v - w) ≤
      2 * (correctedJetEnergy g κ x A v + correctedJetEnergy g κ x B w) := by
  have hA := normSq0S_sub_le g x 2 A B
  have hR := correctedRicciQuadratic_sub_le g hκ hRic x v w
  unfold correctedJetEnergy
  linarith

/-- Constant scaling preserves the exact quadratic energy. -/
theorem correctedJetEnergy_smul (g : SmoothRiemannianMetric I M) (κ a : ℝ) (x : M)
    (A : Tensor0SSpace 2 I x) (v : TangentSpace I x) :
    correctedJetEnergy g κ x (a • A) (a • v) = a ^ 2 * correctedJetEnergy g κ x A v := by
  unfold correctedJetEnergy correctedRicciQuadratic
  rw [normSq0S_smul]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

end RicciFlow.Geometry.Operator
