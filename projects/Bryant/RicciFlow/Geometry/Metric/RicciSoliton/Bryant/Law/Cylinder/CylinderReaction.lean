/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CylinderCurvature
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.TensorBlocks

/-! # Curvature reaction of the Lichnerowicz heat equation on the shrinking cylinder

In a horizontal orthonormal frame the horizontal reaction is twice the horizontal
trace times the identity minus six times the tensor, divided by the horizontal
scale. The mixed reaction is minus twice the mixed component divided by scale and
the axial reaction vanishes. These are the zeroth-order terms in Brendle's cylinder
lemma and in Law's Proposition 3.4.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
namespace BryantLaw
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp [LinkAmbient]⟩
local notation "I₃" => 𝓡 3
local notation "CP" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "g₃" => roundLinkMetric

/-- Frame expression for the curvature part of the (covariant) Lichnerowicz
Laplacian, in an orthonormal basis, with the positive sphere convention. -/
def lichnerowiczReaction {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M] [Fintype ι]
    (g : SmoothRiemannianMetric I M) {x : M} (b : Module.Basis ι ℝ (TangentSpace I x))
    (T : Tensor0SSpace 2 I x) (i j : ι) : ℝ :=
  2 * (∑ k, ∑ l, metricRm04StandardAt g x (b i) (b k) (b l) (b j) *
    T (vec2 (I := I) (b k) (b l))) -
    (∑ k, ricciTensor g x (b i) (b k) * T (vec2 (I := I) (b k) (b j))) -
    (∑ k, ricciTensor g x (b j) (b k) * T (vec2 (I := I) (b i) (b k)))

private def hdelta {ι : Type*} [DecidableEq ι] : ι ⊕ Unit → ι ⊕ Unit → ℝ
  | .inl i, .inl j => if i = j then 1 else 0
  | _, _ => 0

/-- Actual reaction in all three types of slots of the product frame. -/
theorem shrinking_cylinder_reaction {a : ℝ} (ha : 0 < a) (x : RoundLink) (z : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I₃ x))
    (hb : ∀ i j, (scaleMetric a ha g₃).inner x (b i) (b j) = if i = j then 1 else 0)
    (T : Tensor0SSpace 2 CP (x, z))
    (hs : ∀ v w, T (vec2 (I := CP) v w) = T (vec2 (I := CP) w v)) :
    let B := cylinderFrame b z
    let t i j := T (vec2 (I := CP) (B i) (B j))
    let R := lichnerowiczReaction (cylinderMetric (scaleMetric a ha g₃)) B T
    (∀ i j : ι, R (.inl i) (.inl j) =
      a⁻¹ * (2 * (if i = j then ∑ k : ι, t (.inl k) (.inl k) else 0) - 6 * t (.inl i) (.inl j))) ∧
    (∀ i : ι, R (.inl i) (.inr ()) = -(2 * a⁻¹) * t (.inl i) (.inr ())) ∧
    R (.inr ()) (.inr ()) = 0 := by
  let B := cylinderFrame b z
  let G := (scaleMetric a ha g₃).inner x
  let t (i j : ι ⊕ Unit) := T (vec2 (I := CP) (B i) (B j))
  have hgin (i j : ι ⊕ Unit) : G (B i).1 (B j).1 = hdelta i j := by
    cases i <;> cases j <;> simp only [B, hdelta, cylinderFrame_inl, cylinderFrame_inr]
    · exact hb _ _
    · exact (G _).map_zero
    · exact congrArg (fun F : TangentSpace I₃ x →L[ℝ] ℝ => F _) G.map_zero
    · exact (G _).map_zero
  have hric (i j : ι ⊕ Unit) :
      ricciTensor (cylinderMetric (scaleMetric a ha g₃)) (x, z) (B i) (B j) =
        (2 * a⁻¹) * hdelta i j := by
    rw [ricci_shrinking_cylinder, ← hgin]
    change 2 * _ = (2 * a⁻¹) * (a * _)
    field_simp [ha.ne']
    rfl
  have hRm (i k l j : ι ⊕ Unit) :
      metricRm04StandardAt (cylinderMetric (scaleMetric a ha g₃)) (x, z) (B i) (B k) (B l) (B j) =
        a⁻¹ * (hdelta k l * hdelta i j - hdelta i l * hdelta k j) := by
    exact (rm04_shrinking_cylinder ha (x, z) (B i) (B k) (B l) (B j)).trans
      (by change a⁻¹ * (G _ _ * G _ _ - G _ _ * G _ _) = _; simp only [hgin])
  let R := lichnerowiczReaction (cylinderMetric (scaleMetric a ha g₃)) B T
  have he (i j : ι ⊕ Unit) : R i j = 2 * (∑ k, ∑ l,
      (a⁻¹ * (hdelta k l * hdelta i j - hdelta i l * hdelta k j)) * t k l) -
      (∑ k, (2 * a⁻¹ * hdelta i k) * t k j) -
      (∑ k, (2 * a⁻¹ * hdelta j k) * t i k) := by
    dsimp only [R, lichnerowiczReaction]
    simp only [hRm, hric, t]
  change (∀ i j, R (.inl i) (.inl j) = _) ∧ (∀ i, R (.inl i) (.inr ()) = _) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [he]
    by_cases hij : i = j
    · subst j
      simp [Fintype.sum_sum_type, hdelta, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite,
        ite_mul, ← Finset.mul_sum, t]
      ring
    · have hsym : t (.inl j) (.inl i) = t (.inl i) (.inl j) := hs _ _
      simp [Fintype.sum_sum_type, hdelta, hij, mul_ite, ite_mul, hsym, t, B]
      ring
  · intro i
    rw [he]
    simp [Fintype.sum_sum_type, hdelta, mul_ite, ite_mul, t, B]
  · change R (.inr ()) (.inr ()) = 0
    rw [he]
    simp [hdelta]

end BryantLaw
