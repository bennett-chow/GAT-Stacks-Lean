/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameOneFormSupremum
import RicciFlow.Geometry.Hodge.FrameFamilyMoment

/-! # Actual one-form pointwise estimate with no positive regularization

A genuine source bound F ≤ a + B|α|² yields a uniform estimate in terms of a
and the actual L2 norm. The proof takes the regularization down to a, so a=0
is included without division or a missing positivity assumption.
-/
noncomputable section
open Bundle MeasureTheory Filter Set
open scoped Manifold ContDiff BigOperators Topology
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless] {ι σ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype σ]

/-- Actual finite-family one-form pointwise estimate from ordinary first-order source
control and the metric Sobolev inequality, including vanishing source. -/
theorem oneForm_norm_le_of_source_bound
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0)
    (α : σ → DifferentialForm I M 1)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ 1) {a B : ℝ} (ha : 0 ≤ a)
    (hsource : ∀ x, (∑ j, ordinaryFormPairingDensity g (α j) (α j) x) ≤
      a + B * ∑ j, (normalizedMetric g 1).inner x (α j x) (α j x))
    (b : ℝ) (hb : 0 < b) {S κ : ℝ} (hS : 0 ≤ S) (hκ : 1 < κ)
    (hsob : ∀ f : C^∞⟮I, M; ℝ⟯,
      (∫ x, ‖f x‖ ^ (2 * κ) ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g) ^ κ⁻¹ ≤
        S * ((∫ x, ‖f x‖ ^ 2 ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g) +
          ∫ x, normGradSqFun g f x ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g)) :
    let n := (Fintype.card ι : ℝ)
    let A := (8 / 3 : ℝ) * ((40 * n + 1) * max 1 B +
      (27 / 4) * n ^ 4 * (42 * n + 5) + 9 * n ^ 6)
    let C := max 1 (S * (1 + A))
    ∀ x, Real.sqrt (∑ j, (normalizedMetric g 1).inner x (α j x) (α j x)) ≤
      Real.exp (Real.log C / (2 * (1 - κ⁻¹)) +
        2 * Real.log κ * (κ⁻¹ / (1 - κ⁻¹) ^ 2)) *
      Real.sqrt (b * (a * (riemannianVolumeMeasure I M g Set.univ).toReal +
        ∑ j, l2Pairing g 1 (α j) (α j))) := by
  intro n A C x
  let K := Real.exp (Real.log C / (2 * (1 - κ⁻¹)) +
    2 * Real.log κ * (κ⁻¹ / (1 - κ⁻¹) ^ 2))
  let V := (riemannianVolumeMeasure I M g Set.univ).toReal
  let L := ∑ j, l2Pairing g 1 (α j) (α j)
  let N := fun y => ∑ j, (normalizedMetric g 1).inner y (α j y) (α j y)
  have hN (y : M) : 0 ≤ N y := Finset.sum_nonneg fun j _ =>
    normalizedMetric_inner_self_nonneg g _ _ _
  have hB : 0 ≤ max 1 B := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have he (δ : ℝ) (hδ : 0 < δ) :
      Real.sqrt (N x) ≤ K * Real.sqrt (b * ((a + δ) * V + L)) := by
    have hε : 0 < a + δ := add_pos_of_nonneg_of_pos ha hδ
    have hsrc (y : M) : (∑ j, ordinaryFormPairingDensity g (α j) (α j) y) ≤
        max 1 B * regularizedFormFamilyPower X α (a + δ) hε 1 y := by
      rw [regularizedFormFamilyPower_apply g X hframe horth, Real.rpow_one]
      have h₁ := mul_le_mul_of_nonneg_right (le_max_right 1 B) (hN y)
      have h₂ := mul_le_mul_of_nonneg_right (le_max_left 1 B) hε.le
      have hs := hsource y
      change _ ≤ a + B * N y at hs
      change _ ≤ max 1 B * (a + δ + N y)
      nlinarith only [hs, h₁, h₂, hδ]
    have hs := sqrt_regularized_oneForm_le g D X hframe horth hD α
      (a + δ) hε hT hB hsrc b hb hS hκ hsob x
    rw [regularizedFormFamilyPower_apply g X hframe horth, Real.rpow_one,
      integral_regularizedFormFamilyPower_one_smul g X hframe horth α (a + δ) hε b hb.le] at hs
    exact (Real.sqrt_le_sqrt (show N x ≤ a + δ + N x from
      le_add_of_nonneg_left hε.le)).trans hs
  have hc : Continuous (fun δ : ℝ => K * Real.sqrt (b * ((a + δ) * V + L))) := by fun_prop
  have ht : Tendsto (fun δ : ℝ => K * Real.sqrt (b * ((a + δ) * V + L)))
      (𝓝[>] (0 : ℝ)) (𝓝 (K * Real.sqrt (b * (a * V + L)))) := by
    simpa only [add_zero] using (hc.continuousAt (x := 0)).tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  exact ge_of_tendsto ht (by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact he δ hδ)

end DifferentialGeometry.Geometry.Hodge.Frame
