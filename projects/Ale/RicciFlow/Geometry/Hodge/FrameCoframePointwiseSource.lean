/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameTorsionFluctuation
import RicciFlow.Geometry.Hodge.FrameBilinearComparison
import RicciFlow.Geometry.Hodge.FrameOperatorNorm

/-! # Actual coframe correction sources and preprojection residual

For the actual residuals R = Q d(theta+alpha), s = delta(theta+alpha), and
c = Pi d alpha, the ordinary source of alpha is controlled by R, s, c and
torsion fluctuation. The crucial coframe codifferential estimate is the
fluctuation-only trace estimate, not a total-torsion estimate. The original
preprojection residual R+c is retained with its ordered-tensor factor two.
No stationary equation or solution bound is assumed in these identities.
-/
noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem metric_add_bound (g : SmoothRiemannianMetric I M) (k : ℕ) (x : M)
    (v w : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    (normalizedMetric g k).inner x (v + w) (v + w) ≤
      2 * (normalizedMetric g k).inner x v v + 2 * (normalizedMetric g k).inner x w w := by
  have h := normalizedMetric_inner_self_nonneg g k x (v - w)
  simp only [_root_.map_sub, _root_.sub_apply, (normalizedMetric g k).symm x w v] at h
  simp only [_root_.map_add, _root_.add_apply, (normalizedMetric g k).symm x w v]
  linarith

private theorem metric_sub_bound (g : SmoothRiemannianMetric I M) (k : ℕ) (x : M)
    (v w : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    (normalizedMetric g k).inner x (v - w) (v - w) ≤
      2 * (normalizedMetric g k).inner x v v + 2 * (normalizedMetric g k).inner x w w := by
  simpa only [sub_eq_add_neg, _root_.map_neg, _root_.neg_apply, neg_neg] using
    metric_add_bound g k x v (-w)

private theorem metric_add_sub_bound (g : SmoothRiemannianMetric I M) (k : ℕ) (x : M)
    (v w z : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    (normalizedMetric g k).inner x (v + w - z) (v + w - z) ≤
      3 * ((normalizedMetric g k).inner x v v + (normalizedMetric g k).inner x w w +
        (normalizedMetric g k).inner x z z) := by
  have h := normalizedMetric_sum_self_le g k x ![v, w, -z]
  norm_num only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, Fin.sum_univ_zero, add_zero, Fintype.card_fin, Nat.cast_ofNat,
    Nat.cast_succ, Nat.cast_zero, zero_add, _root_.map_neg, _root_.neg_apply, neg_neg] at h
  simpa only [sub_eq_add_neg, add_assoc] using h

variable [T2Space M] [CompactSpace M] [I.Boundaryless]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

/-- The actual ordinary corrector source is controlled by coupled residual, retained
projection and torsion fluctuation, without a derivative of torsion. -/
theorem coframeCorrection_ordinaryDensity_le (α : ι → DifferentialForm I M 1) (x : M) :
    let R := fun a => frameMeanComplement g X hframe horth 2
      (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + α a))
    let s := fun a => codifferential g (coefficientRepresenter g X 1 (fun _ => a) + α a)
    let c := fun a => frameMeanProjection g X hframe horth 2
      (toFormL2 g 2 (exteriorDerivative (α a)))
    let B := fun a => frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a)
    ∑ a, ordinaryFormPairingDensity g (α a) (α a) x ≤
      3 * ∑ a, ((normalizedMetric g 2).inner x (R a x) (R a x) +
        (normalizedMetric g 0).inner x (s a x) (s a x)) +
      3 * ∑ a, (normalizedMetric g 2).inner x (c a x) (c a x) +
      (3 + 4 * (Fintype.card ι : ℝ) ^ 2) *
        ∑ a, (normalizedMetric g 2).inner x (B a x) (B a x) := by
  intro R s c B
  let δ := fun a => codifferential g (coefficientRepresenter g X 1 (fun _ => a))
  have hd (a : ι) : exteriorDerivative (α a) = R a + c a - B a := by
    have he : R a = B a + exteriorDerivative (α a) - c a := by
      dsimp only [R]
      rw [exteriorDerivative_add, map_add]
      change B a + (exteriorDerivative (α a) - c a) = _
      abel
    rw [he]
    abel
  have hδ (a : ι) : codifferential g (α a) = s a - δ a := by
    have he : s a = δ a + codifferential g (α a) :=
      (codifferentialLinear g 0).map_add _ _
    rw [he]
    abel
  have hpoint (a : ι) : ordinaryFormPairingDensity g (α a) (α a) x ≤
      3 * ((normalizedMetric g 2).inner x (R a x) (R a x) +
        (normalizedMetric g 2).inner x (c a x) (c a x) +
        (normalizedMetric g 2).inner x (B a x) (B a x)) +
      2 * (normalizedMetric g 0).inner x (s a x) (s a x) +
      2 * (normalizedMetric g 0).inner x (δ a x) (δ a x) := by
    unfold ordinaryFormPairingDensity
    rw [hd, hδ]
    simp only [DifferentialForm.sub_apply, DifferentialForm.add_apply, neg_one_smul,
      ← sub_eq_add_neg]
    have h₁ := metric_add_sub_bound g 2 x (R a x) (c a x) (B a x)
    have h₂ := metric_sub_bound g 0 x (s a x) (δ a x)
    linarith only [h₁, h₂]
  have htrace : ∑ a, (normalizedMetric g 0).inner x (δ a x) (δ a x) ≤
      2 * (Fintype.card ι : ℝ) ^ 2 *
        ∑ a, (normalizedMetric g 2).inner x (B a x) (B a x) := by
    simp only [normalizedMetric_inner_zero]
    have h := sum_codifferential_coframe_sq_le_fluctuation g X hframe horth x
    convert h using 1
    apply Finset.sum_congr rfl
    intro a _
    change (δ a x) 0 * (δ a x) 0 = _
    rw [pow_two]
    rfl
  have hs : 0 ≤ ∑ a, (normalizedMetric g 0).inner x (s a x) (s a x) :=
    Finset.sum_nonneg fun a _ => normalizedMetric_inner_self_nonneg g 0 x _
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hpoint a)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hh ⊢
  nlinarith only [hh, htrace, hs]

/-- The genuine preprojection residual retains its tensor normalization and actual
parallel correction term. -/
theorem coframePreprojection_sq_le (α : ι → DifferentialForm I M 1) (x : M) :
    let R := fun a => frameMeanComplement g X hframe horth 2
      (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + α a))
    let s := fun a => codifferential g (coefficientRepresenter g X 1 (fun _ => a) + α a)
    let c := fun a => frameMeanProjection g X hframe horth 2
      (toFormL2 g 2 (exteriorDerivative (α a)))
    2 * ∑ a, (normalizedMetric g 2).inner x ((R a + c a) x) ((R a + c a) x) ≤
      4 * ∑ a, ((normalizedMetric g 2).inner x (R a x) (R a x) +
        (normalizedMetric g 0).inner x (s a x) (s a x)) +
      4 * ∑ a, (normalizedMetric g 2).inner x (c a x) (c a x) := by
  intro R s c
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun a _ => metric_add_bound g 2 x (R a x) (c a x))
  have hs : 0 ≤ ∑ a, (normalizedMetric g 0).inner x (s a x) (s a x) :=
    Finset.sum_nonneg fun a _ => normalizedMetric_inner_self_nonneg g 0 x _
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h ⊢
  change 2 * ∑ a, (normalizedMetric g 2).inner x (R a x + c a x) (R a x + c a x) ≤ _
  nlinarith only [h, hs]

end DifferentialGeometry.Geometry.Hodge.Frame
