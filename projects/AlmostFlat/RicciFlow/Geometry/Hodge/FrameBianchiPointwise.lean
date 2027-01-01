/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameBianchi
import RicciFlow.Geometry.Hodge.FrameProjectionPointwise
import RicciFlow.Geometry.Hodge.FrameOperatorNorm

/-!
# Pointwise derivative of actual torsion fluctuations

The ordinary derivative splits into its true finite-mode projection and complement.
The complement is controlled by the averaged Bianchi cancellation; the projection is
controlled by the already proved L2 projection estimate. No derivative of torsion is used.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
  (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
include D hD ht hT in
/-- Actual Bianchi and finite-mode projection give a pointwise fluctuation derivative bound. -/
theorem sum_exteriorDerivative_torsionFluctuation_pointwise_le (x : M) :
    let B := fun a => frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a)
    let n := (Fintype.card ι : ℝ)
    (∑ a, (normalizedMetric g 3).inner x (exteriorDerivative (B a) x)
      (exteriorDerivative (B a) x)) ≤
    1296 * n ^ 6 * t ^ 2 * ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ *
        frameTorsionFluctuationEnergy g X hframe horth +
      6 * n ^ 6 * t ^ 2 * ∑ a, (normalizedMetric g 2).inner x (B a x) (B a x) := by
  intro B n
  let p := fun a => frameMeanProjection g X hframe horth 3
    (toFormL2 g 3 (exteriorDerivative (B a)))
  let z := fun a => frameMeanComplement g X hframe horth 3 (exteriorDerivative
    (frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (frameTorsionForm g X a))))
  let V := ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹
  let e := ∑ a, (normalizedMetric g 2).inner x (B a x) (B a x)
  have hV : 0 ≤ V := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hd (a : ι) : exteriorDerivative (B a) =
      -exteriorDerivative (frameMeanProjection g X hframe horth 2
        (toFormL2 g 2 (frameTorsionForm g X a))) := by
    change (exteriorDerivativeLinearMap (IM := I) 2)
      (frameTorsionForm g X a - frameMeanProjection g X hframe horth 2
        (toFormL2 g 2 (frameTorsionForm g X a))) = _
    rw [map_sub]
    have hz := exteriorDerivative_sq (coefficientRepresenter g X 1 (fun _ => a))
    change exteriorDerivative (frameTorsionForm g X a) = 0 at hz
    change exteriorDerivative (frameTorsionForm g X a) - _ = _
    rw [hz, zero_sub]
    rfl
  have hq (a : ι) : frameMeanComplement g X hframe horth 3 (exteriorDerivative (B a)) =
      -z a := by rw [hd, map_neg]
  have hs (a : ι) : (normalizedMetric g 3).inner x (exteriorDerivative (B a) x)
      (exteriorDerivative (B a) x) ≤ 2 * (normalizedMetric g 3).inner x (p a x) (p a x) +
        2 * (normalizedMetric g 3).inner x (z a x) (z a x) := by
    let q := frameMeanComplement g X hframe horth 3 (exteriorDerivative (B a))
    have he : p a x + q x = exteriorDerivative (B a) x := by
      have hh : p a + q = exteriorDerivative (B a) := by
        change p a + (exteriorDerivative (B a) - p a) = _
        abel
      exact congrArg (fun z : DifferentialForm I M 3 => z x) hh
    have h := normalizedMetric_sum_self_le g 3 x (fun j : Bool => if j then p a x else q x)
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, Fintype.card_bool,
      Nat.cast_ofNat] at h
    rw [he] at h
    have hqx : q x = -z a x := by
      have hh := congrArg (fun α : DifferentialForm I M 3 => α x) (hq a)
      change q x = (-1 : ℝ) • z a x at hh
      exact hh.trans (_root_.neg_one_smul ℝ (z a x))
    rw [hqx] at h
    simpa only [_root_.map_neg, _root_.neg_apply, neg_neg, mul_add] using h
  have hp (a : ι) : (normalizedMetric g 3).inner x (p a x) (p a x) ≤
      648 * n ^ 6 * t ^ 2 * V * l2Pairing g 2 (B a) (B a) := by
    rw [normalizedMetric_frameMeanProjection_self_eq g X hframe horth]
    have h := frameMeanProjectionL2_exteriorDerivative_norm_sq_le
      g X hframe horth D hD ht hT (B a)
    rw [toFormL2_norm_sq] at h
    have h' := mul_le_mul_of_nonneg_left h hV
    convert h' using 1
    dsimp only [n, V]
    ring
  have hz (a : ι) : (normalizedMetric g 3).inner x (z a x) (z a x) ≤
      3 * n ^ 5 * t ^ 2 * e :=
    normalizedMetric_complement_d_torsionMean_le g X hframe horth D hD ht hT a x
  have h (a : ι) : (normalizedMetric g 3).inner x (exteriorDerivative (B a) x)
      (exteriorDerivative (B a) x) ≤
      1296 * n ^ 6 * t ^ 2 * V * l2Pairing g 2 (B a) (B a) + 6 * n ^ 5 * t ^ 2 * e := by
    linarith [hs a, hp a, hz a]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => h a)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  refine hsum.trans_eq ?_
  change _ = 1296 * n ^ 6 * t ^ 2 * V * (∑ a, l2Pairing g 2 (B a) (B a)) +
    6 * n ^ 6 * t ^ 2 * e
  dsimp only [n]
  ring
end DifferentialGeometry.Geometry.Hodge.Frame
