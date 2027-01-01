/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameBianchiPointwise
import RicciFlow.Geometry.Hodge.FrameResidualPointwise

/-!
# The actual first-order source of the stationary coframe residual

Averaged Bianchi controls the derivative of the true torsion fluctuation. The
parallel projected correction and the retained finite Euler multiplier give
an explicit pointwise bound on dR and delta R + d s. No derivative of torsion,
separate delta R or d s bound, or regularity estimate is assumed.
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
/-- The actual coupled residual source is bounded by fluctuation and true correction L2 energy. -/
theorem sum_coframeResidual_source_pointwise_le
    (α : ι → smoothMeanZeroFrameForms g X hframe horth 1)
    (hα : ∀ a (β : smoothMeanZeroFrameForms g X hframe horth 1),
      l2Pairing g 2
        (frameMeanComplement g X hframe horth 2
          (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + (α a).val)))
        (frameMeanComplement g X hframe horth 2 (exteriorDerivative β.val)) +
      l2Pairing g 0
        (codifferential g (coefficientRepresenter g X 1 (fun _ => a) + (α a).val))
        (codifferential g β.val) = 0) (x : M) :
    let η := fun a => coefficientRepresenter g X 1 (fun _ => a) + (α a).val
    let R := fun a => frameMeanComplement g X hframe horth 2 (exteriorDerivative (η a))
    let s := fun a => codifferential g (η a)
    let B := fun a => frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a)
    let n := (Fintype.card ι : ℝ)
    let V := ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹
    (∑ a, ((normalizedMetric g 3).inner x (exteriorDerivative (R a) x)
        (exteriorDerivative (R a) x) + (normalizedMetric g 1).inner x
        ((codifferential g (R a) + exteriorDerivative (s a)) x)
        ((codifferential g (R a) + exteriorDerivative (s a)) x))) ≤
      (2592 * n ^ 6 + 9 * (3 * n ^ 4 + n ^ 6) * (1 + 2 * n ^ 2)) * t ^ 2 * V *
          frameTorsionFluctuationEnergy g X hframe horth +
        12 * n ^ 6 * t ^ 2 * ∑ a, (normalizedMetric g 2).inner x (B a x) (B a x) +
        1944 * n ^ 5 * (5 * n ^ 5 + n ^ 6) * t ^ 4 * V *
          ∑ a, l2Pairing g 1 (α a).val (α a).val := by
  intro η R s B n V
  let c := fun a => frameMeanProjection g X hframe horth 2
    (toFormL2 g 2 (exteriorDerivative (α a).val))
  let p := fun a => codifferential g (R a) + exteriorDerivative (s a)
  have hV : 0 ≤ V := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hd (a : ι) : (normalizedMetric g 3).inner x (exteriorDerivative (R a) x)
      (exteriorDerivative (R a) x) ≤
      2 * (normalizedMetric g 3).inner x
        (exteriorDerivative (B a) x) (exteriorDerivative (B a) x) +
      2 * (normalizedMetric g 3).inner x
        (exteriorDerivative (c a) x) (exteriorDerivative (c a) x) := by
    have he : exteriorDerivative (R a) x =
        exteriorDerivative (B a) x - exteriorDerivative (c a) x := by
      have hh := congrArg (fun z : DifferentialForm I M 3 => z x)
        (coframeResidual_exteriorDerivative g X hframe horth a (α a).val)
      change exteriorDerivative (R a) x =
        exteriorDerivative (B a) x + (-1 : ℝ) • exteriorDerivative (c a) x at hh
      exact hh.trans ((congrArg (fun z => exteriorDerivative (B a) x + z)
        (_root_.neg_one_smul ℝ (exteriorDerivative (c a) x))).trans
          (sub_eq_add_neg _ _).symm)
    rw [he]
    have h := normalizedMetric_sum_self_le g 3 x (fun j : Bool =>
      if j then exteriorDerivative (B a) x else -exteriorDerivative (c a) x)
    simpa only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, Fintype.card_bool,
      Nat.cast_ofNat, ← sub_eq_add_neg, _root_.map_neg, _root_.neg_apply, neg_neg, mul_add] using h
  have hds := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hd a)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hds
  have hB := sum_exteriorDerivative_torsionFluctuation_pointwise_le
    g X hframe horth D hD ht hT x
  change (∑ a, (normalizedMetric g 3).inner x (exteriorDerivative (B a) x)
    (exteriorDerivative (B a) x)) ≤ _ at hB
  have hc := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    exteriorDerivative_meanProjection_d_pointwise_le g X hframe horth D hD ht hT (α a).val x)
  change (∑ a, (normalizedMetric g 3).inner x (exteriorDerivative (c a) x)
      (exteriorDerivative (c a) x)) ≤ _ at hc
  simp only [← Finset.mul_sum] at hc
  have hp := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    projectedHodge_pointwise_le_torsion g X hframe horth D hD ht hT (η a) (hα a) x)
  change (∑ a, (normalizedMetric g 1).inner x (p a x) (p a x)) ≤ _ at hp
  simp only [← Finset.mul_sum] at hp
  have hres := sum_coframeResidual_energy_le g X hframe horth α hα
  change (∑ a, (l2Pairing g 2 (R a) (R a) + l2Pairing g 0 (s a) (s a))) ≤ _ at hres
  have hres' := mul_le_mul_of_nonneg_left hres
    (show 0 ≤ 9 * (3 * n ^ 4 + n ^ 6) * t ^ 2 * V by positivity)
  simp only [Finset.sum_add_distrib]
  change (∑ a, (normalizedMetric g 3).inner x (exteriorDerivative (R a) x)
      (exteriorDerivative (R a) x)) + (∑ a, (normalizedMetric g 1).inner x (p a x) (p a x)) ≤ _
  dsimp only [n, V] at hres' ⊢
  nlinarith only [hds, hB, hc, hp, hres']
end DifferentialGeometry.Geometry.Hodge.Frame
