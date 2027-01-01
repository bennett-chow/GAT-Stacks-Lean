/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameTorsionForms
import Mathlib.Algebra.Order.Chebyshev
/-!
# Coframe codifferential controlled by actual torsion fluctuation

The proved zero mean trace yields an actual pointwise estimate for the
finite-output coframe codifferential. It depends on the complementary torsion
forms alone, with the explicit (nonsharp) dimensional squared constant `2*n^2`.
Integration gives the genuine normalized form L2 pairing estimate. The estimate
has no total-torsion, curvature, or derivative-of-torsion term and no assumption
of unimodularity. All form and output factorials are explicit.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

omit [Fintype ι] in
include hframe horth in
/-- Each actual ordered coefficient is controlled by the factorial-normalized form metric. -/
theorem formCoefficient_sq_le_factorial_mul_self [Finite ι] {k : ℕ}
    (α : DifferentialForm I M k) (v : Fin k → ι) (x : M) :
    (formCoefficient X α v x)^2 ≤
      (k.factorial : ℝ) * (normalizedMetric g k).inner x (α x) (α x) := by
  let : Fintype ι := Fintype.ofFinite ι
  rw [normalizedMetric_inner_eq_coefficients g X hframe horth,
    ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
  simpa only [pow_two] using
    (Finset.single_le_sum (fun w _ => sq_nonneg (formCoefficient X α w x)) (Finset.mem_univ v))

variable [T2Space M] [CompactSpace M] [I.Boundaryless]
include hframe horth in
/-- The squared coframe codifferential is controlled by actual torsion fluctuation alone. -/
theorem sum_codifferential_coframe_sq_le_fluctuation (x : M) :
    ∑ a, (toFunction (codifferential g (coefficientRepresenter g X 1 (fun _ => a))) x)^2 ≤
      2 * (Fintype.card ι : ℝ)^2 * ∑ a,
        (normalizedMetric g 2).inner x
          (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a) x)
          (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a) x) := by
  let B (a : ι) := frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a)
  let energy (a : ι) := (normalizedMetric g 2).inner x (B a x) (B a x)
  have hi (i : ι) : (divergence g (X i) x)^2 ≤
      (Fintype.card ι : ℝ) * (2 * ∑ a, energy a) := by
    rw [← sum_frameMeanComplement_torsionForm_eq_divergence g X hframe horth]
    calc
      (∑ j, formCoefficient X (B j) ![i, j] x)^2 ≤
          (Fintype.card ι : ℝ) * ∑ j, (formCoefficient X (B j) ![i, j] x)^2 := by
        simpa only [Finset.card_univ] using
          (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
            (f := fun j => formCoefficient X (B j) ![i, j] x))
      _ ≤ (Fintype.card ι : ℝ) * ∑ j, 2 * energy j := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
        have h := formCoefficient_sq_le_factorial_mul_self g X hframe horth (B j) ![i, j] x
        norm_num at h
        exact h
      _ = _ := by rw [← Finset.mul_sum]
  simp only [codifferential_coframe_eq_neg_divergence g X hframe horth, neg_sq]
  calc
    ∑ a, (divergence g (X a) x)^2 ≤
        ∑ _ : ι, (Fintype.card ι : ℝ) * (2 * ∑ a, energy a) :=
      Finset.sum_le_sum fun a _ => hi a
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

include hframe horth in
/-- The actual finite-output L2 trace estimate, with the same dimensional constant. -/
theorem sum_codifferential_coframe_l2_le_fluctuation :
    ∑ a, l2Pairing g 0
      (codifferential g (coefficientRepresenter g X 1 (fun _ => a)))
      (codifferential g (coefficientRepresenter g X 1 (fun _ => a))) ≤
      2 * (Fintype.card ι : ℝ)^2 * ∑ a, l2Pairing g 2
        (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a))
        (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a)) := by
  let A (a : ι) := codifferential g (coefficientRepresenter g X 1 (fun _ => a))
  let B (a : ι) := frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a)
  let ea (a : ι) (x : M) := (normalizedMetric g 0).inner x (A a x) (A a x)
  let eb (a : ι) (x : M) := (normalizedMetric g 2).inner x (B a x) (B a x)
  have hia (a : ι) : Integrable (ea a) (riemannianVolumeMeasure I M g) :=
    integrable_normalizedMetric_inner g (A a) (A a)
  have hib (a : ι) : Integrable (eb a) (riemannianVolumeMeasure I M g) :=
    integrable_normalizedMetric_inner g (B a) (B a)
  have hea (a : ι) (x : M) : ea a x = (toFunction (A a) x)^2 := by
    dsimp only [ea]
    rw [normalizedMetric_inner_zero, pow_two]
    rfl
  have hp (x : M) : ∑ a, ea a x ≤ 2 * (Fintype.card ι : ℝ)^2 * ∑ a, eb a x := by
    simp only [hea]
    exact sum_codifferential_coframe_sq_le_fluctuation g X hframe horth x
  calc
    _ = ∫ x, ∑ a, ea a x ∂riemannianVolumeMeasure I M g := by
      rw [integral_finsetSum _ (fun a _ => hia a)]
      rfl
    _ ≤ ∫ x, (2 * (Fintype.card ι : ℝ)^2) * ∑ a, eb a x
        ∂riemannianVolumeMeasure I M g := by
      apply integral_mono
        (integrable_finsetSum _ fun a _ => hia a)
        ((integrable_finsetSum _ fun a _ => hib a).const_mul _)
      exact hp
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun a _ => hib a)]
      rfl

end DifferentialGeometry.Geometry.Hodge.Frame
