/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameExteriorTwo
import RicciFlow.Geometry.Hodge.FrameTorsionProjection
import RicciFlow.Geometry.Hodge.FrameProjectionEstimate
/-!
# The actual L2 averaged Bianchi estimate

Actual coframe torsion forms T_a=d theta_a are closed. The exact identity for
Q3 d(Pi2 u), applied to T_a, therefore bounds the nonconstant part of d B_a by
the torsion fluctuation B and the actual torsion-mean norm. The existing
parallel-projection bound controls its constant part. Orthogonal splitting
proves sum ||d B_a||_2 ^ 2 <= 651 * n ^ 6 * t ^ 2 * sum ||B_a||_2 ^ 2 with an explicit,
nonsharp constant, in the factorial-normalized geometric form metrics.
No Jacobi hypothesis on mean torsion, differentiated-torsion bound, scalar
spectral gap, positive dimension, or curvature hypothesis is assumed.
This proves the p=2 ordinary-complex estimate; higher-Lp estimates are separate.
-/
noncomputable section
open Bundle MeasureTheory ContinuousLinearMap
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

include D hD hT in
private theorem abs_mean_torsion_coefficient (a i j : ι) (x : M) :
    |formCoefficient X (frameMeanProjection g X hframe horth 2
      (toFormL2 g 2 (frameTorsionForm g X a))) ![i, j] x| ≤ t := by
  let A := frameTensorMeanProjection g X hframe horth (frameTorsionForm g X) x
  let coeff (p : ι × ι × ι) := g.inner x (A (X p.1 x) (X p.2.1 x)) (X p.2.2 x)
  have hs : |coeff (i, j, a)| ≤ orderedBilinearNorm (g.inner x) (fun i => X i x) A := by
    unfold orderedBilinearNorm
    apply (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).2
    rw [sq_abs]
    have he := Finset.single_le_sum (s := Finset.univ)
      (f := fun p : ι × ι × ι => (coeff p) ^ 2)
      (fun p _ => sq_nonneg (coeff p)) (Finset.mem_univ (i, j, a))
    simpa only [Fintype.sum_prod_type] using he
  have he : coeff (i, j, a) = formCoefficient X
      (frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (frameTorsionForm g X a)))
      ![i, j] x := by
    dsimp only [coeff, A, frameTensorMeanProjection]
    rw [frameTensor_inner g X horth]
    change _ = (frameMeanProjection g X hframe horth 2
      (toFormL2 g 2 (frameTorsionForm g X a))) x (fun z => X (![i, j] z) x)
    congr 1
    ext z; fin_cases z <;> rfl
  rw [← he]
  exact hs.trans (orderedBilinearNorm_torsionMeanProjection_le g D X hframe horth hD hT x)

private theorem three_products {s t b₁ b₂ b₃ c₁ c₂ c₃ : ℝ}
    (hb₁ : |b₁| ≤ s) (hb₂ : |b₂| ≤ s) (hb₃ : |b₃| ≤ s)
    (hc₁ : |c₁| ≤ t) (hc₂ : |c₂| ≤ t) (hc₃ : |c₃| ≤ t) :
    |b₁ * c₁ - b₂ * c₂ + b₃ * c₃| ≤ 3 * s * t := by
  have h₁ : |b₁ * c₁| ≤ s * t := by
    rw [abs_mul]
    exact mul_le_mul hb₁ hc₁ (abs_nonneg _) ((abs_nonneg _).trans hb₁)
  have h₂ : |b₂ * c₂| ≤ s * t := by
    rw [abs_mul]
    exact mul_le_mul hb₂ hc₂ (abs_nonneg _) ((abs_nonneg _).trans hb₂)
  have h₃ : |b₃ * c₃| ≤ s * t := by
    rw [abs_mul]
    exact mul_le_mul hb₃ hc₃ (abs_nonneg _) ((abs_nonneg _).trans hb₃)
  have hsub : |b₁ * c₁ - b₂ * c₂| ≤ |b₁ * c₁| + |b₂ * c₂| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (b₁ * c₁) (-(b₂ * c₂))
  have h := (abs_add_le (b₁ * c₁ - b₂ * c₂) (b₃ * c₃)).trans (add_le_add hsub le_rfl)
  linarith

include D hD ht hT in
/-- The nonconstant derivative of an actual mean torsion form is bounded by fluctuation. -/
theorem normalizedMetric_complement_d_torsionMean_le (a : ι) (x : M) :
    let B := fun a => frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a)
    let z := frameMeanComplement g X hframe horth 3 (exteriorDerivative
      (frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (frameTorsionForm g X a))))
    (normalizedMetric g 3).inner x (z x) (z x) ≤
      3 * (Fintype.card ι : ℝ) ^ 5 * t ^ 2 * 
        ∑ b, (normalizedMetric g 2).inner x (B b x) (B b x) := by
  intro B z
  let e := ∑ b, (normalizedMetric g 2).inner x (B b x) (B b x)
  have hm₀ (b : ι) : 0 ≤ (normalizedMetric g 2).inner x (B b x) (B b x) := by
    by_cases hz : B b x = 0
    · simp [hz]
    · exact ((normalizedMetric g 2).pos x (B b x) hz).le
  have he : 0 ≤ e := Finset.sum_nonneg fun b _ => hm₀ b
  have hb (b i j : ι) : |formCoefficient X (B b) ![i, j] x| ≤ Real.sqrt (2 * e) := by
    have h := abs_formCoefficient_le g X hframe horth (B b) ![i, j] x
    change |formCoefficient X (B b) ![i, j] x| ≤
      Real.sqrt (2 * (normalizedMetric g 2).inner x (B b x) (B b x)) at h
    refine h.trans (Real.sqrt_le_sqrt ?_)
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (fun b _ => hm₀ b) (Finset.mem_univ b)) (by norm_num)
  have hz (v : Fin 3 → ι) : |formCoefficient X z v x| ≤
      3 * (Fintype.card ι : ℝ) * t * Real.sqrt (2 * e) := by
    have hv : v = ![v 0, v 1, v 2] := by ext r; fin_cases r <;> rfl
    rw [hv, meanComplement_d_meanProjection_two_coefficient g X hframe horth]
    calc
      _ ≤ ∑ b, |formCoefficient X (B b) ![v 0, v 1] x * 
          formCoefficient X (frameMeanProjection g X hframe horth 2
            (toFormL2 g 2 (frameTorsionForm g X a))) ![b, v 2] x -
        formCoefficient X (B b) ![v 0, v 2] x * 
          formCoefficient X (frameMeanProjection g X hframe horth 2
            (toFormL2 g 2 (frameTorsionForm g X a))) ![b, v 1] x +
        formCoefficient X (B b) ![v 1, v 2] x * 
          formCoefficient X (frameMeanProjection g X hframe horth 2
            (toFormL2 g 2 (frameTorsionForm g X a))) ![b, v 0] x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : ι, 3 * Real.sqrt (2 * e) * t := by
        apply Finset.sum_le_sum
        intro b _
        exact three_products (hb b _ _) (hb b _ _) (hb b _ _)
          (abs_mean_torsion_coefficient g X hframe horth D hD hT a _ _ x)
          (abs_mean_torsion_coefficient g X hframe horth D hD hT a _ _ x)
          (abs_mean_torsion_coefficient g X hframe horth D hD hT a _ _ x)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hm := normalizedMetric_self_le_of_coeff_le g X hframe horth x (z x)
    (by positivity : 0 ≤ 3 * (Fintype.card ι : ℝ) * t * Real.sqrt (2 * e)) hz
  change (normalizedMetric g 3).inner x (z x) (z x) ≤
    (6 : ℝ)⁻¹ * (Fintype.card ι : ℝ) ^ 3 * 
      (3 * (Fintype.card ι : ℝ) * t * Real.sqrt (2 * e)) ^ 2 at hm
  have hs : (Real.sqrt (2 * e)) ^ 2 = 2 * e := Real.sq_sqrt (by positivity)
  refine hm.trans_eq ?_
  simp only [mul_pow, hs]
  ring

include D hD ht hT in
/-- The actual nonconstant mean-torsion derivative has a fluctuation-small L2 norm. -/
theorem sum_complement_d_torsionMean_l2_le :
    ∑ a, l2Pairing g 3
      (frameMeanComplement g X hframe horth 3 (exteriorDerivative
        (frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (frameTorsionForm g X a)))))
      (frameMeanComplement g X hframe horth 3 (exteriorDerivative
        (frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (frameTorsionForm g X a))))) ≤
      3 * (Fintype.card ι : ℝ) ^ 6 * t ^ 2 * frameTorsionFluctuationEnergy g X hframe horth := by
  let B := fun a => frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a)
  let z := fun a => frameMeanComplement g X hframe horth 3 (exteriorDerivative
    (frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (frameTorsionForm g X a))))
  let e := fun x => ∑ b, (normalizedMetric g 2).inner x (B b x) (B b x)
  let q := 3 * (Fintype.card ι : ℝ) ^ 5 * t ^ 2
  have hi : Integrable e (riemannianVolumeMeasure I M g) :=
    integrable_finsetSum _ fun b _ => integrable_normalizedMetric_inner g (B b) (B b)
  have he : ∫ x, e x ∂riemannianVolumeMeasure I M g =
      frameTorsionFluctuationEnergy g X hframe horth := by
    rw [integral_finsetSum _ (fun b _ => integrable_normalizedMetric_inner g (B b) (B b))]
    rfl
  have h (a : ι) : l2Pairing g 3 (z a) (z a) ≤
      q * frameTorsionFluctuationEnergy g X hframe horth := by
    rw [l2Pairing_apply, ← he, ← integral_const_mul]
    apply integral_mono (integrable_normalizedMetric_inner g (z a) (z a)) (hi.const_mul q)
    intro x
    exact normalizedMetric_complement_d_torsionMean_le g X hframe horth D hD ht hT a x
  calc
    _ ≤ ∑ _ : ι, q * frameTorsionFluctuationEnergy g X hframe horth :=
      Finset.sum_le_sum fun a _ => h a
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [q]; ring

include D hD ht hT in
/-- The actual ordinary exterior derivative of torsion fluctuation is torsion-small in L2. -/
theorem sum_exteriorDerivative_torsionFluctuation_l2_le :
    ∑ a, l2Pairing g 3
      (exteriorDerivative (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a)))
      (exteriorDerivative (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a))) ≤
      651 * (Fintype.card ι : ℝ) ^ 6 * t ^ 2 * frameTorsionFluctuationEnergy g X hframe horth := by
  let B := fun a => frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a)
  let z := fun a => frameMeanComplement g X hframe horth 3 (exteriorDerivative
    (frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (frameTorsionForm g X a))))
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
  have hs (a : ι) : l2Pairing g 3 (exteriorDerivative (B a)) (exteriorDerivative (B a)) =
      ‖frameMeanProjectionL2 g X hframe horth 3 (toFormL2 g 3 (exteriorDerivative (B a)))‖ ^ 2 +
      l2Pairing g 3 (z a) (z a) := by
    rw [← toFormL2_norm_sq]
    have h := (constantFrameFormsL2 g X hframe horth 3).norm_sq_eq_add_norm_sq_starProjection
      (toFormL2 g 3 (exteriorDerivative (B a)))
    rw [Submodule.starProjection_orthogonal] at h
    change ‖toFormL2 g 3 (exteriorDerivative (B a))‖ ^ 2 =
      ‖frameMeanProjectionL2 g X hframe horth 3 (toFormL2 g 3 (exteriorDerivative (B a)))‖ ^ 2 +
      ‖frameMeanComplementL2 g X hframe horth 3 (toFormL2 g 3 (exteriorDerivative (B a)))‖ ^ 2 at h
    rw [← toFormL2_frameMeanComplement, hq, map_neg, norm_neg] at h
    simpa only [toFormL2_norm_sq] using h
  have hp (a : ι) :
      ‖frameMeanProjectionL2 g X hframe horth 3 (toFormL2 g 3 (exteriorDerivative (B a)))‖ ^ 2 ≤
      648 * (Fintype.card ι : ℝ) ^ 6 * t ^ 2 * l2Pairing g 2 (B a) (B a) := by
    have h := frameMeanProjectionL2_exteriorDerivative_norm_sq_le
      g X hframe horth D hD ht hT (B a)
    rw [toFormL2_norm_sq] at h
    convert h using 1
    ring
  have hp' := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hp a)
  rw [← Finset.mul_sum] at hp'
  have hz := sum_complement_d_torsionMean_l2_le g X hframe horth D hD ht hT
  change (∑ a, l2Pairing g 3 (z a) (z a)) ≤ _ at hz
  change (∑ a, l2Pairing g 3 (exteriorDerivative (B a)) (exteriorDerivative (B a))) ≤ _
  simp_rw [hs]
  rw [Finset.sum_add_distrib]
  have h := add_le_add hp' hz
  refine h.trans_eq ?_
  change 648 * (Fintype.card ι : ℝ) ^ 6 * t ^ 2 * 
      frameTorsionFluctuationEnergy g X hframe horth +
    3 * (Fintype.card ι : ℝ) ^ 6 * t ^ 2 * frameTorsionFluctuationEnergy g X hframe horth = _
  ring

end DifferentialGeometry.Geometry.Hodge.Frame
