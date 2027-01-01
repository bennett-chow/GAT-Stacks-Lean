/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameProjectionFluctuation
import RicciFlow.Geometry.Hodge.FrameTorsionFluctuation
/-!
# Actual fluctuation-dependent projection estimate

The exact mean-zero cancellation and the fluctuation trace estimate feed Hilbert
Cauchy--Schwarz, first coefficientwise and then in the factorial-normalized form
metric. The resulting genuine L2 estimate has squared dimensional constant
`6*n^4 + 3*n^2` and uses the actual torsion-fluctuation energy divided by volume.
Thus its square root has the required linear dependence on normalized a2.
The constant is not claimed optimal. The bound extends over the proved dense
smooth mean-zero core to the actual completed H1 exterior derivative. No scalar
spectral-gap, total-torsion term, curvature, or torsion derivative is used in the
smooth bound; the completed-domain bridge retains its existing torsion inputs.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
variable (g : SmoothRiemannianMetric I M)

private theorem scalar_inner (f h : C^∞⟮I, M; ℝ⟯) :
    ⟪toFormL2 g 0 (zeroFormLinearEquiv.symm f),
      toFormL2 g 0 (zeroFormLinearEquiv.symm h)⟫_ℝ = integralSmooth g (f * h) := by
  rw [toFormL2_inner, l2Pairing_apply]
  have he (f : C^∞⟮I, M; ℝ⟯) (x : M) : (zeroFormLinearEquiv.symm f x) 0 = f x :=
    congrArg (fun h : C^∞⟮I, M; ℝ⟯ => h x) (zeroFormLinearEquiv.apply_symm_apply f)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [normalizedMetric_inner_zero, he, he]
    rfl

private theorem scalar_cauchy (f h : C^∞⟮I, M; ℝ⟯) :
    (integralSmooth g (f * h))^2 ≤ integralSmooth g (f^2) * integralSmooth g (h^2) := by
  have hc := real_inner_mul_inner_self_le
    (toFormL2 g 0 (zeroFormLinearEquiv.symm f))
    (toFormL2 g 0 (zeroFormLinearEquiv.symm h))
  simpa only [scalar_inner, ← pow_two] using hc

private theorem finite_scalar_cauchy {κ : Type*} [Fintype κ]
    (f h : κ → C^∞⟮I, M; ℝ⟯) :
    (∑ a, integralSmooth g (f a * h a))^2 ≤
      (∑ a, integralSmooth g ((f a)^2)) * ∑ a, integralSmooth g ((h a)^2) := by
  let F : PiLp 2 (fun _ : κ => FormL2 g 0) :=
    WithLp.toLp 2 (fun a => toFormL2 g 0 (zeroFormLinearEquiv.symm (f a)))
  let H : PiLp 2 (fun _ : κ => FormL2 g 0) :=
    WithLp.toLp 2 (fun a => toFormL2 g 0 (zeroFormLinearEquiv.symm (h a)))
  have hc := real_inner_mul_inner_self_le F H
  simp only [PiLp.inner_apply] at hc
  dsimp only [F, H] at hc
  change (∑ a, ⟪toFormL2 g 0 (zeroFormLinearEquiv.symm (f a)),
      toFormL2 g 0 (zeroFormLinearEquiv.symm (h a))⟫_ℝ) * _ ≤ _ at hc
  simpa only [scalar_inner, ← pow_two] using hc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
omit [Fintype ι] in
include hframe horth in
private theorem coefficient_energy_le [Finite ι] {k : ℕ}
    (α : DifferentialForm I M k) (v : Fin k → ι) :
    integralSmooth g ((formCoefficient X α v)^2) ≤
      (k.factorial : ℝ) * l2Pairing g k α α := by
  let : Fintype ι := Fintype.ofFinite ι
  rw [l2Pairing_self_eq_coefficients g X hframe horth,
    ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
  have hz (w : Fin k → ι) : 0 ≤ integralSmooth g ((formCoefficient X α w)^2) :=
    integral_nonneg fun x => sq_nonneg (formCoefficient X α w x)
  exact Finset.single_le_sum (fun w _ => hz w) (Finset.mem_univ v)

omit [Fintype ι] in
include hframe horth in
private theorem one_coefficient_energy_le [Finite ι] (α : DifferentialForm I M 1) (a : ι) :
    integralSmooth g ((oneFormCoefficient g X α a)^2) ≤ l2Pairing g 1 α α := by
  let : Fintype ι := Fintype.ofFinite ι
  rw [l2Pairing_one_self_eq_coefficientEnergy g X hframe horth]
  have hz (j : ι) : 0 ≤ integralSmooth g ((oneFormCoefficient g X α j)^2) :=
    integral_nonneg fun x => sq_nonneg (oneFormCoefficient g X α j x)
  exact Finset.single_le_sum (fun j _ => hz j) (Finset.mem_univ a)

variable [I.Boundaryless]
include hframe horth in
private theorem divergence_energy_le (i : ι) :
    integralSmooth g ((divergence g (X i))^2) ≤
      2 * (Fintype.card ι : ℝ)^2 * ∑ a, l2Pairing g 2
        (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a))
        (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a)) := by
  have hc (a : ι) : l2Pairing g 0
      (codifferential g (coefficientRepresenter g X 1 (fun _ => a)))
      (codifferential g (coefficientRepresenter g X 1 (fun _ => a))) =
      integralSmooth g ((divergence g (X a))^2) := by
    rw [l2Pairing_apply]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [normalizedMetric_inner_zero]
      change (toFunction (codifferential g (coefficientRepresenter g X 1 (fun _ => a))) x) *
        (toFunction (codifferential g (coefficientRepresenter g X 1 (fun _ => a))) x) = _
      rw [codifferential_coframe_eq_neg_divergence g X hframe horth]
      change (-divergence g (X a) x) * (-divergence g (X a) x) = (divergence g (X a) x)^2
      ring
  have h := sum_codifferential_coframe_l2_le_fluctuation g X hframe horth
  simp only [hc] at h
  exact (Finset.single_le_sum (fun a _ => integral_nonneg fun x =>
    sq_nonneg (divergence g (X a) x)) (Finset.mem_univ i)).trans h

/-- Actual total L2 energy of the scalar torsion-fluctuation output forms. -/
def frameTorsionFluctuationEnergy : ℝ :=
  ∑ a, l2Pairing g 2
    (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a))
    (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a))

/-- The projected derivative coefficient is small with the actual L2 torsion fluctuation. -/
theorem projection_coefficient_sq_le_fluctuation
    (α : smoothMeanZeroFrameForms g X hframe horth 1) (i j : ι) (x : M) :
    (formCoefficient X (frameMeanProjection g X hframe horth 2
      (toFormL2 g 2 (exteriorDerivative α.val))) ![i, j] x)^2 ≤
      (12 * (Fintype.card ι : ℝ)^2 + 6) *
        (((riemannianVolumeMeasure I M g).real Set.univ)⁻¹)^2 *
        frameTorsionFluctuationEnergy g X hframe horth * l2Pairing g 1 α.val α.val := by
  let B (a : ι) := frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a)
  let EB := frameTorsionFluctuationEnergy g X hframe horth
  let EA := l2Pairing g 1 α.val α.val
  let f (a : ι) := oneFormCoefficient g X α.val a
  let A := integralSmooth g (divergence g (X i) * f j)
  let S := integralSmooth g (divergence g (X j) * f i)
  let R := ∑ a, integralSmooth g (formCoefficient X (B a) ![i, j] * f a)
  have hEB : 0 ≤ EB := Finset.sum_nonneg fun a _ => l2Pairing_self_nonneg g (B a)
  have hEA : 0 ≤ EA := l2Pairing_self_nonneg g α.val
  have hc (l a : ι) : (integralSmooth g (divergence g (X l) * f a))^2 ≤
      (2 * (Fintype.card ι : ℝ)^2 * EB) * EA := by
    apply (scalar_cauchy g (divergence g (X l)) (f a)).trans
    exact mul_le_mul (divergence_energy_le g X hframe horth l)
      (one_coefficient_energy_le g X hframe horth α.val a)
      (integral_nonneg fun y => sq_nonneg (f a y))
      (mul_nonneg (by positivity) hEB)
  have hA : A^2 ≤ (2 * (Fintype.card ι : ℝ)^2 * EB) * EA := hc i j
  have hC : S^2 ≤ (2 * (Fintype.card ι : ℝ)^2 * EB) * EA := hc j i
  have hR : R^2 ≤ (2 * EB) * EA := by
    have h := finite_scalar_cauchy g (fun a => formCoefficient X (B a) ![i, j]) f
    have hf : (∑ a, integralSmooth g ((f a)^2)) = EA :=
      (l2Pairing_one_self_eq_coefficientEnergy g X hframe horth α.val).symm
    rw [hf] at h
    apply h.trans
    calc
      _ ≤ (∑ a, 2 * l2Pairing g 2 (B a) (B a)) * EA := by
        apply mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) hEA
        have hb := coefficient_energy_le g X hframe horth (B a) ![i, j]
        norm_num at hb
        exact hb
      _ = _ := by rw [← Finset.mul_sum]; rfl
  have hp := formCoefficient_frameMeanProjection_exteriorDerivative_of_meanZero
    g X hframe horth α i j x
  simp only [map_add, neg_mul, map_neg, _root_.map_sum] at hp
  change _ = ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ * (-A + S + R) at hp
  rw [hp, mul_pow]
  have hsum : (-A + S + R)^2 ≤ 3 * (A^2 + S^2 + R^2) := by
    nlinarith [sq_nonneg (A + S), sq_nonneg (A + R), sq_nonneg (S - R)]
  calc
    _ ≤ (((riemannianVolumeMeasure I M g).real Set.univ)⁻¹)^2 *
        (3 * (A^2 + S^2 + R^2)) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ (((riemannianVolumeMeasure I M g).real Set.univ)⁻¹)^2 *
        (3 * ((2 * (Fintype.card ι : ℝ)^2 * EB) * EA +
          (2 * (Fintype.card ι : ℝ)^2 * EB) * EA + (2 * EB) * EA)) := by
      apply mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hA hC) hR) (by norm_num)
    _ = _ := by ring

/-- Actual normalized pointwise form norm of the projected derivative, with fluctuation energy. -/
theorem normalizedMetric_projection_exteriorDerivative_le_fluctuation
    (α : smoothMeanZeroFrameForms g X hframe horth 1) (x : M) :
    (normalizedMetric g 2).inner x
      (frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (exteriorDerivative α.val)) x)
      (frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (exteriorDerivative α.val)) x) ≤
      (6 * (Fintype.card ι : ℝ)^4 + 3 * (Fintype.card ι : ℝ)^2) *
        (((riemannianVolumeMeasure I M g).real Set.univ)⁻¹)^2 *
        frameTorsionFluctuationEnergy g X hframe horth * l2Pairing g 1 α.val α.val := by
  let z := frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (exteriorDerivative α.val))
  let C := (12 * (Fintype.card ι : ℝ)^2 + 6) *
    (((riemannianVolumeMeasure I M g).real Set.univ)⁻¹)^2 *
    frameTorsionFluctuationEnergy g X hframe horth * l2Pairing g 1 α.val α.val
  have hv (v : Fin 2 → ι) : (formCoefficient X z v x)^2 ≤ C := by
    have he : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [he]
    exact projection_coefficient_sq_le_fluctuation g X hframe horth α (v 0) (v 1) x
  have hs : (∑ v : Fin 2 → ι, (formCoefficient X z v x)^2) ≤
      (Fintype.card ι : ℝ)^2 * C := by
    calc
      _ ≤ ∑ _ : Fin 2 → ι, C := Finset.sum_le_sum fun v _ => hv v
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have he := normalizedMetric_inner_eq_coefficients g X hframe horth z z x
  norm_num at he
  simp only [← pow_two, one_div] at he
  change (normalizedMetric g 2).inner x (z x) (z x) ≤ _
  rw [he]
  change (2 : ℝ)⁻¹ * (∑ v : Fin 2 → ι, (formCoefficient X z v x)^2) ≤ _
  calc
    _ ≤ (2 : ℝ)⁻¹ * ((Fintype.card ι : ℝ)^2 * C) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by dsimp only [C]; ring

/-- The genuine L2 projected-derivative estimate uses normalized fluctuation energy. -/
theorem frameMeanProjection_exteriorDerivative_l2_le_fluctuation
    (α : smoothMeanZeroFrameForms g X hframe horth 1) :
    l2Pairing g 2
      (frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (exteriorDerivative α.val)))
      (frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (exteriorDerivative α.val))) ≤
      (6 * (Fintype.card ι : ℝ)^4 + 3 * (Fintype.card ι : ℝ)^2) *
        ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ *
        frameTorsionFluctuationEnergy g X hframe horth * l2Pairing g 1 α.val α.val := by
  let z := frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (exteriorDerivative α.val))
  let V := (riemannianVolumeMeasure I M g).real Set.univ
  let C := 6 * (Fintype.card ι : ℝ)^4 + 3 * (Fintype.card ι : ℝ)^2
  let e := frameTorsionFluctuationEnergy g X hframe horth * l2Pairing g 1 α.val α.val
  let : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hV : V * (V⁻¹)^2 = V⁻¹ := by
    by_cases h : V = 0
    · simp [h]
    · field_simp
  rw [l2Pairing_apply]
  calc
    _ ≤ ∫ _ : M, C * (V⁻¹)^2 * e ∂riemannianVolumeMeasure I M g := by
      apply integral_mono (integrable_normalizedMetric_inner g z z) (integrable_const _)
      intro x
      have h := normalizedMetric_projection_exteriorDerivative_le_fluctuation
        g X hframe horth α x
      dsimp only [C, V, e, z]
      nlinarith only [h]
    _ = V * (C * (V⁻¹)^2 * e) := by rw [integral_const, smul_eq_mul]
    _ = C * (V * (V⁻¹)^2) * e := by ring
    _ = _ := by rw [hV]; dsimp only [C, V, e]; ring

/-- The fluctuation-dependent bound passes to the actual mean-zero H1 domain. -/
theorem FrameH1.meanProjection_d_norm_sq_le_fluctuation
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
    (u : meanZeroFrameH1 g X hframe horth 1) :
    ‖frameMeanProjectionL2 g X hframe horth 2
      (FormH1.d g 1 (frameH1EquivFormH1 g D X hframe horth hD ht hT 1 u))‖^2 ≤
      (6 * (Fintype.card ι : ℝ)^4 + 3 * (Fintype.card ι : ℝ)^2) *
        ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ *
        frameTorsionFluctuationEnergy g X hframe horth * ‖value g X 1 u‖^2 := by
  refine (toMeanZeroFrameH1_denseRange g X hframe horth 1).induction ?_
    (isClosed_le (by fun_prop) (by fun_prop)) u
  rintro _ ⟨α, rfl⟩
  have hα := frameMeanProjection_exteriorDerivative_l2_le_fluctuation g X hframe horth α
  simp only [toMeanZeroFrameH1_coe]
  rw [frameH1EquivFormH1_apply_smooth, FormH1.d_toFormH1, value_toFrameH1,
    ← toFormL2_frameMeanProjection, toFormL2_norm_sq, toFormL2_norm_sq]
  with_reducible exact hα

end DifferentialGeometry.Geometry.Hodge.Frame
