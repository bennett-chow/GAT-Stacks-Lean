/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameOneFormWeightedError

/-! # Actual weighted one-form energy

Integration by parts and the common family weight control the actual covariant
energy by ordinary exterior/codifferential source energy and a torsion-squared
zeroth-order term. All densities are proved integrable before integration.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless] {ι σ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype σ]
variable (g : SmoothRiemannianMetric I M)
  (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (hD : ∀ i x, D (X i) x = 0)

omit [CompactSpace M] [I.Boundaryless] in
include hframe horth hD in
private theorem cov_continuous {k : ℕ} (α β : DifferentialForm I M k) :
    Continuous (covariantFormPairingDensity g D X α β) := by
  have he : covariantFormPairingDensity g D X α β = fun x => ∑ i,
      (k.factorial : ℝ)⁻¹ * ∑ v, directionalDerivative (X i) (formCoefficient X α v) x *
        directionalDerivative (X i) (formCoefficient X β v) x := by
    funext x
    simp only [covariantFormPairingDensity,
      normalizedMetric_covariant_inner_eq_coefficients g D X hframe horth hD]
  rw [he]
  fun_prop

omit [CompactSpace M] in
include hframe horth hD in
private theorem pointwise_upper
    (α : σ → DifferentialForm I M 1) (ε : ℝ) (hε : 0 < ε) (q : ℝ) {t : ℝ}
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t) (x : M) :
    let w := regularizedFormFamilyPower X α ε hε q
    let r := regularizedFormFamilyPower X α ε hε 1
    let G := ∑ a, covariantFormPairingDensity g D X (α a) (α a) x
    let F := ∑ a, ordinaryFormPairingDensity g (α a) (α a) x
    let n := (Fintype.card ι : ℝ)
    (∑ a, primeFormPairingDensity g D X (α a) (scalarMultiply w (α a)) x) -
      (∑ a, formFirstOrderRemainderDensity g X (α a) (scalarMultiply w (α a)) x) ≤
      (5 / 8 : ℝ) * (w x * G) + (8 * n * (1 + 4 * q ^ 2) + 1) * (w x * F) +
        (((27 / 4) * n ^ 4 * (8 * n * (1 + 4 * q ^ 2) + 2 * n + 5) +
          9 * n ^ 6) * t ^ 2) * (w x * r x) := by
  intro w r G F n
  have he := oneForm_weighted_operator_error_le g D X hframe horth hD α ε hε q x (hT x)
  have hb := oneForm_weighted_torsion_remainder_le g D X hframe horth hD α ε hε q x (hT x)
  have hf := oneForm_weighted_source_pairing_le g D X hframe horth hD α ε hε q x (hT x)
  have hrx : r x = ε + ∑ a, (normalizedMetric g 1).inner x (α a x) (α a x) := by
    rw [regularizedFormFamilyPower_apply g X hframe horth, Real.rpow_one]
  dsimp only at he hb hf
  rw [Finset.sum_sub_distrib] at he
  dsimp only [G, F, n]
  rw [hrx]
  linarith [le_abs_self (∑ a, primeFormPairingDensity g D X (α a) (scalarMultiply w (α a)) x -
    ∑ a, ordinaryFormPairingDensity g (α a) (scalarMultiply w (α a)) x),
    le_abs_self (∑ a, ordinaryFormPairingDensity g (α a) (scalarMultiply w (α a)) x),
    neg_le_abs (∑ a, formFirstOrderRemainderDensity g X (α a) (scalarMultiply w (α a)) x)]

include hframe horth hD in
/-- Actual finite-output one-form energy with explicit polynomial exponent constants. -/
theorem integral_oneForm_weighted_energy_le
    (α : σ → DifferentialForm I M 1) (ε : ℝ) (hε : 0 < ε) {q : ℝ} (hq : 0 ≤ q) {t : ℝ}
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t) :
    let w := regularizedFormFamilyPower X α ε hε q
    let r := regularizedFormFamilyPower X α ε hε 1
    let G := fun x => ∑ a, covariantFormPairingDensity g D X (α a) (α a) x
    let F := fun x => ∑ a, ordinaryFormPairingDensity g (α a) (α a) x
    let n := (Fintype.card ι : ℝ)
    (∫ x, w x * G x ∂riemannianVolumeMeasure I M g) ≤
      (8 / 3 : ℝ) * (8 * n * (1 + 4 * q ^ 2) + 1) *
        (∫ x, w x * F x ∂riemannianVolumeMeasure I M g) +
      (8 / 3 : ℝ) * ((27 / 4) * n ^ 4 * (8 * n * (1 + 4 * q ^ 2) + 2 * n + 5) +
        9 * n ^ 6) * t ^ 2 * (∫ x, w x * r x ∂riemannianVolumeMeasure I M g) := by
  intro w r G F n
  let μ := riemannianVolumeMeasure I M g
  let β := fun a => scalarMultiply w (α a)
  let U := fun x => ∑ a, covariantFormPairingDensity g D X (α a) (β a) x
  let P := fun x => ∑ a, primeFormPairingDensity g D X (α a) (β a) x
  let Z := fun x => ∑ a, formFirstOrderRemainderDensity g X (α a) (β a) x
  let Cs := 8 * n * (1 + 4 * q ^ 2) + 1
  let Ce := (27 / 4) * n ^ 4 * (8 * n * (1 + 4 * q ^ 2) + 2 * n + 5) + 9 * n ^ 6
  have hi {f : M → ℝ} (hf : Continuous f) : Integrable f μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hf
      (HasCompactSupport.of_compactSpace _)
  have hGc : Continuous G := continuous_finsetSum _ fun a _ =>
    cov_continuous g D X hframe horth hD (α a) (α a)
  have hFc : Continuous F := continuous_finsetSum _ fun a _ =>
    (contMDiff_normalizedMetric_inner g (exteriorDerivative (α a))
      (exteriorDerivative (α a))).continuous.add
      (contMDiff_normalizedMetric_inner g (codifferential g (α a))
        (codifferential g (α a))).continuous
  have hiG := hi (w.contMDiff.continuous.mul hGc)
  have hiF := hi (w.contMDiff.continuous.mul hFc)
  have hir := hi (w.contMDiff.continuous.mul r.contMDiff.continuous)
  have hiU : Integrable U μ := integrable_finsetSum _ fun a _ =>
    integrable_covariantFormPairingDensity g D X hframe horth hD (α a) (β a)
  have hiP : Integrable P μ := integrable_finsetSum _ fun a _ =>
    integrable_primeFormPairingDensity g D X hframe horth hD (α a) (β a)
  have hiZ : Integrable Z μ := integrable_finsetSum _ fun a _ =>
    integrable_formFirstOrderRemainderDensity g X (α a) (β a)
  have hidentity : (∫ x, P x ∂μ) = (∫ x, U x ∂μ) + ∫ x, Z x ∂μ := by
    dsimp only [P, U, Z]
    rw [integral_finsetSum _ (fun a _ =>
      integrable_primeFormPairingDensity g D X hframe horth hD (α a) (β a)),
      integral_finsetSum _ (fun a _ =>
        integrable_covariantFormPairingDensity g D X hframe horth hD (α a) (β a)),
      integral_finsetSum _ (fun a _ =>
        integrable_formFirstOrderRemainderDensity g X (α a) (β a)), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    exact integral_primePairing_eq_covariant_add_remainder g D X hframe horth hD (α a) (β a)
  have hprincipal : (∫ x, w x * G x ∂μ) ≤ ∫ x, U x ∂μ :=
    integral_mono hiG hiU fun x =>
      form_family_weighted_covariant_pairing_ge g D X hframe horth hD α ε hε hq x
  have hpoint (x : M) : P x - Z x ≤ (5 / 8 : ℝ) * (w x * G x) + Cs * (w x * F x) +
      (Ce * t ^ 2) * (w x * r x) :=
    pointwise_upper g D X hframe horth hD α ε hε q hT x
  have hupper := integral_mono (hiP.sub hiZ)
    (((hiG.const_mul (5 / 8)).add (hiF.const_mul Cs)).add (hir.const_mul (Ce * t ^ 2))) hpoint
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at hupper
  rw [integral_sub hiP hiZ, hidentity, add_sub_cancel_right] at hupper
  have hsplit : (∫ x, (5 / 8 : ℝ) * (w x * G x) + Cs * (w x * F x) +
      (Ce * t ^ 2) * (w x * r x) ∂μ) =
      (5 / 8 : ℝ) * (∫ x, w x * G x ∂μ) + Cs * (∫ x, w x * F x ∂μ) +
        (Ce * t ^ 2) * (∫ x, w x * r x ∂μ) := by
    have he1 := integral_add ((hiG.const_mul (5 / 8)).add (hiF.const_mul Cs))
      (hir.const_mul (Ce * t ^ 2))
    have he2 := integral_add (hiG.const_mul (5 / 8)) (hiF.const_mul Cs)
    simp only [Pi.add_apply, Pi.mul_apply] at he1 he2
    rw [he1, he2, integral_const_mul, integral_const_mul, integral_const_mul]
  change (∫ x, U x ∂μ) ≤ (∫ x,
    (5 / 8 : ℝ) * (w x * G x) + Cs * (w x * F x) + (Ce * t ^ 2) * (w x * r x) ∂μ) at hupper
  rw [hsplit] at hupper
  change (∫ x, w x * G x ∂μ) ≤ (8 / 3 : ℝ) * Cs * (∫ x, w x * F x ∂μ) +
    (8 / 3 : ℝ) * Ce * t ^ 2 * (∫ x, w x * r x ∂μ)
  linarith

include hframe horth hD in
/-- Common nonnegative measure rescaling preserves the actual weighted estimate. -/
theorem integral_oneForm_weighted_energy_le_smul
    (α : σ → DifferentialForm I M 1) (ε : ℝ) (hε : 0 < ε) {q : ℝ} (hq : 0 ≤ q) {t : ℝ}
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t) (b : ℝ) (hb : 0 ≤ b) :
    let w := regularizedFormFamilyPower X α ε hε q
    let r := regularizedFormFamilyPower X α ε hε 1
    let G := fun x => ∑ a, covariantFormPairingDensity g D X (α a) (α a) x
    let F := fun x => ∑ a, ordinaryFormPairingDensity g (α a) (α a) x
    let n := (Fintype.card ι : ℝ)
    (∫ x, w x * G x ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g) ≤
      (8 / 3 : ℝ) * (8 * n * (1 + 4 * q ^ 2) + 1) *
        (∫ x, w x * F x ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g) +
      (8 / 3 : ℝ) * ((27 / 4) * n ^ 4 * (8 * n * (1 + 4 * q ^ 2) + 2 * n + 5) +
        9 * n ^ 6) * t ^ 2 *
          (∫ x, w x * r x ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g) := by
  intro w r G F n
  have h := mul_le_mul_of_nonneg_left
    (integral_oneForm_weighted_energy_le g D X hframe horth hD α ε hε hq hT) hb
  simp only [integral_smul_measure, ENNReal.toReal_ofReal hb, smul_eq_mul]
  convert h using 1
  ring

end DifferentialGeometry.Geometry.Hodge.Frame
