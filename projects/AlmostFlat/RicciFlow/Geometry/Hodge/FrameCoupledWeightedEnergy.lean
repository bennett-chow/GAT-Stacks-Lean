/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCoupledError
import RicciFlow.Geometry.Hodge.FrameCoupledGaffney
/-!
# Integrated weighted energy for the actual coupled form system

The actual two-form/scalar common-weight test gives a bound for its full
covariant derivative energy in terms of the actual first-order source
`d R, delta R + d s` and a torsion-squared zeroth-order term. The principal
energy absorbs the three geometric errors, with no differentiated torsion.
All constants are explicit and quadratic in the weight exponent.

The second theorem preserves the inequality under any common nonnegative
scaling of the Riemannian measure, including normalized volume.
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
    (R : σ → DifferentialForm I M 2) (s : σ → DifferentialForm I M 0)
    (ε : ℝ) (hε : 0 < ε) (q : ℝ) {t : ℝ}
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t) (x : M) :
    let w := regularizedCoupledFormPower X R s ε hε q
    let r := regularizedCoupledFormPower X R s ε hε 1
    let G := fun x => ∑ a, (covariantFormPairingDensity g D X (R a) (R a) x +
      covariantFormPairingDensity g D X (s a) (s a) x)
    let F := fun x => ∑ a, ((normalizedMetric g 3).inner x (exteriorDerivative (R a) x)
        (exteriorDerivative (R a) x) + (normalizedMetric g 1).inner x ((codifferential g (R a) +
          exteriorDerivative (s a)) x)
        ((codifferential g (R a) + exteriorDerivative (s a)) x))
    let n := (Fintype.card ι : ℝ)
    (∑ a, ((normalizedMetric g 3).inner x (exteriorDerivative (R a) x)
        (exteriorDerivative (scalarMultiply w (R a)) x) +
      (normalizedMetric g 1).inner x ((codifferential g (R a) + exteriorDerivative (s a)) x)
        ((codifferential g (scalarMultiply w (R a)) +
          exteriorDerivative (scalarMultiply w (s a))) x))) -
    (∑ a, (ordinaryFormPairingDensity g (R a) (scalarMultiply w (R a)) x -
      primeFormPairingDensity g D X (R a) (scalarMultiply w (R a)) x +
      formFirstOrderRemainderDensity g X (R a) (scalarMultiply w (R a)) x)) ≤
    (5 / 8 : ℝ) * (w x * G x) + ((16 * n + 8) * (1 + 4 * q ^ 2) + 1) * (w x * F x) +
      ((45 * n ^ 5 * (8 * n * (1 + 4 * q ^ 2) + 2 * n + 7) + 36 * n ^ 6) * t ^ 2) * (w x * r x)
        := by
  intro w r G F n
  let β := fun a => scalarMultiply w (R a)
  let ζ := fun a => scalarMultiply w (s a)
  let V := fun x => ∑ a, ((normalizedMetric g 3).inner x (exteriorDerivative (R a) x)
      (exteriorDerivative (β a) x) + (normalizedMetric g 1).inner x ((codifferential g (R a) +
        exteriorDerivative (s a)) x)
      ((codifferential g (β a) + exteriorDerivative (ζ a)) x))
  let Z := fun x => ∑ a, (ordinaryFormPairingDensity g (R a) (β a) x -
    primeFormPairingDensity g D X (R a) (β a) x + formFirstOrderRemainderDensity g X (R a) (β a) x)
  let Cs := (16 * n + 8) * (1 + 4 * q ^ 2) + 1
  let Ce := 45 * n ^ 5 * (8 * n * (1 + 4 * q ^ 2) + 2 * n + 7) + 36 * n ^ 6
  have he := coupled_weighted_operator_error_le g D X hframe horth hD R s ε hε q x (hT x)
  have hb := coupled_weighted_torsion_remainder_le g D X hframe horth hD R s ε hε q x (hT x)
  have hf := coupled_weighted_source_pairing_le g D X hframe horth hD R s ε hε q x (hT x)
  have hrx : r x = ε + ∑ a, ((normalizedMetric g 2).inner x (R a x) (R a x) +
    (normalizedMetric g 0).inner x (s a x) (s a x)) := by
    rw [regularizedCoupledFormPower_apply g X hframe horth, Real.rpow_one]
  change |V x| ≤ _ at hf
  have hz : Z x = -(∑ a, (primeFormPairingDensity g D X (R a) (β a) x -
      ordinaryFormPairingDensity g (R a) (β a) x)) +
    ∑ a, formFirstOrderRemainderDensity g X (R a) (β a) x := by
    dsimp only [Z]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hz' : -Z x ≤ |∑ a, (primeFormPairingDensity g D X (R a) (β a) x -
      ordinaryFormPairingDensity g (R a) (β a) x)| +
    |∑ a, formFirstOrderRemainderDensity g X (R a) (β a) x| := by
    rw [hz]
    linarith [le_abs_self (∑ a, (primeFormPairingDensity g D X (R a) (β a) x -
      ordinaryFormPairingDensity g (R a) (β a) x)),
      neg_le_abs (∑ a, formFirstOrderRemainderDensity g X (R a) (β a) x)]
  dsimp only at he hb hf
  change |∑ a, (primeFormPairingDensity g D X (R a) (β a) x -
    ordinaryFormPairingDensity g (R a) (β a) x)| ≤ _ at he
  change |∑ a, formFirstOrderRemainderDensity g X (R a) (β a) x| ≤ _ at hb
  dsimp only [Cs, Ce, n, G, F]
  rw [hrx]
  nlinarith [le_abs_self (V x)]

include hframe horth hD in
/-- Integrated weighted Gaffney estimate for the actual coupled first-order system. -/
theorem integral_coupled_weighted_energy_le
    (R : σ → DifferentialForm I M 2) (s : σ → DifferentialForm I M 0)
    (ε : ℝ) (hε : 0 < ε) {q : ℝ} (hq : 0 ≤ q) {t : ℝ}
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t) :
    let w := regularizedCoupledFormPower X R s ε hε q
    let r := regularizedCoupledFormPower X R s ε hε 1
    let G := fun x => ∑ a, (covariantFormPairingDensity g D X (R a) (R a) x +
      covariantFormPairingDensity g D X (s a) (s a) x)
    let F := fun x => ∑ a, ((normalizedMetric g 3).inner x (exteriorDerivative (R a) x)
        (exteriorDerivative (R a) x) + (normalizedMetric g 1).inner x ((codifferential g (R a) +
          exteriorDerivative (s a)) x)
        ((codifferential g (R a) + exteriorDerivative (s a)) x))
    let n := (Fintype.card ι : ℝ)
    (∫ x, w x * G x ∂riemannianVolumeMeasure I M g) ≤
      (8 / 3 : ℝ) * ((16 * n + 8) * (1 + 4 * q ^ 2) + 1) * (∫ x, w x * F x
        ∂riemannianVolumeMeasure I M g) + (8 / 3 : ℝ) * (45 * n ^ 5 * (8 * n * (1 + 4 * q ^ 2) +
        2 * n + 7) + 36 * n ^ 6) * t ^ 2 * (∫ x, w x * r x ∂riemannianVolumeMeasure I M g) := by
  intro w r G F n
  let μ := riemannianVolumeMeasure I M g
  let β := fun a => scalarMultiply w (R a)
  let ζ := fun a => scalarMultiply w (s a)
  let U := fun x => ∑ a, (covariantFormPairingDensity g D X (R a) (β a) x +
    covariantFormPairingDensity g D X (s a) (ζ a) x)
  let V := fun x => ∑ a, ((normalizedMetric g 3).inner x (exteriorDerivative (R a) x)
      (exteriorDerivative (β a) x) + (normalizedMetric g 1).inner x ((codifferential g (R a) +
        exteriorDerivative (s a)) x)
      ((codifferential g (β a) + exteriorDerivative (ζ a)) x))
  let Z := fun x => ∑ a, (ordinaryFormPairingDensity g (R a) (β a) x -
    primeFormPairingDensity g D X (R a) (β a) x + formFirstOrderRemainderDensity g X (R a) (β a) x)
  let Cs := (16 * n + 8) * (1 + 4 * q ^ 2) + 1
  let Ce := 45 * n ^ 5 * (8 * n * (1 + 4 * q ^ 2) + 2 * n + 7) + 36 * n ^ 6
  have hi {f : M → ℝ} (hf : Continuous f) : Integrable f μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hf
      (HasCompactSupport.of_compactSpace _)
  have hGc : Continuous G := continuous_finsetSum _ fun a _ =>
    (cov_continuous g D X hframe horth hD (R a) (R a)).add
      (cov_continuous g D X hframe horth hD (s a) (s a))
  have hFc : Continuous F := continuous_finsetSum _ fun a _ =>
    (contMDiff_normalizedMetric_inner g (exteriorDerivative (R a))
      (exteriorDerivative (R a))).continuous.add
    (contMDiff_normalizedMetric_inner g (codifferential g (R a) + exteriorDerivative (s a))
      (codifferential g (R a) + exteriorDerivative (s a))).continuous
  have hiG := hi (w.contMDiff.continuous.mul hGc)
  have hiF := hi (w.contMDiff.continuous.mul hFc)
  have hir := hi (w.contMDiff.continuous.mul r.contMDiff.continuous)
  have hiU : Integrable U μ := integrable_finsetSum _ fun a _ =>
    (integrable_covariantFormPairingDensity g D X hframe horth hD (R a) (β a)).add
      (integrable_covariantFormPairingDensity g D X hframe horth hD (s a) (ζ a))
  have hiV : Integrable V μ := integrable_finsetSum _ fun a _ =>
    (integrable_normalizedMetric_inner g (exteriorDerivative (R a)) (exteriorDerivative (β a))).add
      (integrable_normalizedMetric_inner g (codifferential g (R a) + exteriorDerivative (s a))
        (codifferential g (β a) + exteriorDerivative (ζ a)))
  have hiZ : Integrable Z μ := integrable_finsetSum _ fun a _ =>
    (((integrable_normalizedMetric_inner g (exteriorDerivative (R a))
      (exteriorDerivative (β a))).add
      (integrable_normalizedMetric_inner g (codifferential g (R a)) (codifferential g (β a)))).sub
      (integrable_primeFormPairingDensity g D X hframe horth hD (R a) (β a))).add
      (integrable_formFirstOrderRemainderDensity g X (R a) (β a))
  have hVu : (∫ x, V x ∂μ) = ∑ a,
      (l2Pairing g 3 (exteriorDerivative (R a)) (exteriorDerivative (β a)) + l2Pairing g 1
        (codifferential g (R a) + exteriorDerivative (s a))
          (codifferential g (β a) + exteriorDerivative (ζ a))) := by
    dsimp only [V]
    have hsum := integral_finsetSum Finset.univ (fun a _ =>
      (integrable_normalizedMetric_inner g (exteriorDerivative (R a))
        (exteriorDerivative (β a))).add
        (integrable_normalizedMetric_inner g (codifferential g (R a) + exteriorDerivative (s a))
          (codifferential g (β a) + exteriorDerivative (ζ a))))
    simp only [Pi.add_apply] at hsum
    rw [hsum]
    apply Finset.sum_congr rfl
    intro a _
    exact integral_add (integrable_normalizedMetric_inner g _ _)
      (integrable_normalizedMetric_inner g _ _)
  have hidentity : (∫ x, U x ∂μ) = ∫ x, V x - Z x ∂μ := by
    rw [integral_sub hiV hiZ, hVu]
    exact integral_coupled_covariant_pairing g D X hframe horth hD R β s ζ
  have hprincipal : (∫ x, w x * G x ∂μ) ≤ ∫ x, U x ∂μ :=
    integral_mono hiG hiU fun x =>
      coupled_weighted_covariant_pairing_ge g D X hframe horth hD R s ε hε hq x
  have hpoint (x : M) : V x - Z x ≤
      (5 / 8 : ℝ) * (w x * G x) + Cs * (w x * F x) + (Ce * t ^ 2) * (w x * r x) :=
    pointwise_upper g D X hframe horth hD R s ε hε q hT x
  have hupper := integral_mono (hiV.sub hiZ)
    (((hiG.const_mul (5 / 8)).add (hiF.const_mul Cs)).add (hir.const_mul (Ce * t ^ 2))) hpoint
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at hupper
  rw [← hidentity] at hupper
  have hsplit : (∫ x, (5 / 8 : ℝ) * (w x * G x) + Cs * (w x * F x) + (Ce * t ^ 2) * (w x * r x)
    ∂μ) =
      (5 / 8 : ℝ) * (∫ x, w x * G x ∂μ) + Cs * (∫ x, w x * F x ∂μ) + (Ce * t ^ 2) * (∫ x, w x *
        r x ∂μ) := by
    have he1 := integral_add ((hiG.const_mul (5 / 8)).add (hiF.const_mul Cs))
      (hir.const_mul (Ce * t ^ 2))
    have he2 := integral_add (hiG.const_mul (5 / 8)) (hiF.const_mul Cs)
    simp only [Pi.add_apply, Pi.mul_apply] at he1 he2
    rw [he1, he2, integral_const_mul, integral_const_mul, integral_const_mul]
  change (∫ x, U x ∂μ) ≤ (∫ x,
    (5 / 8 : ℝ) * (w x * G x) + Cs * (w x * F x) + (Ce * t ^ 2) * (w x * r x) ∂μ) at hupper
  rw [hsplit] at hupper
  change (∫ x, w x * G x ∂μ) ≤ (8 / 3 : ℝ) * Cs * (∫ x, w x * F x ∂μ) + (8 / 3 : ℝ) * Ce * t ^ 2
    * (∫ x, w x * r x ∂μ)
  linarith

include hframe horth hD in
/-- The actual weighted energy estimate is preserved by a common nonnegative measure scaling. -/
theorem integral_coupled_weighted_energy_le_smul
    (R : σ → DifferentialForm I M 2) (s : σ → DifferentialForm I M 0)
    (ε : ℝ) (hε : 0 < ε) {q : ℝ} (hq : 0 ≤ q) {t : ℝ}
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t) (b : ℝ) (hb : 0 ≤ b) :
    let w := regularizedCoupledFormPower X R s ε hε q
    let r := regularizedCoupledFormPower X R s ε hε 1
    let G := fun x => ∑ a, (covariantFormPairingDensity g D X (R a) (R a) x +
      covariantFormPairingDensity g D X (s a) (s a) x)
    let F := fun x => ∑ a, ((normalizedMetric g 3).inner x (exteriorDerivative (R a) x)
        (exteriorDerivative (R a) x) + (normalizedMetric g 1).inner x ((codifferential g (R a) +
          exteriorDerivative (s a)) x)
        ((codifferential g (R a) + exteriorDerivative (s a)) x))
    let n := (Fintype.card ι : ℝ)
    (∫ x, w x * G x ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g) ≤
      (8 / 3 : ℝ) * ((16 * n + 8) * (1 + 4 * q ^ 2) + 1) * (∫ x, w x * F x
        ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g) +
      (8 / 3 : ℝ) * (45 * n ^ 5 * (8 * n * (1 + 4 * q ^ 2) + 2 * n + 7) +
        36 * n ^ 6) * t ^ 2 *
        (∫ x, w x * r x ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g) := by
  intro w r G F n
  have h := mul_le_mul_of_nonneg_left
    (integral_coupled_weighted_energy_le g D X hframe horth hD R s ε hε hq hT) hb
  simp only [integral_smul_measure, ENNReal.toReal_ofReal hb, smul_eq_mul]
  convert h using 1; ring

end DifferentialGeometry.Geometry.Hodge.Frame
