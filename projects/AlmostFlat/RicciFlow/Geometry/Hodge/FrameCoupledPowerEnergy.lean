/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCoupledWeightedEnergy
import RicciFlow.Geometry.Hodge.ScalarH1
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
/-!
# Scalar power energy from the actual coupled form system

For a two-form/scalar family, a uniform bound on its actual first-order source
and unit torsion control give a quartic-exponent estimate for the gradient of
its regularized norm power. The gradient is the original metric gradient,
identified by exact Parseval in the actual orthonormal frame.

The regularization is strictly positive and dominates the actual source
squared. Every real power at least one is allowed. The estimate holds for any
common nonnegative scaling of Riemannian volume, without a Sobolev assumption.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Integral.DivergenceTheorem Geometry.Operator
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
private theorem costs {n m : ℝ} (hn : 0 ≤ n) (hm : 1 ≤ m) :
    ((16 * n + 8) * (1 + 4 * (m - 1) ^ 2) + 1) +
      (45 * n ^ 5 * (8 * n * (1 + 4 * (m - 1) ^ 2) + 2 * n + 7) + 36 * n ^ 6) ≤
    (1926 * n ^ 6 + 315 * n ^ 5 + 80 * n + 41) * m ^ 2 := by
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  have hq : 1 + 4 * (m - 1) ^ 2 ≤ 5 * m ^ 2 := by nlinarith
  have hc1 : (16 * n + 8) * (1 + 4 * (m - 1) ^ 2) + 1 ≤ (80 * n + 41) * m ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hq (show 0 ≤ 16 * n + 8 by positivity)
    nlinarith
  have hc2 : 8 * n * (1 + 4 * (m - 1) ^ 2) + 2 * n + 7 ≤
      (42 * n + 7) * m ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hq (show 0 ≤ 8 * n by positivity)
    have hh' := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ 2 * n + 7 by positivity)
    nlinarith
  have hh := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ 45 * n ^ 5 by positivity)
  have hh' := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ 36 * n ^ 6 by positivity)
  nlinarith

include hframe horth hD in
/-- A bounded actual first-order source gives quartic-power scalar gradient energy. -/
theorem integral_coupled_power_gradient_le
    (R : σ → DifferentialForm I M 2) (s : σ → DifferentialForm I M 0)
    (ε : ℝ) (hε : 0 < ε) (b : ℝ) (hb : 0 ≤ b)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ 1)
    (hF : ∀ x, (∑ a, ((normalizedMetric g 3).inner x (exteriorDerivative (R a) x)
        (exteriorDerivative (R a) x) + (normalizedMetric g 1).inner x
        ((codifferential g (R a) + exteriorDerivative (s a)) x)
        ((codifferential g (R a) + exteriorDerivative (s a)) x))) ≤ ε)
    {m : ℝ} (hm : 1 ≤ m) :
    let r := regularizedCoupledFormPower X R s ε hε 1
    let μ := (ENNReal.ofReal b) • riemannianVolumeMeasure I M g
    let n := (Fintype.card ι : ℝ)
    (∫ x, normGradSqFun g (fun y => r y ^ (m / 2)) x ∂μ) ≤
      (8 / 3 : ℝ) * (1926 * n ^ 6 + 315 * n ^ 5 + 80 * n + 41) * m ^ 4 *
        (∫ x, r x ^ m ∂μ) := by
  intro r μ n
  let f := regularizedCoupledFormPower X R s ε hε (m / 2)
  have hfeq : (fun y => r y ^ (m / 2)) = f := by
    funext x
    dsimp only [f, r]
    rw [regularizedCoupledFormPower_apply g X hframe horth,
      regularizedCoupledFormPower_apply g X hframe horth, Real.rpow_one]
  rw [hfeq]
  let q := m - 1
  let w := regularizedCoupledFormPower X R s ε hε q
  let G := fun x => ∑ a, (covariantFormPairingDensity g D X (R a) (R a) x +
    covariantFormPairingDensity g D X (s a) (s a) x)
  let F := fun x => ∑ a, ((normalizedMetric g 3).inner x (exteriorDerivative (R a) x)
    (exteriorDerivative (R a) x) + (normalizedMetric g 1).inner x
    ((codifferential g (R a) + exteriorDerivative (s a)) x)
    ((codifferential g (R a) + exteriorDerivative (s a)) x))
  let Cs := (16 * n + 8) * (1 + 4 * q ^ 2) + 1
  let Ce := 45 * n ^ 5 * (8 * n * (1 + 4 * q ^ 2) + 2 * n + 7) + 36 * n ^ 6
  let K := 1926 * n ^ 6 + 315 * n ^ 5 + 80 * n + 41
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hr (x : M) : ε ≤ r x := by
    dsimp only [r]
    rw [regularizedCoupledFormPower_apply g X hframe horth, Real.rpow_one]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => add_nonneg
      (normalizedMetric_inner_self_nonneg g 2 x _) (normalizedMetric_inner_self_nonneg g 0 x _))
  have hr0 (x : M) : 0 < r x := hε.trans_le (hr x)
  have hw (x : M) : w x = r x ^ q := by
    dsimp only [w, r]
    rw [regularizedCoupledFormPower_apply g X hframe horth,
      regularizedCoupledFormPower_apply g X hframe horth, Real.rpow_one]
  have hwr (x : M) : w x * r x = r x ^ m := by
    rw [hw]
    calc
      _ = r x ^ q * r x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r x ^ (q + 1) := (Real.rpow_add (hr0 x) q 1).symm
      _ = r x ^ m := by congr 1; dsimp only [q]; ring
  have hi {v : M → ℝ} (hv : Continuous v) : Integrable v μ :=
    (Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hv
      (HasCompactSupport.of_compactSpace _)).smul_measure ENNReal.ofReal_ne_top
  have hGc : Continuous G := by
    dsimp only [G, covariantFormPairingDensity]
    simp only [normalizedMetric_covariant_inner_eq_coefficients g D X hframe horth hD]
    fun_prop
  have hFc : Continuous F := continuous_finsetSum _ fun a _ =>
    (contMDiff_normalizedMetric_inner g (exteriorDerivative (R a))
      (exteriorDerivative (R a))).continuous.add
    (contMDiff_normalizedMetric_inner g (codifferential g (R a) + exteriorDerivative (s a))
      (codifferential g (R a) + exteriorDerivative (s a))).continuous
  have hiG := hi (w.contMDiff.continuous.mul hGc)
  have hiF := hi (w.contMDiff.continuous.mul hFc)
  have hir := hi (w.contMDiff.continuous.mul r.contMDiff.continuous)
  have hFint : (∫ x, w x * F x ∂μ) ≤ ∫ x, w x * r x ∂μ :=
    integral_mono hiF hir fun x => mul_le_mul_of_nonneg_left ((hF x).trans (hr x))
      (by rw [hw]; exact Real.rpow_nonneg (hr0 x).le _)
  have henergy := integral_coupled_weighted_energy_le_smul g D X hframe horth hD
    R s ε hε (show 0 ≤ q by dsimp only [q]; linarith) hT b hb
  change (∫ x, w x * G x ∂μ) ≤ (8 / 3 : ℝ) * Cs * (∫ x, w x * F x ∂μ) +
    (8 / 3 : ℝ) * Ce * 1 ^ 2 * (∫ x, w x * r x ∂μ) at henergy
  have hcost : Cs + Ce ≤ K * m ^ 2 := costs hn hm
  have hir0 : 0 ≤ ∫ x, w x * r x ∂μ := integral_nonneg fun x =>
    mul_nonneg (by rw [hw]; exact Real.rpow_nonneg (hr0 x).le _) (hr0 x).le
  have hCs : 0 ≤ (8 / 3 : ℝ) * Cs := by dsimp only [Cs]; positivity
  have henergy' : (∫ x, w x * G x ∂μ) ≤
      (8 / 3 : ℝ) * K * m ^ 2 * (∫ x, w x * r x ∂μ) := by
    have h₁ := mul_le_mul_of_nonneg_left hFint hCs
    have h₂ := mul_le_mul_of_nonneg_right hcost hir0
    nlinarith
  have hpoint (x : M) : normGradSqFun g f x ≤ m ^ 2 * (w x * G x) := by
    rw [normGradSqFun, inner_gradFun_self_eq_frame g X hframe horth]
    have h := coupled_power_derivative_sq_le g D X hframe horth hD R s ε hε q x
    have hq : q + 1 = m := by dsimp only [q]; ring
    rw [hq] at h
    exact h.trans_eq (by ring)
  have hgrad := integral_mono (hi (normGradSqFun_continuous g f.contMDiff))
    (hiG.const_mul (m ^ 2)) hpoint
  simp only [Pi.mul_apply] at hgrad
  rw [integral_const_mul] at hgrad
  have hh := mul_le_mul_of_nonneg_left henergy' (sq_nonneg m)
  have he : (∫ x, w x * r x ∂μ) = ∫ x, r x ^ m ∂μ := integral_congr_ae
    (Filter.Eventually.of_forall hwr)
  rw [he] at hh
  dsimp only [K] at hh
  nlinarith

end DifferentialGeometry.Geometry.Hodge.Frame
