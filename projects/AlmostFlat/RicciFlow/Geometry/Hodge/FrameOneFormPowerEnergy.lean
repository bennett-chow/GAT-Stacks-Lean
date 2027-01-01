/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameOneFormWeightedEnergy
import RicciFlow.Geometry.Hodge.ScalarH1
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Actual scalar power energy for one-form families

A pointwise bound on the ordinary first-order source gives the polynomial
power-energy input to scalar Moser iteration. The source condition is on dα
and δα, not on a supplied solution supremum. The output is the actual metric
gradient of the regularized family norm.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Integral.DivergenceTheorem Geometry.Operator

private theorem power_cost_le {n B m : ℝ} (hn : 0 ≤ n) (hB : 0 ≤ B) (hm : 1 ≤ m) :
    (8 / 3 : ℝ) * (8 * n * (1 + 4 * (m - 1) ^ 2) + 1) * B +
      (8 / 3 : ℝ) * ((27 / 4) * n ^ 4 *
        (8 * n * (1 + 4 * (m - 1) ^ 2) + 2 * n + 5) + 9 * n ^ 6) ≤
      ((8 / 3 : ℝ) * ((40 * n + 1) * B + (27 / 4) * n ^ 4 * (42 * n + 5) +
        9 * n ^ 6)) * m ^ 2 := by
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  have hq : 1 + 4 * (m - 1) ^ 2 ≤ 5 * m ^ 2 := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_left hq (show 0 ≤ 8 * n by positivity)
  have hcs : 8 * n * (1 + 4 * (m - 1) ^ 2) + 1 ≤ (40 * n + 1) * m ^ 2 := by
    nlinarith only [h₁, hm2]
  have h₂ := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ 2 * n + 5 by positivity)
  have he : 8 * n * (1 + 4 * (m - 1) ^ 2) + 2 * n + 5 ≤ (42 * n + 5) * m ^ 2 := by
    nlinarith only [h₁, h₂]
  have h₃ := mul_le_mul_of_nonneg_left he (show 0 ≤ (27 / 4 : ℝ) * n ^ 4 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ 9 * n ^ 6 by positivity)
  have h₅ := mul_le_mul_of_nonneg_right hcs hB
  nlinarith only [h₃, h₄, h₅]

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

include hframe horth hD in
/-- The actual positive regularized one-form norm has quartic-cost scalar power energy. -/
theorem integral_oneForm_power_gradient_le
    (α : σ → DifferentialForm I M 1) (ε : ℝ) (hε : 0 < ε)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (hsource : ∀ x, (∑ a, ordinaryFormPairingDensity g (α a) (α a) x) ≤
      B * regularizedFormFamilyPower X α ε hε 1 x) {m : ℝ} (hm : 1 ≤ m) :
    let r := regularizedFormFamilyPower X α ε hε 1
    let n := (Fintype.card ι : ℝ)
    (∫ x, normGradSqFun g (fun y => r y ^ (m / 2)) x ∂riemannianVolumeMeasure I M g) ≤
      ((8 / 3 : ℝ) * ((40 * n + 1) * B + (27 / 4) * n ^ 4 * (42 * n + 5) + 9 * n ^ 6)) *
        m ^ 4 * (∫ x, r x ^ m ∂riemannianVolumeMeasure I M g) := by
  intro r n
  let μ := riemannianVolumeMeasure I M g
  let w := regularizedFormFamilyPower X α ε hε (m - 1)
  let φ := regularizedFormFamilyPower X α ε hε (m / 2)
  let G := fun x => ∑ a, covariantFormPairingDensity g D X (α a) (α a) x
  let F := fun x => ∑ a, ordinaryFormPairingDensity g (α a) (α a) x
  let Cs := 8 * n * (1 + 4 * (m - 1) ^ 2) + 1
  let Ce := (27 / 4) * n ^ 4 * (8 * n * (1 + 4 * (m - 1) ^ 2) + 2 * n + 5) + 9 * n ^ 6
  let A := (8 / 3 : ℝ) * ((40 * n + 1) * B + (27 / 4) * n ^ 4 * (42 * n + 5) + 9 * n ^ 6)
  have hr (x : M) : 0 < r x := by
    rw [regularizedFormFamilyPower_apply g X hframe horth, Real.rpow_one]
    exact add_pos_of_pos_of_nonneg hε (Finset.sum_nonneg fun a _ =>
      normalizedMetric_inner_self_nonneg g _ _ _)
  have hp (z : ℝ) (x : M) : regularizedFormFamilyPower X α ε hε z x = r x ^ z := by
    dsimp only [r]
    rw [regularizedFormFamilyPower_apply g X hframe horth,
      regularizedFormFamilyPower_apply g X hframe horth, Real.rpow_one]
  have hw (x : M) : 0 ≤ w x := by
    rw [hp (m - 1) x]
    exact Real.rpow_nonneg (hr x).le _
  have hwr (x : M) : w x * r x = r x ^ m := by
    calc
      _ = r x ^ (m - 1) * r x ^ (1 : ℝ) := by rw [hp (m - 1) x, Real.rpow_one]
      _ = r x ^ ((m - 1) + 1) := (Real.rpow_add (hr x) _ _).symm
      _ = r x ^ m := by congr 1; ring
  have hφ : (φ : M → ℝ) = fun x => r x ^ (m / 2) := funext (hp (m / 2))
  have hgrad (x : M) : normGradSqFun g (fun y => r y ^ (m / 2)) x =
      ∑ i, (directionalDerivative (X i) φ x) ^ 2 := by
    rw [← hφ]
    exact inner_gradFun_self_eq_frame g X hframe horth φ x
  have hd (x : M) : normGradSqFun g (fun y => r y ^ (m / 2)) x ≤ m ^ 2 * (w x * G x) := by
    rw [hgrad]
    have h := form_family_power_derivative_sq_le g D X hframe horth hD α ε hε (m - 1) x
    have he : m - 1 + 1 = m := by ring
    rw [he] at h
    exact h.trans_eq (by ring)
  have hi {f : M → ℝ} (hf : Continuous f) : Integrable f μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hf
      (HasCompactSupport.of_compactSpace _)
  have hGc : Continuous G := by
    have he : G = fun x => ∑ a, ∑ i, ((1 : ℕ).factorial : ℝ)⁻¹ * ∑ v,
        directionalDerivative (X i) (formCoefficient X (α a) v) x *
          directionalDerivative (X i) (formCoefficient X (α a) v) x := by
      funext x
      simp only [G, covariantFormPairingDensity,
        normalizedMetric_covariant_inner_eq_coefficients g D X hframe horth hD]
    rw [he]
    fun_prop
  have hFc : Continuous F := continuous_finsetSum _ fun a _ =>
    (contMDiff_normalizedMetric_inner g (exteriorDerivative (α a))
      (exteriorDerivative (α a))).continuous.add
      (contMDiff_normalizedMetric_inner g (codifferential g (α a))
        (codifferential g (α a))).continuous
  have hiG := hi (w.contMDiff.continuous.mul hGc)
  have hiF := hi (w.contMDiff.continuous.mul hFc)
  have hir := hi (w.contMDiff.continuous.mul r.contMDiff.continuous)
  have hiP : Integrable (fun x => r x ^ m) μ := by
    change Integrable (fun x => w x * r x) μ at hir
    simpa only [hwr] using hir
  have hig : Integrable (fun x => normGradSqFun g (fun y => r y ^ (m / 2)) x) μ := by
    apply hi
    have he : (fun x => normGradSqFun g (fun y => r y ^ (m / 2)) x) =
      fun x => ∑ i, (directionalDerivative (X i) φ x) ^ 2 := funext hgrad
    rw [he]
    fun_prop
  have hFi : (∫ x, w x * F x ∂μ) ≤ B * ∫ x, r x ^ m ∂μ := by
    have hh := integral_mono hiF (hiP.const_mul B) (fun x =>
      (mul_le_mul_of_nonneg_left (hsource x) (hw x)).trans_eq (by rw [← hwr]; ring))
    simpa only [Pi.mul_apply, integral_const_mul] using hh
  have hE := integral_oneForm_weighted_energy_le g D X hframe horth hD α ε hε
    (sub_nonneg.mpr hm) hT
  change (∫ x, w x * G x ∂μ) ≤ (8 / 3 : ℝ) * Cs * (∫ x, w x * F x ∂μ) +
    (8 / 3 : ℝ) * Ce * 1 ^ 2 * (∫ x, w x * r x ∂μ) at hE
  simp only [one_pow, mul_one, hwr] at hE
  have hCs : 0 ≤ (8 / 3 : ℝ) * Cs := by dsimp only [Cs]; positivity
  have h₁ := mul_le_mul_of_nonneg_left hFi hCs
  have hcost := power_cost_le (n := n) (Nat.cast_nonneg _) hB hm
  have hP : 0 ≤ ∫ x, r x ^ m ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hr x).le _
  have h₂ := mul_le_mul_of_nonneg_right hcost hP
  have henergy : (∫ x, w x * G x ∂μ) ≤ A * m ^ 2 * (∫ x, r x ^ m ∂μ) := by
    change ((8 / 3 : ℝ) * Cs * B + (8 / 3 : ℝ) * Ce) * (∫ x, r x ^ m ∂μ) ≤
      A * m ^ 2 * (∫ x, r x ^ m ∂μ) at h₂
    nlinarith only [hE, h₁, h₂]
  have hgi := integral_mono hig (hiG.const_mul (m ^ 2)) hd
  rw [integral_const_mul] at hgi
  exact hgi.trans ((mul_le_mul_of_nonneg_left henergy (sq_nonneg m)).trans_eq
    (by dsimp only [A]; ring))

include hframe horth hD in
/-- Nonnegative measure scaling retains the actual scalar power-gradient bound. -/
theorem integral_oneForm_power_gradient_le_smul
    (α : σ → DifferentialForm I M 1) (ε : ℝ) (hε : 0 < ε)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (hsource : ∀ x, (∑ a, ordinaryFormPairingDensity g (α a) (α a) x) ≤
      B * regularizedFormFamilyPower X α ε hε 1 x)
    (b : ℝ) (hb : 0 ≤ b) {m : ℝ} (hm : 1 ≤ m) :
    let r := regularizedFormFamilyPower X α ε hε 1
    let n := (Fintype.card ι : ℝ)
    (∫ x, normGradSqFun g (fun y => r y ^ (m / 2)) x
      ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g) ≤
      ((8 / 3 : ℝ) * ((40 * n + 1) * B + (27 / 4) * n ^ 4 * (42 * n + 5) + 9 * n ^ 6)) *
        m ^ 4 * (∫ x, r x ^ m ∂(ENNReal.ofReal b) • riemannianVolumeMeasure I M g) := by
  intro r n
  have h := mul_le_mul_of_nonneg_left
    (integral_oneForm_power_gradient_le g D X hframe horth hD α ε hε hT hB hsource hm) hb
  simp only [integral_smul_measure, ENNReal.toReal_ofReal hb, smul_eq_mul]
  convert h using 1
  ring

end DifferentialGeometry.Geometry.Hodge.Frame
