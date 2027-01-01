/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameOrdinaryGaffney
/-!
# Converse Gaffney bound for the actual first-order form energies

The ordinary d/delta energy is at most four times the actual covariant frame
energy plus the same explicit torsion-squared L2 error used by the forward
ordinary Gaffney estimate. Together these prove equivalence of the two actual
first-order norms on smooth positive-degree forms. This is the quantitative
input for identifying their completions, not an assumed embedding property.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [T2Space M] [I.Boundaryless] in
private theorem metric_self_le_two (g : SmoothRiemannianMetric I M) (k : ℕ) (x : M)
    (a b : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    (normalizedMetric g k).inner x a a ≤ 2 * (normalizedMetric g k).inner x b b +
      2 * (normalizedMetric g k).inner x (a - b) (a - b) := by
  have hn : 0 ≤ (normalizedMetric g k).inner x (a - (2 : ℝ) • b) (a - (2 : ℝ) • b) := by
    by_cases hz : a - (2 : ℝ) • b = 0
    · simp [hz]
    · exact ((normalizedMetric g k).pos x _ hz).le
  simp only [_root_.map_sub, _root_.map_smul, _root_.sub_apply,
    _root_.smul_apply, smul_eq_mul, (normalizedMetric g k).symm x b a] at hn ⊢
  linarith

/-- Pointwise reverse comparison for the actual ordinary d/delta operators. -/
theorem ordinaryDensity_le_prime (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α : DifferentialForm I M (k + 1)) (x : M) :
    (normalizedMetric g (k + 2)).inner x (exteriorDerivative α x) (exteriorDerivative α x) +
      (normalizedMetric g k).inner x (codifferential g α x) (codifferential g α x) ≤
      2 * primeFormDensity g D X α x +
      (9 / 2 : ℝ) * (k + 1)^2 * (2 * k + 3) * (Fintype.card ι : ℝ)^(k + 4) *
        orderedTorsionNorm g D X x ^ 2 * (normalizedMetric g (k + 1)).inner x (α x) (α x) := by
  have hd := metric_self_le_two g (k + 2) x (exteriorDerivative α x)
    (uncurryFin (D.alternating (k + 1) α x))
  have he := normalizedMetric_exteriorDerivative_sub_uncurryFin_le g D X hframe horth hD α x
  have hc := metric_self_le_two g k x (codifferential g α x)
    (-∑ i, (D.alternating (k + 1) α x (X i x)).curryLeft (X i x))
  have hb := normalizedMetric_codifferential_add_frameContraction_le g D X hframe horth hD α x
  simp only [_root_.map_neg, _root_.neg_apply, neg_neg, sub_neg_eq_add] at hc
  simp only [Nat.cast_add, Nat.cast_one] at he
  change _ ≤ 2 * (_ + _) + _
  nlinarith

variable [CompactSpace M]

/-- Integrated reverse comparison, using actual integrability. -/
theorem ordinaryEnergy_le_prime (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) :
    l2Pairing g (k + 2) (exteriorDerivative α) (exteriorDerivative α) +
      l2Pairing g k (codifferential g α) (codifferential g α) ≤
      2 * primeFormEnergy g D X α +
      (9 / 2 : ℝ) * (k + 1)^2 * (2 * k + 3) * (Fintype.card ι : ℝ)^(k + 4) *
        t^2 * l2Pairing g (k + 1) α α := by
  let q : ℝ := (9 / 2 : ℝ) * (k + 1)^2 * (2 * k + 3) * (Fintype.card ι : ℝ)^(k + 4)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  let ed := fun x => (normalizedMetric g (k + 2)).inner x
    (exteriorDerivative α x) (exteriorDerivative α x)
  let ec := fun x => (normalizedMetric g k).inner x
    (codifferential g α x) (codifferential g α x)
  let e0 := fun x => (normalizedMetric g (k + 1)).inner x (α x) (α x)
  have hid : Integrable ed (riemannianVolumeMeasure I M g) :=
    integrable_normalizedMetric_inner g (exteriorDerivative α) (exteriorDerivative α)
  have hic : Integrable ec (riemannianVolumeMeasure I M g) :=
    integrable_normalizedMetric_inner g (codifferential g α) (codifferential g α)
  have hi0 : Integrable e0 (riemannianVolumeMeasure I M g) :=
    integrable_normalizedMetric_inner g α α
  have hip := integrable_primeFormDensity g D X hframe horth hD α
  have hi : Integrable (fun x => 2 * primeFormDensity g D X α x + (q * t^2) * e0 x)
      (riemannianVolumeMeasure I M g) := (hip.const_mul 2).add (hi0.const_mul (q * t^2))
  have hpt (x : M) : ed x + ec x ≤ 2 * primeFormDensity g D X α x + (q * t^2) * e0 x := by
    have hm : 0 ≤ e0 x := by
      by_cases ha : α x = 0
      · simp [e0, ha]
      · exact ((normalizedMetric g (k + 1)).pos x (α x) ha).le
    have hsq : orderedTorsionNorm g D X x ^2 ≤ t^2 :=
      (sq_le_sq₀ (by unfold orderedTorsionNorm; positivity) ht).2 (hT x)
    exact (ordinaryDensity_le_prime g D X hframe horth hD α x).trans
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq hq) hm))
  have h := integral_mono (hid.add hic) hi hpt
  change (∫ x, ed x ∂riemannianVolumeMeasure I M g) +
    (∫ x, ec x ∂riemannianVolumeMeasure I M g) ≤ _
  rw [← integral_add hid hic]
  refine h.trans_eq ?_
  rw [integral_add (f := fun x => 2 * primeFormDensity g D X α x)
    (g := fun x => (q * t^2) * e0 x) (hip.const_mul 2) (hi0.const_mul (q * t^2)),
    integral_const_mul, integral_const_mul]
  rfl

/-- The actual prime energy is bounded by covariant energy and a torsion error. -/
theorem twice_primeFormEnergy_le (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) :
    2 * primeFormEnergy g D X α ≤ 3 * formDerivativeEnergy g X α +
      (3 * (k + 1 : ℝ) * (Fintype.card ι : ℝ)^3)^2 * t^2 * l2Pairing g (k + 1) α α := by
  let a := 3 * (k + 1 : ℝ) * (Fintype.card ι : ℝ)^3 * t *
    Real.sqrt (l2Pairing g (k + 1) α α)
  let R := (k.factorial : ℝ)⁻¹ * ∑ v : Fin k → ι,
    integralSmooth g (oneFormRemainder g X (fun i => formCoefficient X α (Fin.cons i v)))
  have h : |R| ≤ a * Real.sqrt (formDerivativeEnergy g X α) :=
    abs_form_remainder_le g D X hframe horth hD ht hT α
  have he : primeFormEnergy g D X α = formDerivativeEnergy g X α + R :=
    primeFormEnergy_eq_derivative_add_remainder g D X hframe horth hD α
  have hn := le_abs_self R
  have hsqD := Real.sq_sqrt (formDerivativeEnergy_nonneg g X α)
  have hsq0 := Real.sq_sqrt (l2Pairing_self_nonneg g α)
  have hsa : a^2 = (3 * (k + 1 : ℝ) * (Fintype.card ι : ℝ)^3)^2 * t^2 *
      l2Pairing g (k + 1) α α := by
    dsimp only [a]
    rw [mul_pow, mul_pow, hsq0]
  nlinarith [sq_nonneg (Real.sqrt (formDerivativeEnergy g X α) - a)]

/-- Converse ordinary Gaffney bound, with the same constant as the forward inequality. -/
theorem ordinaryEnergy_le_formDerivativeEnergy (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) :
    l2Pairing g (k + 2) (exteriorDerivative α) (exteriorDerivative α) +
      l2Pairing g k (codifferential g α) (codifferential g α) ≤
      4 * formDerivativeEnergy g X α +
      (9 * (k + 1 : ℝ)^2 * ((2 * k + 3) * (Fintype.card ι : ℝ)^(k + 4) +
        (Fintype.card ι : ℝ)^6)) * t^2 * l2Pairing g (k + 1) α α := by
  have hp := ordinaryEnergy_le_prime g D X hframe horth hD ht hT α
  have hd := twice_primeFormEnergy_le g D X hframe horth hD ht hT α
  have hn := formDerivativeEnergy_nonneg g X α
  have hq : 0 ≤ (9 / 2 : ℝ) * (k + 1)^2 * (2 * k + 3) * (Fintype.card ι : ℝ)^(k + 4) *
      t^2 * l2Pairing g (k + 1) α α := by
    have := l2Pairing_self_nonneg g α
    positivity
  nlinarith

end DifferentialGeometry.Geometry.Hodge.Frame
