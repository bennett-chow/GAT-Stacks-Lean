/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameOrdinaryComparison
import RicciFlow.Geometry.Hodge.FrameFormGaffney
/-!
# Ordinary Gaffney inequality from a parallel orthonormal frame

For every positive form degree p, the actual covariant derivative energy is
bounded by four times the ordinary d/delta energy plus
`9*p^2*((2*p+1)*n^(p+3)+n^6)*t^2` times the actual normalized L2 energy.
The hypotheses are an actual smooth orthonormal D-parallel frame and a uniform
bound on actual ordered torsion. The estimate has no curvature or derivative
of torsion input. It is intentionally nonsharp; its leading squared coefficient
four suffices for the small-torsion scalar-gap absorption.

Integrability is proved before monotonicity of integrals is used. Common
nonnegative rescaling covers normalized volume. The H1 completion and its
faithful L2 realization are separate subsequent results.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Integrated comparison of prime and ordinary form energies. -/
theorem primeFormEnergy_le_ordinary (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) :
    primeFormEnergy g D X α ≤
      2 * (l2Pairing g (k + 2) (exteriorDerivative α) (exteriorDerivative α) +
        l2Pairing g k (codifferential g α) (codifferential g α)) +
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
  have hi : Integrable (fun x => 2 * (ed x + ec x) + (q * t^2) * e0 x)
      (riemannianVolumeMeasure I M g) :=
    ((hid.add hic).const_mul 2).add (hi0.const_mul (q * t^2))
  have h := integral_mono (integrable_primeFormDensity g D X hframe horth hD α) hi
    (fun x => ?_)
  · refine h.trans_eq ?_
    rw [integral_add (f := fun x => 2 * (ed x + ec x))
      (g := fun x => (q * t^2) * e0 x) ((hid.add hic).const_mul 2) (hi0.const_mul (q * t^2)),
      integral_const_mul, integral_const_mul, integral_add hid hic]
    rfl
  have hm : 0 ≤ e0 x := by
    by_cases ha : α x = 0
    · simp [e0, ha]
    · exact ((normalizedMetric g (k + 1)).pos x (α x) ha).le
  have hsq : orderedTorsionNorm g D X x ^2 ≤ t^2 :=
    (sq_le_sq₀ (by unfold orderedTorsionNorm; positivity) ht).2 (hT x)
  exact (primeFormDensity_le_ordinary g D X hframe horth hD α x).trans
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq hq) hm))

/-- Young inequality applied to the actual prime Gaffney remainder. -/
theorem formDerivativeEnergy_le_twice_prime_add (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) :
    formDerivativeEnergy g X α ≤ 2 * primeFormEnergy g D X α +
      (3 * (k + 1 : ℝ) * (Fintype.card ι : ℝ)^3)^2 * t^2 * l2Pairing g (k + 1) α α := by
  let a := 3 * (k + 1 : ℝ) * (Fintype.card ι : ℝ)^3 * t *
    Real.sqrt (l2Pairing g (k + 1) α α)
  let R := (k.factorial : ℝ)⁻¹ * ∑ v : Fin k → ι,
    integralSmooth g (oneFormRemainder g X (fun i => formCoefficient X α (Fin.cons i v)))
  have h : |R| ≤ a * Real.sqrt (formDerivativeEnergy g X α) :=
    abs_form_remainder_le g D X hframe horth hD ht hT α
  have he : primeFormEnergy g D X α = formDerivativeEnergy g X α + R :=
    primeFormEnergy_eq_derivative_add_remainder g D X hframe horth hD α
  have hn := neg_le_abs R
  have hsqD := Real.sq_sqrt (formDerivativeEnergy_nonneg g X α)
  have hsq0 := Real.sq_sqrt (l2Pairing_self_nonneg g α)
  have hsa : a^2 = (3 * (k + 1 : ℝ) * (Fintype.card ι : ℝ)^3)^2 * t^2 *
      l2Pairing g (k + 1) α α := by
    dsimp only [a]
    rw [mul_pow, mul_pow, hsq0]
  nlinarith [sq_nonneg (Real.sqrt (formDerivativeEnergy g X α) - a)]

/-- Ordinary Gaffney estimate for actual forms in every positive degree. -/
theorem formDerivativeEnergy_le_ordinary (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) :
    formDerivativeEnergy g X α ≤
      4 * (l2Pairing g (k + 2) (exteriorDerivative α) (exteriorDerivative α) +
        l2Pairing g k (codifferential g α) (codifferential g α)) +
      (9 * (k + 1 : ℝ)^2 * ((2 * k + 3) * (Fintype.card ι : ℝ)^(k + 4) +
        (Fintype.card ι : ℝ)^6)) * t^2 * l2Pairing g (k + 1) α α := by
  have hp := primeFormEnergy_le_ordinary g D X hframe horth hD ht hT α
  have hd := formDerivativeEnergy_le_twice_prime_add g D X hframe horth hD ht hT α
  nlinarith

/-- Common scaling of all energies preserves the Gaffney constant. -/
theorem formDerivativeEnergy_le_ordinary_scaled (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) {c : ℝ} (hc : 0 ≤ c) :
    c * formDerivativeEnergy g X α ≤
      4 * (c * (l2Pairing g (k + 2) (exteriorDerivative α) (exteriorDerivative α) +
        l2Pairing g k (codifferential g α) (codifferential g α))) +
      (9 * (k + 1 : ℝ)^2 * ((2 * k + 3) * (Fintype.card ι : ℝ)^(k + 4) +
        (Fintype.card ι : ℝ)^6)) * t^2 * (c * l2Pairing g (k + 1) α α) := by
  have h := mul_le_mul_of_nonneg_left
    (formDerivativeEnergy_le_ordinary g D X hframe horth hD ht hT α) hc
  convert h using 1
  ring

end DifferentialGeometry.Geometry.Hodge.Frame
