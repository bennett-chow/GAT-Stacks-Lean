/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCoframeReconstruction
import RicciFlow.Geometry.Hodge.FrameWeightedDerivative
/-!
# Actual normalized coefficient arrays for mixed-degree form families

A finite family of differential forms, possibly of different degrees, gives a
single genuine smooth scalar array by multiplying degree-p ordered coefficients
by 1/sqrt(p!). The array pairing and every frame derivative pairing equal the
actual normalized form metrics. Thus one common regularized weight has positive
joint principal energy, a derivative bound without output-cardinality loss, and
the scalar power derivative estimate needed by Sobolev iteration.

All statements include zero degrees, above-dimension zero fibers, and empty
output families. The metric on alternating maps remains explicit; no operator
norm is identified with this metric. No PDE or torsion derivative is assumed.
-/
noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]

/-- The genuine finite array of form coefficients with exterior-power normalization. -/
def normalizedFormCoefficients
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (p : σ → ℕ) (α : (a : σ) → DifferentialForm I M (p a))
    (av : (a : σ) × (Fin (p a) → ι)) : C^∞⟮I, M; ℝ⟯ :=
  (Real.sqrt ((p av.1).factorial : ℝ))⁻¹ • formCoefficient X (α av.1) av.2

private theorem coefficient_factor_sq (p : ℕ) :
    ((Real.sqrt (p.factorial : ℝ))⁻¹) ^ 2 = (p.factorial : ℝ)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (by positivity)]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem directionalDerivative_const_smul
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (c : ℝ) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    directionalDerivative Y (c • f) x = c * directionalDerivative Y f x := by
  change mvfderiv I (fun y => c * f y) x (Y x) = _
  exact mvfderiv_const_mul_apply c (Y x) f.mdifferentiableAt

omit [T2Space M] in
/-- Pairings of normalized arrays agree with the genuine form metrics. -/
theorem sum_normalizedFormCoefficients_mul (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (p : σ → ℕ) (α β : (a : σ) → DifferentialForm I M (p a)) (x : M) :
    ∑ av, normalizedFormCoefficients X p α av x * normalizedFormCoefficients X p β av x =
      ∑ a, (normalizedMetric g (p a)).inner x (α a x) (β a x) := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [normalizedMetric_inner_eq_coefficients g X hframe horth, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  change ((Real.sqrt ((p a).factorial : ℝ))⁻¹ * formCoefficient X (α a) v x) *
    ((Real.sqrt ((p a).factorial : ℝ))⁻¹ * formCoefficient X (β a) v x) = _
  calc
    _ = ((Real.sqrt ((p a).factorial : ℝ))⁻¹) ^ 2 *
      (formCoefficient X (α a) v x * formCoefficient X (β a) v x) := by ring
    _ = _ := by rw [coefficient_factor_sq]

omit [T2Space M] in
/-- The finite array uses exactly the actual normalized form norm in every degree. -/
theorem sum_normalizedFormCoefficients_sq (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (p : σ → ℕ) (α : (a : σ) → DifferentialForm I M (p a)) (x : M) :
    ∑ av, (normalizedFormCoefficients X p α av x) ^ 2 =
      ∑ a, (normalizedMetric g (p a)).inner x (α a x) (α a x) := by
  simpa only [pow_two] using
    sum_normalizedFormCoefficients_mul g X hframe horth p α α x

/-- Mixed derivative pairings retain the actual covariant derivative metric. -/
theorem sum_derivative_normalizedFormCoefficients_mul
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0)
    (p : σ → ℕ) (α β : (a : σ) → DifferentialForm I M (p a)) (i : ι) (x : M) :
    ∑ av, directionalDerivative (X i) (normalizedFormCoefficients X p α av) x *
        directionalDerivative (X i) (normalizedFormCoefficients X p β av) x =
      ∑ a, (normalizedMetric g (p a)).inner x
        (D.alternating (p a) (α a) x (X i x))
        (D.alternating (p a) (β a) x (X i x)) := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [normalizedMetric_covariant_inner_eq_coefficients g D X hframe horth hD, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [normalizedFormCoefficients, directionalDerivative_const_smul]
  calc
    _ = ((Real.sqrt ((p a).factorial : ℝ))⁻¹) ^ 2 *
      (directionalDerivative (X i) (formCoefficient X (α a) v) x *
        directionalDerivative (X i) (formCoefficient X (β a) v) x) := by ring
    _ = _ := by rw [coefficient_factor_sq]

/-- The normalized finite array retains the actual full covariant derivative norm. -/
theorem sum_derivative_normalizedFormCoefficients_sq
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0)
    (p : σ → ℕ) (α : (a : σ) → DifferentialForm I M (p a)) (i : ι) (x : M) :
    ∑ av, (directionalDerivative (X i) (normalizedFormCoefficients X p α av) x) ^ 2 =
      ∑ a, (normalizedMetric g (p a)).inner x
        (D.alternating (p a) (α a) x (X i x))
        (D.alternating (p a) (α a) x (X i x)) := by
  simpa only [pow_two] using
    sum_derivative_normalizedFormCoefficients_mul g D X hframe horth hD p α α i x

omit [T2Space M] [FiniteDimensional ℝ E] [DecidableEq ι] [Fintype ι] [Fintype σ] in
/-- Actual scalar multiplication acts on every normalized coefficient by that same scalar. -/
theorem normalizedFormCoefficients_scalarMultiply
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (p : σ → ℕ) (α : (a : σ) → DifferentialForm I M (p a))
    (f : C^∞⟮I, M; ℝ⟯) (av : (a : σ) × (Fin (p a) → ι)) :
    normalizedFormCoefficients X p (fun a => scalarMultiply f (α a)) av =
      f * normalizedFormCoefficients X p α av := by
  ext x
  simp only [normalizedFormCoefficients, formCoefficient_scalarMultiply,
    ContMDiffMap.coe_smul, Pi.smul_apply, ContMDiffMap.coe_mul, Pi.mul_apply, smul_eq_mul]
  ring

/-- The common weight of an arbitrary mixed-degree family has jointly positive principal energy. -/
theorem weighted_family_covariant_pairing_ge
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0)
    (p : σ → ℕ) (α : (a : σ) → DifferentialForm I M (p a))
    (ε : ℝ) (hε : 0 < ε) {q : ℝ} (hq : 0 ≤ q) (i : ι) (x : M) :
    let w := regularizedCoefficientPower (normalizedFormCoefficients X p α) ε hε q
    w x * ∑ a, (normalizedMetric g (p a)).inner x
      (D.alternating (p a) (α a) x (X i x)) (D.alternating (p a) (α a) x (X i x)) ≤
    ∑ a, (normalizedMetric g (p a)).inner x (D.alternating (p a) (α a) x (X i x))
      (D.alternating (p a) (scalarMultiply w (α a)) x (X i x)) := by
  intro w
  have h := weightedCoefficientDerivative_pairing_ge
    (X i) (normalizedFormCoefficients X p α) ε hε hq x
  rw [sum_derivative_normalizedFormCoefficients_sq g D X hframe horth hD] at h
  rw [← sum_derivative_normalizedFormCoefficients_mul g D X hframe horth hD
    p α (fun a => scalarMultiply w (α a)) i x]
  simp only [normalizedFormCoefficients_scalarMultiply]
  exact h

/-- The actual mixed-degree weighted test has a dimension-free derivative bound. -/
theorem weighted_family_covariant_sq_le
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0)
    (p : σ → ℕ) (α : (a : σ) → DifferentialForm I M (p a))
    (ε : ℝ) (hε : 0 < ε) (q : ℝ) (i : ι) (x : M) :
    let w := regularizedCoefficientPower (normalizedFormCoefficients X p α) ε hε q
    ∑ a, (normalizedMetric g (p a)).inner x
      (D.alternating (p a) (scalarMultiply w (α a)) x (X i x))
      (D.alternating (p a) (scalarMultiply w (α a)) x (X i x)) ≤
    2 * (1 + 4 * q ^ 2) * regularizedCoefficientNormSq
      (normalizedFormCoefficients X p α) ε x ^ (2 * q) *
      ∑ a, (normalizedMetric g (p a)).inner x
        (D.alternating (p a) (α a) x (X i x)) (D.alternating (p a) (α a) x (X i x)) := by
  intro w
  have h := weightedCoefficientDerivative_sq_le
    (X i) (normalizedFormCoefficients X p α) ε hε q x
  rw [sum_derivative_normalizedFormCoefficients_sq g D X hframe horth hD] at h
  rw [← sum_derivative_normalizedFormCoefficients_sq g D X hframe horth hD
    p (fun a => scalarMultiply w (α a)) i x]
  simp only [normalizedFormCoefficients_scalarMultiply]
  exact h

/-- The scalar power used in Sobolev iteration has the actual mixed-degree gradient energy. -/
theorem regularized_family_power_derivative_sq_le
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0)
    (p : σ → ℕ) (α : (a : σ) → DifferentialForm I M (p a))
    (ε : ℝ) (hε : 0 < ε) (q : ℝ) (i : ι) (x : M) :
    (directionalDerivative (X i) (regularizedCoefficientPower
      (normalizedFormCoefficients X p α) ε hε ((q + 1) / 2)) x) ^ 2 ≤
    (q + 1) ^ 2 * regularizedCoefficientNormSq (normalizedFormCoefficients X p α) ε x ^ q *
      ∑ a, (normalizedMetric g (p a)).inner x
        (D.alternating (p a) (α a) x (X i x)) (D.alternating (p a) (α a) x (X i x)) := by
  have h := regularizedCoefficientPower_derivative_sq_le
    (X i) (normalizedFormCoefficients X p α) ε hε q x
  rw [sum_derivative_normalizedFormCoefficients_sq g D X hframe horth hD] at h
  exact h
end DifferentialGeometry.Geometry.Hodge.Frame
