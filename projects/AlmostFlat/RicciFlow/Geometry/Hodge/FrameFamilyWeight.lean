/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCovariantPairing
import RicciFlow.Geometry.Hodge.FrameNormalizedCoefficients
/-! # Common nonlinear weights for finite families of forms

All members of a fixed-degree family enter the same normalized squared norm.
The principal pairing and nonlinear derivative estimates sum over the family,
without any factor depending on its cardinality.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] {k : ℕ}

/-- A common smooth power of epsilon plus the actual squared family norm. -/
def regularizedFormFamilyPower
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : σ → DifferentialForm I M k)
    (ε : ℝ) (hε : 0 < ε) (q : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  regularizedCoefficientPower (normalizedFormCoefficients X (fun _ => k) α) ε hε q

omit [T2Space M] in
/-- The weight uses the original metric and exactly the exterior-power normalization. -/
theorem regularizedFormFamilyPower_apply (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (α : σ → DifferentialForm I M k)
    (ε : ℝ) (hε : 0 < ε) (q : ℝ) (x : M) :
    regularizedFormFamilyPower X α ε hε q x =
      (ε + ∑ a, (normalizedMetric g k).inner x (α a x) (α a x)) ^ q := by
  change (regularizedCoefficientNormSq _ ε x) ^ q = _
  rw [regularizedCoefficientNormSq_apply,
    sum_normalizedFormCoefficients_sq g X hframe horth]

/-- Joint principal positivity for the actual family common weight. -/
theorem form_family_weighted_covariant_pairing_ge (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0)
    (α : σ → DifferentialForm I M k)
    (ε : ℝ) (hε : 0 < ε) {q : ℝ} (hq : 0 ≤ q) (x : M) :
    let w := regularizedFormFamilyPower X α ε hε q
    w x * ∑ a, covariantFormPairingDensity g D X (α a) (α a) x ≤
    ∑ a, covariantFormPairingDensity g D X (α a) (scalarMultiply w (α a)) x := by
  intro w
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    weighted_family_covariant_pairing_ge g D X hframe horth hD
      (fun _ => k) α ε hε hq i x)
  simp only [covariantFormPairingDensity]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.mul_sum] at h
  convert h using 1 <;> rfl

/-- The true common nonlinear test has its full covariant derivative bounded jointly. -/
theorem form_family_weighted_covariant_sq_le (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0)
    (α : σ → DifferentialForm I M k)
    (ε : ℝ) (hε : 0 < ε) (q : ℝ) (x : M) :
    let w := regularizedFormFamilyPower X α ε hε q
    ∑ a, covariantFormPairingDensity g D X (scalarMultiply w (α a))
        (scalarMultiply w (α a)) x ≤
    2 * (1 + 4 * q ^ 2) * (w x) ^ 2 *
      ∑ a, covariantFormPairingDensity g D X (α a) (α a) x := by
  intro w
  let u := normalizedFormCoefficients X (fun _ => k) α
  have hr : 0 ≤ regularizedCoefficientNormSq u ε x := by
    rw [regularizedCoefficientNormSq_apply]
    positivity
  have hp : (regularizedCoefficientNormSq u ε x) ^ (2 * q) = (w x) ^ 2 := by
    change _ = (regularizedCoefficientNormSq u ε x ^ q) ^ (2 : ℕ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
    congr 1
    ring
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    weighted_family_covariant_sq_le g D X hframe horth hD
      (fun _ => k) α ε hε q i x)
  simp only [← Finset.mul_sum] at h
  change _ ≤ 2 * (1 + 4 * q ^ 2) * (regularizedCoefficientNormSq u ε x) ^ (2 * q) * _ at h
  rw [hp] at h
  simp only [covariantFormPairingDensity]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  exact h

/-- The scalar Sobolev test has the original family derivative energy. -/
theorem form_family_power_derivative_sq_le (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0)
    (α : σ → DifferentialForm I M k)
    (ε : ℝ) (hε : 0 < ε) (q : ℝ) (x : M) :
    ∑ i, (directionalDerivative (X i)
      (regularizedFormFamilyPower X α ε hε ((q + 1) / 2)) x) ^ 2 ≤
    (q + 1) ^ 2 * regularizedFormFamilyPower X α ε hε q x *
      ∑ a, covariantFormPairingDensity g D X (α a) (α a) x := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    regularized_family_power_derivative_sq_le g D X hframe horth hD
      (fun _ => k) α ε hε q i x)
  simp only [← Finset.mul_sum] at h
  simp only [covariantFormPairingDensity]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  convert h using 1 <;> rfl

end DifferentialGeometry.Geometry.Hodge.Frame
