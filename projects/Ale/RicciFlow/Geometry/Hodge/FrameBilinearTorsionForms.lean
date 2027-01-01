/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameBilinearTorsion
/-!
# Actual all-degree bilinear torsion remainder

Finite Cauchy--Schwarz extends the pointwise scalar-array remainder estimate
without an output-dimension loss. Actual alternating coefficient slices then
recover the exact reciprocal factorial in the form pairing, giving the bound
3*degree*n^3*|T|*|test|*|D unknown| in the normalized geometric form metrics.
No compactness, curvature, or derivative of torsion enters. The derivative
direction retains a separate orthonormal sum rather than another factorial.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (hD : ∀ i x, D (X i) x = 0)

include hframe horth hD in
/-- Finite output does not increase the actual bilinear first-order torsion constant. -/
theorem abs_sum_pairing_firstOrderRemainderCoefficient_le
    {σ : Type*} [Fintype σ] (u v : σ → ι → C^∞⟮I, M; ℝ⟯) (x : M) {t : ℝ}
    (hT : orderedTorsionNorm g D X x ≤ t) :
    |∑ a, ∑ j, v a j x * firstOrderRemainderCoefficient g X (u a) j x| ≤
      3 * (Fintype.card ι : ℝ) ^ 3 * t * Real.sqrt (∑ a, ∑ j, (v a j x) ^ 2) *
        Real.sqrt (∑ a, ∑ k, ∑ l, (directionalDerivative (X k) (u a l) x) ^ 2) := by
  let C := 3 * (Fintype.card ι : ℝ) ^ 3 * t
  have ht : 0 ≤ t := (Real.sqrt_nonneg _).trans hT
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  calc
    _ ≤ ∑ a, |∑ j, v a j x * firstOrderRemainderCoefficient g X (u a) j x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, C * (Real.sqrt (∑ j, (v a j x) ^ 2) *
        Real.sqrt (∑ k, ∑ l, (directionalDerivative (X k) (u a l) x) ^ 2)) := by
      apply Finset.sum_le_sum
      intro a _
      simpa only [C, mul_assoc] using abs_pairing_firstOrderRemainderCoefficient_le
        g D X hframe horth hD (u a) (v a) x hT
    _ = C * ∑ a, Real.sqrt (∑ j, (v a j x) ^ 2) *
        Real.sqrt (∑ k, ∑ l, (directionalDerivative (X k) (u a l) x) ^ 2) :=
      (Finset.mul_sum ..).symm
    _ ≤ C * (Real.sqrt (∑ a, ∑ j, (v a j x) ^ 2) *
        Real.sqrt (∑ a, ∑ k, ∑ l, (directionalDerivative (X k) (u a l) x) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact Real.sum_sqrt_mul_sqrt_le _ (fun a => Finset.sum_nonneg fun j _ => sq_nonneg _)
        (fun a => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _)
    _ = _ := by ring

/-- The actual zeroth-test first-order remainder density in the form Gaffney identity. -/
def formFirstOrderRemainderDensity {k : ℕ}
    (α β : DifferentialForm I M (k + 1)) (x : M) : ℝ :=
  (k.factorial : ℝ)⁻¹ * ∑ v : Fin k → ι, ∑ j,
    formCoefficient X β (Fin.cons j v) x *
      firstOrderRemainderCoefficient g X (fun i => formCoefficient X α (Fin.cons i v)) j x

omit [DecidableEq ι] in
private theorem sum_cons {k : ℕ} (f : (Fin (k + 1) → ι) → ℝ) :
    (∑ v : Fin k → ι, ∑ j, f (Fin.cons j v)) = ∑ w, f w := by
  rw [Finset.sum_comm, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => ι)),
    Fintype.sum_prod_type]
  rfl

include hframe horth hD in
/-- All-degree actual bilinear remainder bound with the normalized form factorial. -/
theorem abs_formFirstOrderRemainderDensity_le
    {k : ℕ} (α β : DifferentialForm I M (k + 1)) (x : M) {t : ℝ}
    (hT : orderedTorsionNorm g D X x ≤ t) :
    |formFirstOrderRemainderDensity g X α β x| ≤
      3 * (k + 1 : ℝ) * (Fintype.card ι : ℝ) ^ 3 * t *
        Real.sqrt ((normalizedMetric g (k + 1)).inner x (β x) (β x)) *
        Real.sqrt (∑ i, (normalizedMetric g (k + 1)).inner x
          (D.alternating (k + 1) α x (X i x)) (D.alternating (k + 1) α x (X i x))) := by
  let U := (normalizedMetric g (k + 1)).inner x (β x) (β x)
  let V := ∑ i, (normalizedMetric g (k + 1)).inner x
    (D.alternating (k + 1) α x (X i x)) (D.alternating (k + 1) α x (X i x))
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpf : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hU : (∑ v : Fin k → ι, ∑ j, (formCoefficient X β (Fin.cons j v) x) ^ 2) =
      ((k + 1).factorial : ℝ) * U := by
    rw [sum_cons (fun w => (formCoefficient X β w x) ^ 2)]
    have h := normalizedMetric_inner_eq_coefficients g X hframe horth β β x
    change U = _ at h
    rw [h]
    simp only [← pow_two]
    field_simp
  have hV : (∑ v : Fin k → ι, ∑ i, ∑ j,
      (directionalDerivative (X i) (formCoefficient X α (Fin.cons j v)) x) ^ 2) =
      ((k + 1).factorial : ℝ) * V := by
    rw [Finset.sum_comm]
    have hs (i : ι) := sum_cons (fun w =>
      (directionalDerivative (X i) (formCoefficient X α w) x) ^ 2)
    simp_rw [hs]
    dsimp only [V]
    simp only [normalizedMetric_covariant_inner_eq_coefficients g D X hframe horth hD,
      ← pow_two, ← Finset.mul_sum]
    field_simp
  have h := abs_sum_pairing_firstOrderRemainderCoefficient_le g D X hframe horth hD
    (fun (v : Fin k → ι) i => formCoefficient X α (Fin.cons i v))
    (fun (v : Fin k → ι) i => formCoefficient X β (Fin.cons i v)) x hT
  rw [hU, hV] at h
  have hi : 0 ≤ (k.factorial : ℝ)⁻¹ := by positivity
  change |(k.factorial : ℝ)⁻¹ * _| ≤ _
  rw [abs_mul, abs_of_nonneg hi]
  have hm := mul_le_mul_of_nonneg_left h hi
  refine hm.trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
  have he : (k.factorial : ℝ)⁻¹ * ((k + 1).factorial : ℝ) = k + 1 := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  calc
    _ = ((k.factorial : ℝ)⁻¹ * (Real.sqrt ((k + 1).factorial : ℝ)) ^ 2) *
        (3 * (Fintype.card ι : ℝ) ^ 3 * t * Real.sqrt U * Real.sqrt V) := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _), he]; ring
end DifferentialGeometry.Geometry.Hodge.Frame
