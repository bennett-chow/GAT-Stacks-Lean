/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameConnection
import RicciFlow.Geometry.Hodge.FrameFormEnergy
import RicciFlow.Geometry.Hodge.Codifferential

/-!
# Ordinary exterior derivative and codifferential versus a parallel connection

The actual Levi-Civita-minus-D connection formula gives pointwise torsion bounds
for ordinary d minus alternation of D and ordinary delta plus contraction of D,
in every degree. All pairings are the normalized geometric form metric; the
ordered torsion norm has no factorial normalization. The explicit constants are
nonsharp and remain valid for an empty frame and degrees above the dimension.
No curvature or derivative-of-torsion bound is assumed.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Geometry.Connection ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Ordinary d minus alternation of D is alternation of the actual connection difference. -/
theorem exteriorDerivative_sub_uncurryFin_eq (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    {k : ℕ} (α : DifferentialForm I M k) (x : M) :
    exteriorDerivative α x - uncurryFin (D.alternating k α x) =
      uncurryFin ((leviCivitaConnectionOfMetric g).alternating k α x - D.alternating k α x) := by
  rw [exteriorDerivative_eq_uncurryFin_leviCivita g α x]
  exact (map_sub uncurryFinCLM _ _).symm

/-- Ordered coefficients of the exterior-derivative error are controlled by actual torsion. -/
theorem abs_exteriorDerivative_sub_uncurryFin_apply_le (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α : DifferentialForm I M k)
    (v : Fin (k + 1) → ι) (x : M) :
    |(exteriorDerivative α x - uncurryFin (D.alternating k α x)) (fun j => X (v j) x)| ≤
      (k + 1 : ℝ) * ((3 / 2 : ℝ) * k * Fintype.card ι * orderedTorsionNorm g D X x *
        Real.sqrt ((k.factorial : ℝ) * (normalizedMetric g k).inner x (α x) (α x))) := by
  rw [exteriorDerivative_sub_uncurryFin_eq g, uncurryFin_apply]
  calc
    _ ≤ ∑ r : Fin (k + 1), |(-1 : ℤ)^r.val •
        (((leviCivitaConnectionOfMetric g).alternating k α x - D.alternating k α x)
          (X (v r) x) (r.removeNth (fun j => X (v j) x)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin (k + 1), (3 / 2 : ℝ) * k * Fintype.card ι * orderedTorsionNorm g D X x *
        Real.sqrt ((k.factorial : ℝ) * (normalizedMetric g k).inner x (α x) (α x)) := by
      apply Finset.sum_le_sum
      intro r _
      rw [← Real.norm_eq_abs, norm_isUnit_zsmul _ (.pow _ isUnit_one.neg), Real.norm_eq_abs]
      exact abs_leviCivita_alternating_sub_parallel_apply_le g D X hframe horth hD α
        (v r) (r.removeNth v) x
    _ = _ := by simp

omit [I.Boundaryless] in
/-- Ordinary delta plus the D contraction is minus contraction of the connection difference. -/
theorem codifferential_add_frameContraction_eq (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) (x : M) :
    codifferential g α x + (∑ i, (D.alternating (k + 1) α x (X i x)).curryLeft (X i x)) =
      -∑ i, (((leviCivitaConnectionOfMetric g).alternating (k + 1) α x (X i x) -
        D.alternating (k + 1) α x (X i x)).curryLeft (X i x)) := by
  let b := hframe.toBasisAt (x := x) (Set.mem_univ x)
  have hb (j : ι) : b j = X j x := IsLocalFrameOn.toBasisAt_coe ..
  have hbo : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [hb] using horth x
  rw [codifferential_apply_orthonormal g α b hbo]
  simp only [hb]
  have hc (a b : TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) (v : TangentSpace I x) :
      (a - b).curryLeft v = a.curryLeft v - b.curryLeft v := by
    ext w
    rfl
  simp only [hc, Finset.sum_sub_distrib]
  abel

omit [I.Boundaryless] in
/-- Ordered coefficients of the codifferential error are controlled by actual torsion. -/
theorem abs_codifferential_add_frameContraction_apply_le (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α : DifferentialForm I M (k + 1))
    (v : Fin k → ι) (x : M) :
    |(codifferential g α x +
      (∑ i, (D.alternating (k + 1) α x (X i x)).curryLeft (X i x))) (fun j => X (v j) x)| ≤
      (Fintype.card ι : ℝ) * ((3 / 2 : ℝ) * (k + 1) * Fintype.card ι *
        orderedTorsionNorm g D X x * Real.sqrt (((k + 1).factorial : ℝ) *
          (normalizedMetric g (k + 1)).inner x (α x) (α x))) := by
  rw [codifferential_add_frameContraction_eq g D X hframe horth]
  simp only [ContinuousAlternatingMap.neg_apply, abs_neg, ContinuousAlternatingMap.sum_apply,
    curryLeft_apply_apply]
  calc
    _ ≤ ∑ i, |((leviCivitaConnectionOfMetric g).alternating (k + 1) α x (X i x) -
        D.alternating (k + 1) α x (X i x)) (Matrix.vecCons (X i x) (fun j => X (v j) x))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, (3 / 2 : ℝ) * (k + 1) * Fintype.card ι * orderedTorsionNorm g D X x *
        Real.sqrt (((k + 1).factorial : ℝ) * (normalizedMetric g (k + 1)).inner x (α x) (α x)) := by
      apply Finset.sum_le_sum
      intro i _
      have hc : Matrix.vecCons (X i x) (fun j => X (v j) x) =
          (fun j => X ((Fin.cons i v : Fin (k + 1) → ι) j) x) := by
        ext j
        cases j using Fin.cases <;> rfl
      rw [hc]
      simpa only [Nat.cast_add, Nat.cast_one] using
        abs_leviCivita_alternating_sub_parallel_apply_le g D X hframe horth hD α
          i (Fin.cons i v) x
    _ = _ := by simp

omit [T2Space M] [I.Boundaryless] in
/-- A uniform ordered coefficient bound gives a normalized form-metric bound. -/
theorem normalizedMetric_self_le_of_coeff_le (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (x : M) (a : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) {bound : ℝ} (hC : 0 ≤ bound)
    (ha : ∀ v : Fin k → ι, |a (fun j => X (v j) x)| ≤ bound) :
    (normalizedMetric g k).inner x a a ≤
      (k.factorial : ℝ)⁻¹ * (Fintype.card ι : ℝ)^k * bound^2 := by
  let b := hframe.toBasisAt (x := x) (Set.mem_univ x)
  have hb (j : ι) : b j = X j x := IsLocalFrameOn.toBasisAt_coe ..
  have hbo : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [hb] using horth x
  rw [normalizedMetric_inner_eq_sum g k x b hbo]
  simp only [hb, ← pow_two]
  calc
    _ ≤ (k.factorial : ℝ)⁻¹ * ∑ _v : Fin k → ι, bound^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro v _
      exact (sq_abs _).symm.trans_le ((sq_le_sq₀ (abs_nonneg _) hC).2 (ha v))
    _ = _ := by simp; ring

/-- Normalized squared d-error bound in every degree, with an explicit nonsharp constant. -/
theorem normalizedMetric_exteriorDerivative_sub_uncurryFin_le (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α : DifferentialForm I M k) (x : M) :
    (normalizedMetric g (k + 1)).inner x
      (exteriorDerivative α x - uncurryFin (D.alternating k α x))
      (exteriorDerivative α x - uncurryFin (D.alternating k α x)) ≤
      (9 / 4 : ℝ) * k^2 * (k + 1) * (Fintype.card ι : ℝ)^(k + 3) *
        orderedTorsionNorm g D X x ^ 2 * (normalizedMetric g k).inner x (α x) (α x) := by
  have hC : 0 ≤ (k + 1 : ℝ) * ((3 / 2 : ℝ) * k * Fintype.card ι *
      orderedTorsionNorm g D X x *
        Real.sqrt ((k.factorial : ℝ) * (normalizedMetric g k).inner x (α x) (α x))) := by
    unfold orderedTorsionNorm
    positivity
  have h := normalizedMetric_self_le_of_coeff_le g X hframe horth x _ hC
    (fun v => abs_exteriorDerivative_sub_uncurryFin_apply_le g D X hframe horth hD α v x)
  convert h using 1
  have hm : 0 ≤ (normalizedMetric g k).inner x (α x) (α x) := by
    by_cases ha : α x = 0
    · simp [ha]
    · exact ((normalizedMetric g k).pos x (α x) ha).le
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp : (k + 1 : ℝ) ≠ 0 := by positivity
  simp only [mul_pow]
  rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hm)]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [show k + 3 = (k + 1) + 2 by omega, pow_add]
  field_simp
  ring


omit [I.Boundaryless] in
/-- Normalized squared delta-error bound in every positive degree. -/
theorem normalizedMetric_codifferential_add_frameContraction_le
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α : DifferentialForm I M (k + 1)) (x : M) :
    (normalizedMetric g k).inner x
      (codifferential g α x + ∑ i, (D.alternating (k + 1) α x (X i x)).curryLeft (X i x))
      (codifferential g α x + ∑ i, (D.alternating (k + 1) α x (X i x)).curryLeft (X i x)) ≤
      (9 / 4 : ℝ) * (k + 1)^3 * (Fintype.card ι : ℝ)^(k + 4) *
        orderedTorsionNorm g D X x ^ 2 * (normalizedMetric g (k + 1)).inner x (α x) (α x) := by
  have hC : 0 ≤ (Fintype.card ι : ℝ) * ((3 / 2 : ℝ) * (k + 1) * Fintype.card ι *
      orderedTorsionNorm g D X x * Real.sqrt (((k + 1).factorial : ℝ) *
        (normalizedMetric g (k + 1)).inner x (α x) (α x))) := by
    unfold orderedTorsionNorm
    positivity
  have h := normalizedMetric_self_le_of_coeff_le g X hframe horth x _ hC
    (fun v => abs_codifferential_add_frameContraction_apply_le g D X hframe horth hD α v x)
  convert h using 1
  have hm : 0 ≤ (normalizedMetric g (k + 1)).inner x (α x) (α x) := by
    by_cases ha : α x = 0
    · simp [ha]
    · exact ((normalizedMetric g (k + 1)).pos x (α x) ha).le
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [mul_pow]
  rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hm)]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [pow_add]
  field_simp
  ring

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

/-- Pointwise comparison of the actual prime density with ordinary d/delta energy. -/
theorem primeFormDensity_le_ordinary (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α : DifferentialForm I M (k + 1)) (x : M) :
    primeFormDensity g D X α x ≤
      2 * ((normalizedMetric g (k + 2)).inner x (exteriorDerivative α x) (exteriorDerivative α x) +
        (normalizedMetric g k).inner x (codifferential g α x) (codifferential g α x)) +
      (9 / 2 : ℝ) * (k + 1)^2 * (2 * k + 3) * (Fintype.card ι : ℝ)^(k + 4) *
        orderedTorsionNorm g D X x ^ 2 * (normalizedMetric g (k + 1)).inner x (α x) (α x) := by
  have hd := metric_self_le_two g (k + 2) x (uncurryFin (D.alternating (k + 1) α x))
    (exteriorDerivative α x)
  have he := normalizedMetric_exteriorDerivative_sub_uncurryFin_le g D X hframe horth hD α x
  have hc := metric_self_le_two g k x
    (∑ i, (D.alternating (k + 1) α x (X i x)).curryLeft (X i x)) (-codifferential g α x)
  have hb := normalizedMetric_codifferential_add_frameContraction_le g D X hframe horth hD α x
  have hn (l : ℕ) (a b : TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) :
      (normalizedMetric g l).inner x (a - b) (a - b) =
        (normalizedMetric g l).inner x (b - a) (b - a) := by
    simp only [_root_.map_sub, _root_.sub_apply]
    ring
  rw [hn] at hd
  simp only [_root_.map_neg, _root_.neg_apply, neg_neg, sub_neg_eq_add] at hc
  rw [add_comm (∑ i, (D.alternating (k + 1) α x (X i x)).curryLeft (X i x))
    (codifferential g α x)] at hc
  simp only [Nat.cast_add, Nat.cast_one] at he
  change _ + _ ≤ _
  nlinarith

end DifferentialGeometry.Geometry.Hodge.Frame
