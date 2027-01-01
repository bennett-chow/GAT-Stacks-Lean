/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCoefficient
import RicciFlow.Geometry.Hodge.FrameGaffney

/-!
# Levi-Civita versus a parallel frame connection

Koszul expresses every Levi-Civita frame coefficient in the actual torsion of a
connection making a smooth orthonormal frame parallel. Each coefficient is at
most 3/2 times the ordered torsion norm. In every form degree, the induced
connection difference acts algebraically on the form coefficients. Its explicit
coefficient bound uses the normalized metric, with the factorial shown.

These are actual connection and form evaluations, with no curvature or torsion
derivative assumption. They prepare comparison of ordinary d and delta with
the prime operators; they do not themselves claim that comparison's integrated
energy bound. No ambient alternating-map norm is redefined.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
omit [Fintype ι] in
/-- Koszul gives the full Levi-Civita coefficient from the parallel connection torsion. -/
theorem leviCivita_coefficient_eq_torsion (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (i j k : ι) (x : M) :
    g.inner x (leviCivitaConnectionOfMetric g (X j) x (X i x)) (X k x) =
      (1 / 2 : ℝ) * (-g.inner x (D.torsion x (X i x) (X j x)) (X k x) +
        g.inner x (D.torsion x (X j x) (X k x)) (X i x) -
        g.inner x (D.torsion x (X k x) (X i x)) (X j x)) := by
  have hc (a b : ι) : (fun y => g.inner y (X a y) (X b y)) =
      fun _ : M => if a = b then 1 else 0 := funext fun y => horth y a b
  rw [leviCivitaConnectionOfMetric_inner_eq_koszulScalar g (X i) (X j) (X k) x
    ((X i).contMDiff.mdifferentiable (by simp) x)
    ((X j).contMDiff.mdifferentiable (by simp) x)
    ((X k).contMDiff.mdifferentiable (by simp) x)]
  simp only [koszulScalar, hc, directionalDerivAlong, mvfderiv_const, _root_.zero_apply,
    bracket_eq_neg_torsion_of_parallel D X hD, map_neg, zero_add, zero_sub]
  rw [g.symm x (X i x), g.symm x (X j x), g.symm x (X k x)]
  ring


/-- Every Levi-Civita frame coefficient is at most 3/2 of the actual ordered torsion norm. -/
theorem abs_leviCivita_coefficient_le (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (i j k : ι) (x : M) :
    |g.inner x (leviCivitaConnectionOfMetric g (X j) x (X i x)) (X k x)| ≤
      (3 / 2 : ℝ) * orderedTorsionNorm g D X x := by
  rw [leviCivita_coefficient_eq_torsion g D X horth hD, abs_mul]
  norm_num only [abs_div, abs_one, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  have h₁ := abs_torsionCoefficient_le_orderedTorsionNorm g D X x i j k
  have h₂ := abs_torsionCoefficient_le_orderedTorsionNorm g D X x j k i
  have h₃ := abs_torsionCoefficient_le_orderedTorsionNorm g D X x k i j
  have hs := abs_sub
    (-g.inner x (D.torsion x (X i x) (X j x)) (X k x) +
      g.inner x (D.torsion x (X j x) (X k x)) (X i x))
    (g.inner x (D.torsion x (X k x) (X i x)) (X j x))
  have ha := abs_add_le (-g.inner x (D.torsion x (X i x) (X j x)) (X k x))
    (g.inner x (D.torsion x (X j x) (X k x)) (X i x))
  rw [abs_neg] at ha
  linarith

variable [T2Space M]
/-- The actual induced connection differentiates coefficients and acts in every form slot. -/
theorem alternating_apply_frame (g : SmoothRiemannianMetric I M)
    (C : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : DifferentialForm I M k) (i : ι) (v : Fin k → ι) (x : M) :
    C.alternating k α x (X i x) (fun j => X (v j) x) =
      directionalDerivative (X i) (formCoefficient X α v) x -
        ∑ r : Fin k, ∑ j, g.inner x (C (X (v r)) x (X i x)) (X j x) *
          formCoefficient X α (Function.update v r j) x := by
  classical
  rw [CovariantDerivative.alternating_apply_of_mdifferentiableAt C k
    (fun j y => X (v j) y) α.mdifferentiableAt (fun j => (X (v j)).mdifferentiableAt)]
  change directionalDerivative (X i) (formCoefficient X α v) x - _ = _
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  change (α x).toAlternatingMap (Function.update (fun l => X (v l) x) r
    (C (X (v r)) x (X i x))) = _
  conv_lhs => rw [← sum_inner_smul_eq g X hframe horth x (C (X (v r)) x (X i x))]
  rw [(α x).toAlternatingMap.map_update_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [(α x).toAlternatingMap.map_update_smul]
  change _ * α x (Function.update (fun l => X (v l) x) r (X j x)) = _
  have hu : Function.update (fun l => X (v l) x) r (X j x) =
      (fun l => X (Function.update v r j l) x) := by
    ext l
    by_cases hl : l = r <;> simp [hl]
  rw [hu]
  rfl


/-- The induced Levi-Civita/parallel connection difference is a zeroth-order slot action. -/
theorem leviCivita_alternating_sub_parallel_apply (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α : DifferentialForm I M k)
    (i : ι) (v : Fin k → ι) (x : M) :
    ((leviCivitaConnectionOfMetric g).alternating k α x (X i x) -
      D.alternating k α x (X i x)) (fun j => X (v j) x) =
      -∑ r : Fin k, ∑ j,
        g.inner x (leviCivitaConnectionOfMetric g (X (v r)) x (X i x)) (X j x) *
          formCoefficient X α (Function.update v r j) x := by
  rw [ContinuousAlternatingMap.sub_apply, alternating_apply_frame g _ X hframe horth,
    alternating_apply_eq_derivative_coefficient D X hD]
  ring


omit [T2Space M] [Fintype ι] in
/-- Each ordered coefficient is bounded by the factorial-weighted actual metric norm. -/
theorem abs_formCoefficient_le [Finite ι] (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : DifferentialForm I M k) (v : Fin k → ι) (x : M) :
    |formCoefficient X α v x| ≤
      Real.sqrt ((k.factorial : ℝ) * (normalizedMetric g k).inner x (α x) (α x)) := by
  let := Fintype.ofFinite ι
  rw [normalizedMetric_inner_eq_coefficients g X hframe horth]
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  apply (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun w _ => mul_self_nonneg _)).2
  rw [sq_abs]
  exact (show formCoefficient X α v x ^ 2 ≤ ∑ w, formCoefficient X α w x ^ 2 from
    Finset.single_le_sum (fun w _ => sq_nonneg (formCoefficient X α w x))
      (Finset.mem_univ v)).trans_eq
      (by simp only [pow_two])

/-- A direct all-degree coefficient bound for the actual induced connection difference. -/
theorem abs_leviCivita_alternating_sub_parallel_apply_le (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α : DifferentialForm I M k)
    (i : ι) (v : Fin k → ι) (x : M) :
    |((leviCivitaConnectionOfMetric g).alternating k α x (X i x) -
      D.alternating k α x (X i x)) (fun j => X (v j) x)| ≤
      (3 / 2 : ℝ) * k * Fintype.card ι * orderedTorsionNorm g D X x *
        Real.sqrt ((k.factorial : ℝ) * (normalizedMetric g k).inner x (α x) (α x)) := by
  rw [leviCivita_alternating_sub_parallel_apply g D X hframe horth hD, abs_neg]
  let U := Real.sqrt ((k.factorial : ℝ) * (normalizedMetric g k).inner x (α x) (α x))
  have hT : 0 ≤ (3 / 2 : ℝ) * orderedTorsionNorm g D X x := by
    unfold orderedTorsionNorm
    positivity
  calc
    _ ≤ ∑ r : Fin k, |∑ j,
        g.inner x (leviCivitaConnectionOfMetric g (X (v r)) x (X i x)) (X j x) *
          formCoefficient X α (Function.update v r j) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin k, ∑ j,
        |g.inner x (leviCivitaConnectionOfMetric g (X (v r)) x (X i x)) (X j x) *
          formCoefficient X α (Function.update v r j) x| :=
      Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin k, ∑ _j : ι, (3 / 2 : ℝ) * orderedTorsionNorm g D X x * U := by
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (abs_leviCivita_coefficient_le g D X horth hD i (v r) j x)
        (abs_formCoefficient_le g X hframe horth α (Function.update v r j) x)
        (abs_nonneg _) hT
    _ = _ := by simp [U]; ring

end DifferentialGeometry.Geometry.Hodge.Frame
