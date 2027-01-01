/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameBilinearEnergy
import RicciFlow.Geometry.Hodge.FrameGaffney
/-!
# Pointwise torsion control of the actual bilinear frame remainder

The bracket/divergence remainder in the scalar-principal Gaffney identity is
rewritten using the actual torsion of the parallel orthonormal frame. Each
coefficient has a local bound by 3*n^2*|T| times the full first derivative norm.
Pairing with any undifferentiated scalar test array gives the 3*n^3 bound.
These are pointwise identities and estimates, without compactness, curvature,
or a derivative-of-torsion hypothesis. They supply the coefficient control
needed when the test array is a nonlinear weight times the unknown.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Integral.DivergenceTheorem Geometry.Connection.Realization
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
/-- The actual bilinear remainder coefficient has only torsion and first scalar derivatives. -/
theorem firstOrderRemainderCoefficient_eq_torsion
    (u : ι → C^∞⟮I, M; ℝ⟯) (j : ι) (x : M) :
    firstOrderRemainderCoefficient g X u j x =
      ∑ i, (-(∑ k, g.inner x (D.torsion x (X i x) (X j x)) (X k x) *
        directionalDerivative (X k) (u i) x) +
      directionalDerivative (X j) (u i) x *
        (∑ k, g.inner x (D.torsion x (X i x) (X k x)) (X k x)) -
      directionalDerivative (X i) (u i) x *
        (∑ k, g.inner x (D.torsion x (X j x) (X k x)) (X k x))) := by
  unfold firstOrderRemainderCoefficient
  have hs (F : ι → C^∞⟮I, M; ℝ⟯) : (∑ i, F i) x = ∑ i, F i x :=
    _root_.map_sum (ContMDiffMap.evalRingHom x) F Finset.univ
  rw [hs]
  apply Finset.sum_congr rfl
  intro i _
  change mvfderiv I (u i) x (VectorField.mlieBracket I (X i) (X j) x) +
      directionalDerivative (X j) (u i) x * divergence g (X i) x -
      directionalDerivative (X i) (u i) x * divergence g (X j) x = _
  rw [bracket_action_eq_neg_sum_torsion_of_parallel g D X hframe horth hD,
    divergence_eq_sum_torsion_of_parallel g D X hframe horth hD,
    divergence_eq_sum_torsion_of_parallel g D X hframe horth hD]

omit [DecidableEq ι] in
private theorem abs_entry_le_sqrt_sum (A : ι → ι → ℝ) (i j : ι) :
    |A i j| ≤ Real.sqrt (∑ k, ∑ l, (A k l) ^ 2) := by
  apply (Real.le_sqrt (abs_nonneg _)
    (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _)).2
  rw [sq_abs]
  exact (Finset.single_le_sum (fun l _ => sq_nonneg (A i l)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg (A k l))
      (Finset.mem_univ i))

include hframe horth hD in
/-- Each actual remainder coefficient is bounded using the local ordered torsion norm alone. -/
theorem abs_firstOrderRemainderCoefficient_le
    (u : ι → C^∞⟮I, M; ℝ⟯) (j : ι) (x : M) {t : ℝ}
    (hT : orderedTorsionNorm g D X x ≤ t) :
    |firstOrderRemainderCoefficient g X u j x| ≤
      3 * (Fintype.card ι : ℝ) ^ 2 * t *
        Real.sqrt (∑ k, ∑ l, (directionalDerivative (X k) (u l) x) ^ 2) := by
  let n := (Fintype.card ι : ℝ)
  let V := Real.sqrt (∑ k, ∑ l, (directionalDerivative (X k) (u l) x) ^ 2)
  let T := fun i j k => g.inner x (D.torsion x (X i x) (X j x)) (X k x)
  have ht : 0 ≤ t := (Real.sqrt_nonneg _).trans hT
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hv (k l : ι) : |directionalDerivative (X k) (u l) x| ≤ V :=
    abs_entry_le_sqrt_sum (fun k l => directionalDerivative (X k) (u l) x) k l
  have htc (i j k : ι) : |T i j k| ≤ t :=
    (abs_torsionCoefficient_le_orderedTorsionNorm g D X x i j k).trans hT
  have htrace (i : ι) : |∑ k, T i k k| ≤ n * t := by
    calc
      _ ≤ ∑ k, |T i k k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : ι, t := Finset.sum_le_sum fun k _ => htc i k k
      _ = _ := by simp [n]
  have hbr (i : ι) : |∑ k, T i j k * directionalDerivative (X k) (u i) x| ≤ n * t * V := by
    calc
      _ ≤ ∑ k, |T i j k * directionalDerivative (X k) (u i) x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : ι, t * V := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (htc i j k) (hv k i) (abs_nonneg _) ht
      _ = _ := by simp [n]; ring
  rw [firstOrderRemainderCoefficient_eq_torsion g D X hframe horth hD]
  change |∑ i, (-(∑ k, T i j k * directionalDerivative (X k) (u i) x) +
      directionalDerivative (X j) (u i) x * (∑ k, T i k k) -
      directionalDerivative (X i) (u i) x * (∑ k, T j k k))| ≤ 3 * n ^ 2 * t * V
  calc
    _ ≤ ∑ i, |-(∑ k, T i j k * directionalDerivative (X k) (u i) x) +
      directionalDerivative (X j) (u i) x * (∑ k, T i k k) -
      directionalDerivative (X i) (u i) x * (∑ k, T j k k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, 3 * n * t * V := Finset.sum_le_sum fun i _ => by
      have h₁ := mul_le_mul (hv j i) (htrace i) (abs_nonneg _) hV
      have h₂ := mul_le_mul (hv i i) (htrace j) (abs_nonneg _) hV
      have h : |-(∑ k, T i j k * directionalDerivative (X k) (u i) x) +
          directionalDerivative (X j) (u i) x * (∑ k, T i k k) -
          directionalDerivative (X i) (u i) x * (∑ k, T j k k)| ≤
          |-(∑ k, T i j k * directionalDerivative (X k) (u i) x)| +
          |directionalDerivative (X j) (u i) x * (∑ k, T i k k)| +
          |directionalDerivative (X i) (u i) x * (∑ k, T j k k)| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      simp only [abs_neg, abs_mul] at h
      exact h.trans (by nlinarith only [hbr i, h₁, h₂])
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [n]; ring

include hframe horth hD in
/-- The bilinear torsion remainder uses the undifferentiated test and first unknown derivatives. -/
theorem abs_pairing_firstOrderRemainderCoefficient_le
    (u v : ι → C^∞⟮I, M; ℝ⟯) (x : M) {t : ℝ}
    (hT : orderedTorsionNorm g D X x ≤ t) :
    |∑ j, v j x * firstOrderRemainderCoefficient g X u j x| ≤
      3 * (Fintype.card ι : ℝ) ^ 3 * t * Real.sqrt (∑ j, (v j x) ^ 2) *
        Real.sqrt (∑ k, ∑ l, (directionalDerivative (X k) (u l) x) ^ 2) := by
  have hv (j : ι) : |v j x| ≤ Real.sqrt (∑ i, (v i x) ^ 2) := by
    apply (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)).2
    rw [sq_abs]
    exact Finset.single_le_sum (f := fun i => (v i x) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  calc
    _ ≤ ∑ j, |v j x * firstOrderRemainderCoefficient g X u j x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, Real.sqrt (∑ j, (v j x) ^ 2) *
        (3 * (Fintype.card ι : ℝ) ^ 2 * t *
          Real.sqrt (∑ k, ∑ l, (directionalDerivative (X k) (u l) x) ^ 2)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hv j) (abs_firstOrderRemainderCoefficient_le
        g D X hframe horth hD u j x hT) (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
end DifferentialGeometry.Geometry.Hodge.Frame
