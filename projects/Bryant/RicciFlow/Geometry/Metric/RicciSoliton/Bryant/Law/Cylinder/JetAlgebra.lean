/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.JetScale

/-! # Algebra of intrinsic covariant jet bounds

Norm inequalities for finite sums and constant multiples allow the component
curvature contractions to be combined before applying the interior estimate. -/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Tensor
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M]
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

theorem covariantJetSize_smul (g : SmoothRiemannianMetric I₄ M) {r : ℕ} (c : ℝ) (A : Field r)
    (j : ℕ) (x : M) : covariantJetSize g (c • A) j x = |c| * covariantJetSize g A j x := by
  unfold covariantJetSize
  rw [iterCov_smul]
  change √(normSq0S g x (r+j) (c • _)) = _
  rw [normSq0S_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem covariantJetSize_add (g : SmoothRiemannianMetric I₄ M) {r : ℕ} (A B : Field r)
    (j : ℕ) (x : M) :
    covariantJetSize g (A+B) j x ≤ covariantJetSize g A j x + covariantJetSize g B j x := by
  obtain ⟨e,he⟩ := BryantComparison.exists_frame g x finrank_euclideanSpace_fin
  unfold covariantJetSize
  rw [iterCov_add]
  exact sqrt_normSq0S_add_le g _ _ e (metricInverseInBasis_of_orthonormal g e he)

theorem covariantJetSize_sum (g : SmoothRiemannianMetric I₄ M) {r : ℕ} {ι : Type*}
    (s : Finset ι) (A : ι → Field r) (j : ℕ) (x : M) :
    covariantJetSize g (∑ i ∈ s, A i) j x ≤ ∑ i ∈ s, covariantJetSize g (A i) j x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := covariantJetSize_smul g 0 (0 : Field r) j x
    simpa using h.le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (covariantJetSize_add g _ _ j x).trans (add_le_add le_rfl ih)

/-- Restrict the highest permitted order of a jet bound. -/
theorem ScaleJetBound.mono {g : SmoothRiemannianMetric I₄ M} {r : ℕ} {A : Field r}
    {x : M} {m n d : ℕ} {w K : ℝ} (h : ScaleJetBound g A x m d w K) (hn : n ≤ m) :
    ScaleJetBound g A x n d w K := fun i hi => h i (hi.trans hn)

/-- Measuring a derivative family of an iterated derivative shifts the initial power. -/
theorem ScaleJetBound.iter {g : SmoothRiemannianMetric I₄ M} {r : ℕ} {A : Field r}
    {x : M} {m j d : ℕ} {w B : ℝ} (h : ScaleJetBound g A x (j + m) d w B) :
    ScaleJetBound g (iterCov g r A j) x m (d + j) w B := by
  intro i hi
  rw [covariantJetSize_iter, Nat.add_assoc]
  exact h (j+i) (Nat.add_le_add_left hi j)

end BryantLaw
