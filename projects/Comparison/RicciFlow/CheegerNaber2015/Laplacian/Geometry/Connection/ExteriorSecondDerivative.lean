/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Connection.ExteriorDerivative
import DifferentialGeometry.Geometry.Metric.ExteriorEndomorphismBundle
import DifferentialGeometry.Geometry.Connection.Hessian

/-! The actual iterated exterior-connection product rule. -/
noncomputable section
open Bundle
open scoped BigOperators Bundle Manifold ContDiff Topology
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
private theorem derivative_sum {J : Type*} (cov : CovariantDerivative I F V)
    (s : Finset J) (A : J → ∀ x, V x) {x : M}
    (hA : ∀ j, MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% (A j)) x) :
    cov (fun y => ∑ j ∈ s, A j y) x = ∑ j ∈ s, cov (A j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      change cov (0 : (y : M) → V y) x = 0
      exact cov.isCovariantDerivativeOnUniv.zero
  | @insert j s hj ih =>
      have hsum := MDifferentiableAt.sum_section (s := s) (fun k _ => hA k)
      have he : (fun y => ∑ k ∈ insert j s, A k y) = A j + fun y => ∑ k ∈ s, A k y := by
        funext y
        simp [Finset.sum_insert, hj]
      rw [he, cov.isCovariantDerivativeOnUniv.add (hA j) hsum, ih]
      simp [Finset.sum_insert, hj]

/-- Iterating the actual exterior connection produces the diagonal and ordered cross terms. -/
theorem exteriorPower_iterated_ιMulti
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    (k : ℕ) (Y : Fin k → ∀ x, V x)
    {x : M} (hY : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (Y i)) x)
    (Z : ∀ x, TangentSpace I x)
    (hZ : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% Z) x)
    (X : TangentSpace I x) :
    letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    letI := Bundle.ExteriorPower.totalSpaceTopology F V k
    letI := Bundle.ExteriorPower.fiberBundle F V k
    letI := Bundle.ExteriorPower.vector_bundle F V k
    (cov.exteriorPower k)
      (fun y => (cov.exteriorPower k)
        (fun z => _root_.exteriorPower.ιMulti ℝ k (fun i => Y i z)) y (Z y)) x X =
      (∑ a, _root_.exteriorPower.ιMulti ℝ k
        (Function.update (fun i => Y i x) a (cov (fun y => cov (Y a) y (Z y)) x X))) +
      ∑ a, ∑ b ∈ Finset.univ.erase a, _root_.exteriorPower.ιMulti ℝ k
        (Function.update (Function.update (fun i => Y i x) a (cov (Y a) x (Z x)))
          b (cov (Y b) x X)) := by
  classical
  let : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let := Bundle.ExteriorPower.totalSpaceTopology F V k
  let := Bundle.ExteriorPower.fiberBundle F V k
  let := Bundle.ExteriorPower.vector_bundle F V k
  let := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V k
  let := hcov
  let U : Fin k → Fin k → ∀ y, V y := fun a =>
    Function.update Y a (fun y => cov (Y a) y (Z y))
  have hD (a : Fin k) : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (T% (fun y => cov (Y a) y (Z y))) x :=
    ((hcov.contMDiffAt (m := 1) (hY a) (by norm_num)).mdifferentiableAt
      (by simp)).clm_bundle_apply hZ
  have hU (a b : Fin k) : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% (U a b)) x := by
    by_cases h : b = a
    · subst b
      simpa only [U, Function.update_self] using hD a
    · simpa only [U, Function.update_of_ne h] using (hY b).mdifferentiableAt (by norm_num)
  have hnear : ∀ᶠ y in 𝓝 x, ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% (Y i)) y := by
    apply Filter.eventually_all.mpr
    intro i
    exact ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      ((hY i).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))).mono
        (fun _ hy => hy.mdifferentiableAt (by simp))
  have he : ∀ᶠ y in 𝓝 x, (cov.exteriorPower k)
      (fun z => _root_.exteriorPower.ιMulti ℝ k (fun i => Y i z)) y (Z y) =
      ∑ a, _root_.exteriorPower.ιMulti ℝ k (fun i => U a i y) := by
    filter_upwards [hnear] with y hy
    rw [exteriorPower_ιMulti cov k Y hy]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    funext i
    by_cases hi : i = a <;> simp [U, hi]
  have hW := Bundle.ExteriorPower.contMDiffAt_ιMulti F V k 2 Y hY
  have hDW := (((exteriorPower_contMDiff cov k).contMDiffAt (m := 1) hW
    (by norm_num)).mdifferentiableAt (by simp)).clm_bundle_apply hZ
  have hsum := MDifferentiableAt.sum_section (s := Finset.univ)
    (fun a _ => Bundle.ExteriorPower.mdifferentiableAt_ιMulti F V k (U a) (hU a))
  rw [(cov.exteriorPower k).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hDW hsum Filter.univ_mem he]
  rw [derivative_sum (cov.exteriorPower k) Finset.univ
    (fun a y => _root_.exteriorPower.ιMulti ℝ k (fun i => U a i y))
    (fun a => Bundle.ExteriorPower.mdifferentiableAt_ιMulti F V k (U a) (hU a))]
  simp only [sum_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [exteriorPower_ιMulti cov k (U a) (hU a) X,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  congr 1
  · have huv : (fun i => U a i x) = Function.update (fun i => Y i x) a
        (cov (Y a) x (Z x)) := by
      funext i
      by_cases hi : i = a <;> simp [U, hi]
    simp only [U, Function.update_self, huv, Function.update_idem]
  · apply Finset.sum_congr rfl
    intro b hb
    have hba := (Finset.mem_erase.mp hb).1
    have huv : (fun i => U a i x) = Function.update (fun i => Y i x) a
        (cov (Y a) x (Z x)) := by
      funext i
      by_cases hi : i = a <;> simp [U, hi]
    rw [huv]
    simp only [U, Function.update_of_ne hba]
end CovariantDerivative
