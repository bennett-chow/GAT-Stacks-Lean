/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialSolutionBounds
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelCore

/-! # Exact comparison and norm bounds for the actual potential kernel evolution -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open scoped Topology ContDiff Manifold
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual kernel evolution preserves nonnegative input at all closed
valid times, directly from its genuine nonnegative density and integral. -/
theorem IsClassicalPotentialKernelCore.evolution_nonneg
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsClassicalPotentialKernelCore g Q a b K)
    {s t : ℝ} (has : a ≤ s) (ht : t ∈ Icc s b) {φ : M → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (x : M) : 0 ≤ kernelEvolution g K s φ t x := by
  by_cases hts : t = s
  · simpa only [hts, kernelEvolution_self] using hφ x
  · rw [kernelEvolution, ite_eq_right hts]
    exact integral_nonneg (fun y => mul_nonneg
      (hK.nonnegative s t has (lt_of_le_of_ne ht.1 (Ne.symm hts)) ht.2 x y) (hφ y))

/-- The actual finite-time evolution as a continuous function, including its
identity at the initial time. This does not replace its density or measure. -/
def IsClassicalPotentialKernelCore.evolutionContinuousMap
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsClassicalPotentialKernelCore g Q a b K)
    (s : ℝ) (hs : s ∈ Ico a b) (φ : C(M, ℝ)) (t : ℝ) (ht : t ∈ Icc s b) : C(M, ℝ) :=
  (hK.solvesContinuousData s hs φ φ.continuous).continuousMap t ht

variable [I.Boundaryless]

/-- Every actual potential kernel evolution has the sharp exponential
supremum norm bound dictated by the original lower potential bound. -/
theorem IsClassicalPotentialKernelCore.evolution_norm_le_exp
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsClassicalPotentialKernelCore g Q a b K)
    (s : ℝ) (hs : s ∈ Ico a b) (φ : C(M, ℝ)) (c : ℝ)
    (hQ : ∀ r ∈ Ioo s b, ∀ x, -c ≤ Q r x) (t : ℝ) (ht : t ∈ Icc s b) :
    ‖hK.evolutionContinuousMap s hs φ t ht‖ ≤ Real.exp (c * (t - s)) * ‖φ‖ :=
  (hK.solvesContinuousData s hs φ φ.continuous).norm_le_exp c hQ t ht

/-- Nonnegative lower input bounds propagate with the exact exponential
upper-potential barrier, through the actual original final time. -/
theorem IsClassicalPotentialKernelCore.exp_lower_bound
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsClassicalPotentialKernelCore g Q a b K)
    (s : ℝ) (hs : s ∈ Ico a b) (φ : M → ℝ) (hφ : Continuous φ)
    (hQ : ContinuousOn (Function.uncurry Q) (Icc s b ×ˢ univ))
    (C m : ℝ) (hm : 0 ≤ m) (hupper : ∀ r ∈ Ioo s b, ∀ x, Q r x ≤ C)
    (hinit : ∀ x, m ≤ φ x) (t : ℝ) (ht : t ∈ Icc s b) (x : M) :
    m * Real.exp (-C * (t - s)) ≤ kernelEvolution g K s φ t x :=
  (hK.solvesContinuousData s hs φ hφ).exp_lower_barrier_le hQ C m hm hupper hinit t ht x

end RicciFlow.Analysis.Heat.Evolving
