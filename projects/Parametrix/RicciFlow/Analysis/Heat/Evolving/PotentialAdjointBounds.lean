/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialAdjointTerminalData
import RicciFlow.Analysis.Heat.Evolving.PotentialSolutionBounds
import RicciFlow.Analysis.IntegralKernel.ContinuousKernelAction

/-!
# Exact adjoint duality and supremum-norm estimates

The actual terminal-volume integral satisfies Fubini duality and the exact
exponential bound from the lower bound on Q minus the actual volume rate.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual forward and terminal-volume evolutions satisfy exact duality
for arbitrary signed continuous data, including equal times. -/
theorem IsClassicalPotentialKernelCore.adjoint_evolution_duality
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b s T : ℝ}
    {K : KernelFunction M} (hK : IsClassicalPotentialKernelCore g Q a b K)
    (has : a ≤ s) (hsT : s ≤ T) (hTb : T ≤ b)
    (ψ φ : M → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ) :
    (∫ x, kernelEvolution g K s ψ T x * φ x ∂sliceVolume g T) =
      ∫ y, ψ y * adjointEvolution g K T φ s y ∂sliceVolume g s := by
  by_cases he : s = T
  · subst s
    simp [kernelEvolution, adjointEvolution]
  · have hst : s < T := lt_of_le_of_ne hsT he
    let : SecondCountableTopology M := by
      let := I.secondCountableTopology
      exact ChartedSpace.secondCountable_of_sigmaCompact H M
    let μ := sliceVolume g s
    let ν := sliceVolume g T
    let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
    let : IsFiniteMeasure ν := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g T)
    have h := integral_continuous_kernel_action_swap μ ν φ
      (fun p : M × M => K p.1 T p.2 s) ψ hφ
      ((hK.continuousPoles s T has hst hTb).comp continuous_swap) hψ
    simpa only [kernelEvolution, adjointEvolution, ite_eq_right he, ite_eq_right (Ne.symm he),
      mul_comm] using h

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- A genuine closed-time slice of a finite adjoint solution as a continuous function. -/
def IsPotentialAdjointSolution.continuousMap
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b T : ℝ}
    {φ : M → ℝ} {u : ℝ → M → ℝ} (hu : IsPotentialAdjointSolution g Q a b T φ u)
    (s : ℝ) (hs : s ∈ Icc a T) : C(M, ℝ) :=
  ⟨u s, hu.continuous.comp_continuous (continuous_const.prodMk continuous_id)
    (fun x => ⟨hs, mem_univ x⟩)⟩

variable [I.Boundaryless]

/-- The exact supremum norm bound for any finite classical adjoint solution.
The coefficient lower bound is on Q minus the original volume rate. -/
theorem IsPotentialAdjointSolution.norm_le_exp
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b T : ℝ}
    {φ : C(M, ℝ)} {u : ℝ → M → ℝ} (hu : IsPotentialAdjointSolution g Q a b T φ u)
    (c : ℝ) (hQ : ∀ r ∈ Ioo a T, ∀ x, -c ≤ Q r x - volumeRateWithin g a b r x)
    (s : ℝ) (hs : s ∈ Icc a T) :
    ‖hu.continuousMap s hs‖ ≤ Real.exp (c * (T - s)) * ‖φ‖ := by
  have hh := hu.reverse.norm_le_exp c
    (fun r hr x => hQ (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ x)
    (-s) ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩
  simpa only [IsPotentialHeatSolution.continuousMap, continuousMap, neg_neg,
    show -s - -T = T - s by ring] using! hh

variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]

/-- The original terminal-volume integral as its actual continuous function. -/
def IsEvolvingPotentialKernel.adjointContinuousMap
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : RicciFlow.Analysis.Parabolic.PotentialLocallySmoothOn (I := I) Q a b)
    (T : ℝ) (hT : T ∈ Ioc a b) (φ : C(M, ℝ)) (s : ℝ) (hs : s ∈ Icc a T) : C(M, ℝ) :=
  (hK.adjoint_solution hg hQ T hT φ φ.continuous).continuousMap s hs

/-- The actual terminal-data kernel evolution has the exact exponential
supremum-norm estimate, through both original terminal-problem faces. -/
theorem IsEvolvingPotentialKernel.adjoint_norm_le_exp
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : RicciFlow.Analysis.Parabolic.PotentialLocallySmoothOn (I := I) Q a b)
    (T : ℝ) (hT : T ∈ Ioc a b) (φ : C(M, ℝ)) (c : ℝ)
    (hbound : ∀ r ∈ Ioo a T, ∀ x, -c ≤ Q r x - volumeRateWithin g a b r x)
    (s : ℝ) (hs : s ∈ Icc a T) :
    ‖hK.adjointContinuousMap hg hQ T hT φ s hs‖ ≤ Real.exp (c * (T - s)) * ‖φ‖ :=
  (hK.adjoint_solution hg hQ T hT φ φ.continuous).norm_le_exp c hbound s hs

end RicciFlow.Analysis.Heat.Evolving
