/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClosedEvolutionContinuity
import RicciFlow.Probability.Kernel.WeakContinuity
import Mathlib.Geometry.Manifold.Metrizable

/-! # Actual weakly continuous Markov transitions through the time diagonal -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual density-or-Dirac probability rows are jointly weakly continuous
on the entire original closed time triangle and in the later spatial pole. -/
theorem IsEvolvingHeatKernel.continuous_closedTransitionProbability
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b) :
    Continuous (fun w : ClosedTimeTriangle a b × M =>
      hK.classicalCore.closedTransitionProbability w.1 w.2) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro φ
  have he (w : ClosedTimeTriangle a b × M) :
      (∫ y, φ y ∂(hK.classicalCore.closedTransitionProbability w.1 w.2 : Measure M)) =
        kernelEvolution g K w.1.val.1.val φ w.1.val.2.val w.2 :=
    hK.classicalCore.integral_closedTransitionMeasure w.1.val.1.property.1 w.1.property
      w.1.val.2.property.2 w.2 φ
  simpa only [he] using hK.continuous_evolution_closed hg φ φ.continuous

/-- The genuine Markov kernel from all closed endpoint pairs and later poles
to the original manifold. Its rows are the actual density-or-Dirac measures. -/
def IsEvolvingHeatKernel.closedTransitionKernel
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b) :
    Kernel (ClosedTimeTriangle a b × M) M := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  exact Kernel.ofContinuousProbability
    (fun w => hK.classicalCore.closedTransitionProbability w.1 w.2)
    (hK.continuous_closedTransitionProbability hg)

/-- The actual Markov kernel has exactly the prescribed original rows. -/
@[simp] theorem IsEvolvingHeatKernel.closedTransitionKernel_apply
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (w : ClosedTimeTriangle a b × M) :
    hK.closedTransitionKernel hg w =
      closedTransitionMeasure g K w.1.val.1.val w.1.val.2.val w.2 := rfl

/-- All rows of the actual closed-time kernel have mass one. -/
instance IsEvolvingHeatKernel.closedTransitionKernel_isMarkov
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b) :
    IsMarkovKernel (hK.closedTransitionKernel hg) :=
  ⟨fun w => hK.classicalCore.closedTransitionMeasure_isProbability w.1.val.1.property.1
    w.1.property w.1.val.2.property.2 w.2⟩

/-- Every actual Borel-set row evaluation is Borel measurable jointly in
both closed endpoint times and the later spatial pole. -/
theorem IsEvolvingHeatKernel.measurable_closedTransitionMeasure
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    {A : Set M} (hA : MeasurableSet A) :
    Measurable (fun w : ClosedTimeTriangle a b × M =>
      closedTransitionMeasure g K w.1.val.1.val w.1.val.2.val w.2 A) :=
  (hK.closedTransitionKernel hg).measurable_coe hA

/-- The actual Markov transition for one ordered endpoint pair. -/
def IsEvolvingHeatKernel.closedTransitionSlice
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (p : ClosedTimeTriangle a b) : Kernel M M :=
  (hK.closedTransitionKernel hg).comap (fun x => (p, x)) (measurable_const.prodMk measurable_id)

/-- Restricting the parameter retains exactly the original probability row. -/
@[simp] theorem IsEvolvingHeatKernel.closedTransitionSlice_apply
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (p : ClosedTimeTriangle a b) (x : M) :
    hK.closedTransitionSlice hg p x =
      closedTransitionMeasure g K p.val.1.val p.val.2.val x := rfl

instance IsEvolvingHeatKernel.closedTransitionSlice_isMarkov
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (p : ClosedTimeTriangle a b) : IsMarkovKernel (hK.closedTransitionSlice hg p) :=
  ⟨fun x => hK.classicalCore.closedTransitionMeasure_isProbability p.val.1.property.1
    p.property p.val.2.property.2 x⟩

end RicciFlow.Analysis.Heat.Evolving
