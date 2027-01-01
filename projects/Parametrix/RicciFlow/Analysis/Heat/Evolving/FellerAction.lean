/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClosedTransitionComposition
import RicciFlow.MeasureTheory.Integral.ProbabilityContinuousMap

/-! # The actual strongly continuous Feller action -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ContDiff Topology Manifold ProbabilityTheory
open DifferentialGeometry
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual closed-time transition acts on continuous signed scalar data. -/
def IsEvolvingHeatKernel.fellerAction
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (p : ClosedTimeTriangle a b) (φ : C(M, ℝ)) : C(M, ℝ) :=
  ⟨fun x => ∫ y, φ y ∂closedTransitionMeasure g K p.val.1.val p.val.2.val x, by
    have hc := (ProbabilityMeasure.continuous_integral_continuousMap φ).comp
      ((hK.continuous_closedTransitionProbability hg).comp
        ((continuous_const (y := p)).prodMk continuous_id))
    exact hc⟩

/-- The Feller action is exactly integration against the original probability row. -/
@[simp] theorem IsEvolvingHeatKernel.fellerAction_apply
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (p : ClosedTimeTriangle a b) (φ : C(M, ℝ)) (x : M) :
    hK.fellerAction hg p φ x =
      ∫ y, φ y ∂closedTransitionMeasure g K p.val.1.val p.val.2.val x := rfl

/-- Joint strong continuity permits both endpoint times and the continuous
input to vary, including all equal-time and outer endpoint faces. -/
theorem IsEvolvingHeatKernel.continuous_fellerAction
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b) :
    Continuous (fun p : ClosedTimeTriangle a b × C(M, ℝ) => hK.fellerAction hg p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ProbabilityMeasure.continuous_integral_continuousMap_joint.comp
    (((hK.continuous_closedTransitionProbability hg).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst))

/-- Equal-time evolution is exactly the identity on continuous data. -/
@[simp] theorem IsEvolvingHeatKernel.fellerAction_self
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (t : Icc a b) (φ : C(M, ℝ)) :
    hK.fellerAction hg ⟨(t, t), le_rfl⟩ φ = φ := by
  ext x
  simp only [IsEvolvingHeatKernel.fellerAction_apply, closedTransitionMeasure_self,
    integral_dirac]

/-- The actual zero-potential action preserves the constant function one. -/
@[simp] theorem IsEvolvingHeatKernel.fellerAction_one
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (p : ClosedTimeTriangle a b) : hK.fellerAction hg p 1 = 1 := by
  ext x
  let : IsProbabilityMeasure (closedTransitionMeasure g K p.val.1.val p.val.2.val x) :=
    hK.classicalCore.closedTransitionMeasure_isProbability p.val.1.property.1
      p.property p.val.2.property.2 x
  simp only [IsEvolvingHeatKernel.fellerAction_apply, ContinuousMap.one_apply,
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- Nonnegative continuous data evolve to nonnegative continuous data. -/
theorem IsEvolvingHeatKernel.fellerAction_nonneg
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (p : ClosedTimeTriangle a b) {φ : C(M, ℝ)} (hφ : 0 ≤ φ) :
    0 ≤ hK.fellerAction hg p φ := by
  intro x
  exact integral_nonneg (fun y => hφ y)

/-- The actual transition is a contraction in the supremum norm. -/
theorem IsEvolvingHeatKernel.norm_fellerAction_le
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (p : ClosedTimeTriangle a b) (φ : C(M, ℝ)) : ‖hK.fellerAction hg p φ‖ ≤ ‖φ‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  let : IsProbabilityMeasure (closedTransitionMeasure g K p.val.1.val p.val.2.val x) :=
    hK.classicalCore.closedTransitionMeasure_isProbability p.val.1.property.1
      p.property p.val.2.property.2 x
  exact (ContinuousMap.equivBoundedOfCompact M ℝ φ).norm_integral_le_norm _

end RicciFlow.Analysis.Heat.Evolving
