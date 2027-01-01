/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.FellerAction

/-! # Actual probability mixtures and joint weak continuity -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ContDiff Topology Manifold ProbabilityTheory ENNReal
open DifferentialGeometry
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual mixture of the original transition rows against any later
Borel probability. Singular input probabilities are included. -/
def IsEvolvingHeatKernel.closedTransitionMixture
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (p : ClosedTimeTriangle a b) (μ : ProbabilityMeasure M) : ProbabilityMeasure M :=
  ⟨hK.closedTransitionSlice hg p ∘ₘ (μ : Measure M), inferInstance⟩

/-- The bundled mixture is the actual composition of the Markov transition
and the supplied probability, with no density requirement on the input. -/
@[simp] theorem IsEvolvingHeatKernel.coe_closedTransitionMixture
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (p : ClosedTimeTriangle a b) (μ : ProbabilityMeasure M) :
    (hK.closedTransitionMixture hg p μ : Measure M) =
      hK.closedTransitionSlice hg p ∘ₘ (μ : Measure M) := rfl

/-- On every Borel set the mixture is exactly the nonnegative integral of
the original density-or-Dirac row evaluations. -/
theorem IsEvolvingHeatKernel.closedTransitionMixture_apply
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (p : ClosedTimeTriangle a b) (μ : ProbabilityMeasure M) {A : Set M}
    (hA : MeasurableSet A) :
    (hK.closedTransitionMixture hg p μ : Measure M) A =
      ∫⁻ x, closedTransitionMeasure g K p.val.1.val p.val.2.val x A ∂(μ : Measure M) := by
  exact Measure.bind_apply hA (hK.closedTransitionSlice hg p).aemeasurable

/-- The actual signed integral against the mixture agrees with the actual
Feller action paired with the input probability. Compactness supplies genuine
Bochner integrability for every continuous test and every probability input. -/
theorem IsEvolvingHeatKernel.integral_closedTransitionMixture
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (p : ClosedTimeTriangle a b) (μ : ProbabilityMeasure M) (φ : C(M, ℝ)) :
    (∫ y, φ y ∂(hK.closedTransitionMixture hg p μ : Measure M)) =
      ∫ x, hK.fellerAction hg p φ x ∂(μ : Measure M) := by
  have hi : Integrable φ ((hK.closedTransitionSlice hg p ∘ₖ
      Kernel.const Unit (μ : Measure M)) ()) :=
    (ContinuousMap.equivBoundedOfCompact M ℝ φ).integrable _
  change (∫ y, φ y ∂(hK.closedTransitionSlice hg p ∘ₘ (μ : Measure M))) = _
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hi]
  rfl

/-- At equal time every input probability is retained exactly. -/
@[simp] theorem IsEvolvingHeatKernel.closedTransitionMixture_self
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (t : Icc a b) (μ : ProbabilityMeasure M) :
    hK.closedTransitionMixture hg ⟨(t, t), le_rfl⟩ μ = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [IsEvolvingHeatKernel.coe_closedTransitionMixture,
    hK.closedTransitionSlice_self hg t, Measure.id_comp]

/-- Mixtures compose in the original later-to-earlier direction through
every ordered intermediate time, including either equal-time face. -/
theorem IsEvolvingHeatKernel.closedTransitionMixture_comp
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (s r t : Icc a b) (hsr : s.val ≤ r.val) (hrt : r.val ≤ t.val)
    (μ : ProbabilityMeasure M) :
    hK.closedTransitionMixture hg ⟨(s, r), hsr⟩
        (hK.closedTransitionMixture hg ⟨(r, t), hrt⟩ μ) =
      hK.closedTransitionMixture hg ⟨(s, t), hsr.trans hrt⟩ μ := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [IsEvolvingHeatKernel.coe_closedTransitionMixture, Measure.comp_assoc,
    hK.closedTransitionSlice_comp hg s r t hsr hrt]

/-- Both endpoint times and an arbitrary input probability may vary jointly
in the weak topology, including the diagonal and both outer time faces. -/
theorem IsEvolvingHeatKernel.continuous_closedTransitionMixture
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b) :
    Continuous (fun p : ClosedTimeTriangle a b × ProbabilityMeasure M =>
      hK.closedTransitionMixture hg p.1 p.2) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro φ
  have hc := ProbabilityMeasure.continuous_integral_continuousMap_joint.comp
    (continuous_snd.prodMk ((hK.continuous_fellerAction hg).comp
      (continuous_fst.prodMk (continuous_const (y := φ)))))
  simpa only [hK.integral_closedTransitionMixture, Function.comp_def] using hc

end RicciFlow.Analysis.Heat.Evolving
