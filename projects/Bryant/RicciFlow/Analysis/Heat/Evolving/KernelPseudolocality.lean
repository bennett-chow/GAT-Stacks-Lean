/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.Kernel
import RicciFlow.Analysis.Heat.Evolving.KernelAnalyticOutputs
import RicciFlow.Analysis.Heat.Evolving.KernelAnalyticModelTransport

/-!
# The original closed kernel producer for Pseudolocality

The exact original general normed-model contracts are conclusions. One full
kernel carries all seven analytic fields, and uniqueness uses precisely the
original positive-time-gap domain. The actual original metric, evolving
measure and canonical exponential remain unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open RicciFlow.Geometry.Metric
open scoped ContDiff Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- An already supplied full kernel has all seven original analytic laws
in any finite-dimensional normed model. No connectedness or nonemptiness
is added; the result also covers the empty-manifold case. -/
theorem analyticOutputs_of_full_kernel
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b) : ClosedAnalyticOutputs g K a b := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by simp [F]
  let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F hdim).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let : J.Boundaryless := boundaryless_modelChange e
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
  let G : ℝ → SmoothRiemannianMetric J M := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hG : MetricFamilyLocallySmoothOn G a b := modelChangeMetric_locallySmooth e hab hg
  have hKG : IsEvolvingHeatKernel G a b K :=
    hK.identity_model_pullback hab hg Φ.symm (fun _ => rfl)
  have hA := analyticOutputs_of_innerProduct hKG hG
  have hback := hA.identity_model_pullback hab hG Φ (fun _ => rfl) hdim.symm
  have heq : (fun r => Diffeomorph.pullbackMetricCross (G r) Φ) = g := by
    funext r
    exact modelChangeMetric_pullback e (g r)
  rwa [heq] at hback

variable [ConnectedSpace M]

omit [ConnectedSpace M] in
/-- The exact original closed analysis endpoint follows from the stronger
analytic theorem for an already supplied full kernel. -/
theorem closed_kernel_analytic_outputs (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) :
    closedKernelAnalysisStatement g a b := by
  intro hab hg K hK
  exact analyticOutputs_of_full_kernel hK hab hg

/-- The original shared producer: one constructed full kernel, all seven
original analytic outputs for that same kernel, and exact-domain uniqueness. -/
theorem exists_unique_closed_kernel_for_pseudolocality
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) :
    closedKernelForPseudolocalityStatement g a b := by
  intro hab hg
  obtain ⟨K, hK, hu⟩ := exists_unique_evolving_heat_kernel a b hab g hg
  exact ⟨K, hK, closed_kernel_analytic_outputs g a b hab hg K hK, hu⟩

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
