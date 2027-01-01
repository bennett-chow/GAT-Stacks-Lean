/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClosedTransitionKernel
import RicciFlow.Analysis.Heat.Evolving.ClosedEvolutionComposition
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Actual Markov composition through all closed endpoint faces -/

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

/-- At equal time the actual transition is precisely the identity Markov kernel. -/
theorem IsEvolvingHeatKernel.closedTransitionSlice_self
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (t : Icc a b) :
    hK.closedTransitionSlice hg ⟨(t, t), le_rfl⟩ = Kernel.id := by
  apply Kernel.ext
  intro x
  simp only [IsEvolvingHeatKernel.closedTransitionSlice_apply,
    closedTransitionMeasure_self, Kernel.id_apply]

/-- Chapman--Kolmogorov for the genuine closed-time Markov kernels. Both
equal-time faces, and the entire degenerate slab, are included. -/
theorem IsEvolvingHeatKernel.closedTransitionSlice_comp
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (s r t : Icc a b) (hsr : s.val ≤ r.val) (hrt : r.val ≤ t.val) :
    hK.closedTransitionSlice hg ⟨(s, r), hsr⟩ ∘ₖ
        hK.closedTransitionSlice hg ⟨(r, t), hrt⟩ =
      hK.closedTransitionSlice hg ⟨(s, t), hsr.trans hrt⟩ := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  apply Kernel.ext
  intro x
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  have hi : Integrable φ ((hK.closedTransitionSlice hg ⟨(s, r), hsr⟩ ∘ₖ
      hK.closedTransitionSlice hg ⟨(r, t), hrt⟩) x) := φ.integrable _
  rw [Kernel.integral_comp hi]
  simp only [IsEvolvingHeatKernel.closedTransitionSlice_apply,
    hK.classicalCore.integral_closedTransitionMeasure s.property.1 hsr r.property.2,
    hK.classicalCore.integral_closedTransitionMeasure r.property.1 hrt t.property.2,
    hK.classicalCore.integral_closedTransitionMeasure s.property.1
      (hsr.trans hrt) t.property.2]
  exact hK.classicalCore.evolution_comp_closed s.property.1 hsr hrt t.property.2
    φ.continuous x

/-- The original setwise composition formula uses the actual earlier
transition and actual later transition, with genuine nonnegative integration. -/
theorem IsEvolvingHeatKernel.closedTransitionMeasure_comp
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    {s r t : ℝ} (has : a ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (htb : t ≤ b)
    (x : M) {A : Set M} (hA : MeasurableSet A) :
    closedTransitionMeasure g K s t x A =
      ∫⁻ y, closedTransitionMeasure g K s r y A ∂closedTransitionMeasure g K r t x := by
  let s' : Icc a b := ⟨s, has, (hsr.trans hrt).trans htb⟩
  let r' : Icc a b := ⟨r, has.trans hsr, hrt.trans htb⟩
  let t' : Icc a b := ⟨t, (has.trans hsr).trans hrt, htb⟩
  have he := congrArg (fun κ : Kernel M M => κ x A)
    (hK.closedTransitionSlice_comp hg s' r' t' hsr hrt)
  simpa only [Kernel.comp_apply' _ _ _ hA,
    IsEvolvingHeatKernel.closedTransitionSlice_apply] using he.symm

end RicciFlow.Analysis.Heat.Evolving
