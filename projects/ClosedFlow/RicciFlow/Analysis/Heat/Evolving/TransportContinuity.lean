/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelForwardContinuity
import RicciFlow.Analysis.Heat.Evolving.TransportDistance
import RicciFlow.Geometry.Metric.WassersteinContinuity

/-!
# Closed-slab continuity for a fixed earlier time and one supplied kernel
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Fixed-earlier-time probability continuity includes a singleton time slab. -/
theorem IsEvolvingHeatKernel.continuousOn_forwardKernelProbabilityFamily_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsb : s ≤ b) :
    ContinuousOn (forwardKernelProbabilityFamily g K hK has) (Icc s b ×ˢ univ) := by
  rcases hsb.eq_or_lt with he|he
  · subst b
    have hc : Continuous (fun p : ℝ × M => diracProba p.2) :=
      continuous_diracProba.comp continuous_snd
    apply hc.continuousOn.congr
    intro p hp
    have ht : p.1 = s := le_antisymm hp.1.2 hp.1.1
    change forwardKernelProbabilityFamily g K hK has p = diracProba p.2
    rcases p with ⟨t,x⟩
    dsimp only at ht
    subst t
    exact forwardKernelProbabilityFamily_self hK has le_rfl x
  · exact hK.continuousOn_forwardKernelProbabilityFamily has he

end RicciFlow.Analysis.Heat.Evolving

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Transport to any fixed probability is jointly continuous in the later pole,
including its initial Dirac slice. -/
theorem IsEvolvingHeatKernel.continuousOn_forwardKernelWassersteinOne
    [PreconnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsb : s ≤ b)
    (μ : ProbabilityMeasure M) :
    ContinuousOn (fun p : ℝ × M =>
      (riemannianWassersteinOne (g s) μ (forwardKernelProbabilityFamily g K hK has p)).toReal)
      (Icc s b ×ˢ univ) := by
  have hf := hK.continuousOn_forwardKernelProbabilityFamily_le has hsb
  have hp : ContinuousOn (fun p : ℝ × M => (μ, forwardKernelProbabilityFamily g K hK has p))
      (Icc s b ×ˢ univ) := continuousOn_const.prodMk hf
  exact Continuous.comp_continuousOn
    (g := fun q : ProbabilityMeasure M × ProbabilityMeasure M =>
      (riemannianWassersteinOne (g s) q.1 q.2).toReal)
    (f := fun p : ℝ × M => (μ, forwardKernelProbabilityFamily g K hK has p))
    (continuous_riemannianWassersteinOne_toReal (g s)) hp
end RicciFlow.Analysis.Heat.Evolving

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Actual same-kernel transport distance is continuous in the later pole on its
closed admissible slab, including the initial Dirac slice. -/
theorem IsEvolvingHeatKernel.continuous_conjugateKernelDistance
    {g : ℝ → SmoothRiemannianMetric I M} {kernel : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b kernel) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (x : M) :
    Continuous (fun q : (M × Icc s b) =>
      conjugateKernelDistance g kernel hK has hst htb q.2.2.1 q.2.2.2 x q.1) := by
  have h := hK.continuousOn_forwardKernelWassersteinOne has (hst.trans htb)
    (conjugateKernelProbability g kernel hK has hst htb x)
  have hc : ContinuousOn (fun q : (M × Icc s b) =>
      (riemannianWassersteinOne (g s)
        (conjugateKernelProbability g kernel hK has hst htb x)
        (forwardKernelProbabilityFamily g kernel hK has (q.2.1,q.1))).toReal) univ :=
    h.comp (f := fun q : (M × Icc s b) => (q.2.1,q.1)) (by fun_prop)
      (fun q _ => ⟨q.2.2,mem_univ q.1⟩)
  rw [←continuousOn_univ]
  apply hc.congr
  intro q hq
  have he : forwardKernelProbabilityFamily g kernel hK has (q.2.1,q.1) =
      conjugateKernelProbability g kernel hK has q.2.2.1 q.2.2.2 q.1 :=
    dite_eq_left q.2.2
  exact congrArg (fun ν => (riemannianWassersteinOne (g s)
    (conjugateKernelProbability g kernel hK has hst htb x) ν).toReal) he.symm
end RicciFlow.Analysis.Heat.Evolving
