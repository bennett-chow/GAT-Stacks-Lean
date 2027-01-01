/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompactKernel
import RicciFlow.Analysis.Heat.Evolving.KernelJointTransition

/-!
# Canonical backward heat transitions on a closed evolving manifold

These Markov kernels use the scalar heat kernel already constructed from the
smooth metric family. No kernel, transition law or composition identity is
supplied as an additional hypothesis.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set MeasureTheory ProbabilityTheory DifferentialGeometry
open scoped Topology Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The canonical backward transition from `t` to `s`, constructed from the
actual closed evolving heat kernel. -/
def compactHeatTransition (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b) {s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) : Kernel M M :=
  conjugateTransitionKernel g (compactHeatKernel g hab hg)
    (isEvolvingHeatKernel_compactHeatKernel g hab hg) has hst htb

/-- The canonical transition has exactly the heat kernel's conjugate law. -/
@[simp] theorem compactHeatTransition_apply
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b) {s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x : M) :
    compactHeatTransition g hab hg has hst htb x =
      conjugateKernelMeasure g (compactHeatKernel g hab hg) t x s := rfl

instance isMarkovKernel_compactHeatTransition
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b) {s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    IsMarkovKernel (compactHeatTransition g hab hg has hst htb) := by
  unfold compactHeatTransition
  infer_instance

/-- The constructed zero-time transition is exactly the identity kernel. -/
@[simp] theorem compactHeatTransition_self
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b) {t : ℝ}
    (hat : a ≤ t) (htb : t ≤ b) :
    compactHeatTransition g hab hg hat le_rfl htb = Kernel.id :=
  conjugateTransitionKernel_self g _ _ hat htb

/-- The actual canonical transitions satisfy Chapman--Kolmogorov on the
whole closed ordered time domain, including both zero-gap cases. -/
theorem compactHeatTransition_comp
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b) {s r t : ℝ}
    (has : a ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (htb : t ≤ b) :
    compactHeatTransition g hab hg has hsr (hrt.trans htb) ∘ₖ
        compactHeatTransition g hab hg (has.trans hsr) hrt htb =
      compactHeatTransition g hab hg has (hsr.trans hrt) htb :=
  conjugateTransitionKernel_comp g _ _ has hsr hrt htb

/-- Joint measurability of the canonical transitions in both times and
source point, derived from the constructed heat kernel and metric regularity. -/
theorem measurable_compactHeatTransition
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b)
    {Ω : Type*} [MeasurableSpace Ω] {s t : Ω → ℝ} {x : Ω → M}
    (hs : Measurable s) (ht : Measurable t) (hx : Measurable x)
    (hdom : ∀ p, a ≤ s p ∧ s p ≤ t p ∧ t p ≤ b) :
    Measurable (fun p => compactHeatTransition g hab hg
      (hdom p).1 (hdom p).2.1 (hdom p).2.2 (x p)) :=
  (isEvolvingHeatKernel_compactHeatKernel g hab hg).measurable_conjugateKernelMeasure_joint
    hg hs ht hx hdom

end RicciFlow.Analysis.Heat.Evolving
