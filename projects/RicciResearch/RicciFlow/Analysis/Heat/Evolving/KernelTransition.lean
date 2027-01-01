/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure
import RicciFlow.Analysis.Heat.Evolving.KernelEvolutionComposition
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Markov transition kernels from the evolving scalar heat kernel

The transition from a later point to an earlier slice is exactly the
conjugate measure of the given heat kernel. Spatial measurability, mass one,
the diagonal identity and Chapman--Kolmogorov are proved for these measures.
Heat-kernel existence remains in its independent construction module.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open scoped Topology Manifold ContDiff
open DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual conjugate measures depend measurably on the source point,
including the Dirac measure at equal times. -/
theorem IsEvolvingHeatKernel.measurable_conjugateKernelMeasure
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    Measurable (fun x => conjugateKernelMeasure g K t x s) := by
  rcases hst.eq_or_lt with he | hlt
  · subst t
    have hm : Measurable (fun x : M => (Kernel.id : Kernel M M) x) := Kernel.id.measurable
    simpa only [conjugateKernelMeasure_self, Kernel.id_apply] using hm
  · let : SecondCountableTopology H := I.secondCountableTopology
    let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    simp only [conjugateKernelMeasure_of_lt g K hlt]
    let : IsFiniteMeasure (sliceVolume g s) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
    exact measurable_withDensity
      (hK.smooth.contMDiff_spatial has hlt htb).continuous.measurable.ennreal_ofReal

/-- The backward Markov transition from time `t` to time `s`, using exactly
`K(x,t;y,s) dmu_s(y)` at positive gap and Dirac at equal times. -/
def conjugateTransitionKernel (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) {a b s t : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) : Kernel M M where
  toFun x := conjugateKernelMeasure g K t x s
  measurable' := hK.measurable_conjugateKernelMeasure has hst htb

/-- The transition kernel retains the actual conjugate measure without
changing its normalization or its underlying Borel space. -/
@[simp] theorem conjugateTransitionKernel_apply
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (x : M) : conjugateTransitionKernel g K hK has hst htb x =
      conjugateKernelMeasure g K t x s := rfl

instance isMarkovKernel_conjugateTransitionKernel
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    IsMarkovKernel (conjugateTransitionKernel g K hK has hst htb) :=
  ⟨fun x => hK.isProbabilityMeasure_conjugate has hst htb x⟩

/-- At zero elapsed time the transition is the identity Markov kernel. -/
@[simp] theorem conjugateTransitionKernel_self
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {a b t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t) (htb : t ≤ b) :
    conjugateTransitionKernel g K hK hat le_rfl htb = Kernel.id := by
  ext x : 1
  rw [conjugateTransitionKernel_apply, conjugateKernelMeasure_self, Kernel.id_apply]

/-- Chapman--Kolmogorov for the actual backward heat transitions, with
`a <= s <= r <= t <= b`. Kernel composition first moves from `t` to `r`,
then from `r` to `s`. No strict-gap assumption is needed. -/
theorem conjugateTransitionKernel_comp
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {a b s r t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsr : s ≤ r)
    (hrt : r ≤ t) (htb : t ≤ b) :
    (conjugateTransitionKernel g K hK has hsr (hrt.trans htb)) ∘ₖ
        (conjugateTransitionKernel g K hK (has.trans hsr) hrt htb) =
      conjugateTransitionKernel g K hK has (hsr.trans hrt) htb := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  ext x : 1
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  rw [ProbabilityTheory.Kernel.integral_comp (φ.integrable _)]
  simp only [conjugateTransitionKernel_apply]
  simp_rw [← hK.kernelEvolution_eq_integral has hsr (hrt.trans htb) _ φ]
  rw [← hK.kernelEvolution_eq_integral (has.trans hsr) hrt htb x,
    ← hK.kernelEvolution_eq_integral has (hsr.trans hrt) htb x]
  exact hK.kernelEvolution_comp has hsr hrt htb φ φ.continuous x

/-- For fixed ordered times the conjugate probabilities depend continuously
on the source point in the topology of weak convergence. -/
theorem IsEvolvingHeatKernel.continuous_conjugateKernelProbability
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    Continuous (conjugateKernelProbability g K hK has hst htb) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro φ
  simp_rw [coe_conjugateKernelProbability, ← hK.kernelEvolution_eq_integral has hst htb]
  exact hK.continuous_kernelEvolution has hst htb φ φ.continuous

end RicciFlow.Analysis.Heat.Evolving
