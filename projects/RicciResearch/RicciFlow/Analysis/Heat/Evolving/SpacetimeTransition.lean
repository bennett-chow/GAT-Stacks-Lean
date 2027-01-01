/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelJointTransition
import RicciFlow.Probability.Time.BackwardClock
import RicciFlow.Probability.MarkovProcess.Kernel.KernelSemigroup
import Mathlib.Probability.Kernel.Composition.Prod
/-!
# The actual backward heat semigroup on spacetime

Adding the stopped backward clock to the state turns the evolving heat
transitions into a jointly measurable conservative Markov semigroup.
Its transition law is exactly the actual conjugate heat probability,
with a deterministic time coordinate; after the initial slice it is frozen.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open scoped Topology Manifold ContDiff NNReal ENNReal
open RicciFlow.Probability
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}

private def spatialKernel (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) : Kernel (ℝ≥0 × (Icc a b × M)) M where
  toFun p := conjugateKernelMeasure g K p.2.1 p.2.2 (backwardClock p.1 p.2.1)
  measurable' := hK.measurable_conjugateKernelMeasure_joint hg
    (measurable_subtype_coe.comp (continuous_backwardClock.measurable.comp
      (measurable_fst.prodMk measurable_snd.fst)))
    (measurable_subtype_coe.comp measurable_snd.fst) measurable_snd.snd
    (fun p => ⟨(backwardClock p.1 p.2.1).property.1,
      backwardClock_le p.1 p.2.1, p.2.1.property.2⟩)

private instance spatialKernel_markov (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) : IsMarkovKernel (spatialKernel hK hg) :=
  ⟨fun p => hK.isProbabilityMeasure_conjugate (backwardClock p.1 p.2.1).property.1
    (backwardClock_le p.1 p.2.1) p.2.1.property.2 p.2.2⟩

private def jointKernel (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) :
    Kernel (ℝ≥0 × (Icc a b × M)) (Icc a b × M) :=
  Kernel.deterministic (fun p => backwardClock p.1 p.2.1)
    (continuous_backwardClock.measurable.comp
      (measurable_fst.prodMk measurable_snd.fst)) ×ₖ spatialKernel hK hg

private instance jointKernel_markov (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) : IsMarkovKernel (jointKernel hK hg) := by
  dsimp only [jointKernel]
  infer_instance

/-- The spacetime heat transition over a nonnegative elapsed time. -/
def backwardHeatTransition (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (h : ℝ≥0) : Kernel (Icc a b × M) (Icc a b × M) :=
  (jointKernel hK hg).comap (Prod.mk h) measurable_prodMk_left

/-- The actual spacetime transition has total mass one. -/
instance backwardHeatTransition_markov (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (h : ℝ≥0) :
    IsMarkovKernel (backwardHeatTransition hK hg h) := by
  dsimp only [backwardHeatTransition]
  infer_instance

/-- The transition is the actual conjugate heat measure with the stopped
clock attached as its time coordinate. -/
theorem backwardHeatTransition_apply (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (h : ℝ≥0) (z : Icc a b × M) :
    backwardHeatTransition hK hg h z =
      (conjugateKernelMeasure g K z.1 z.2 (backwardClock h z.1)).map
        (Prod.mk (backwardClock h z.1)) := by
  rw [backwardHeatTransition, Kernel.comap_apply, jointKernel, Kernel.prod_apply,
    Kernel.deterministic_apply, Measure.dirac_prod]
  rfl

/-- Joint measurability in elapsed time and the starting spacetime point. -/
theorem measurable_backwardHeatTransition (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) :
    Measurable (fun p : ℝ≥0 × (Icc a b × M) => backwardHeatTransition hK hg p.1 p.2) :=
  (jointKernel hK hg).measurable

/-- At zero elapsed time the spacetime transition is the identity. -/
theorem backwardHeatTransition_zero (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) :
    backwardHeatTransition hK hg 0 = Kernel.id := by
  ext z : 1
  rw [backwardHeatTransition_apply, backwardClock_zero,
    conjugateKernelMeasure_self, Measure.map_dirac' measurable_prodMk_left, Kernel.id_apply]

/-- Integration against the spacetime transition reduces to the actual
conjugate heat probability on its earlier slice. -/
theorem lintegral_backwardHeatTransition (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (h : ℝ≥0) (z : Icc a b × M)
    {f : Icc a b × M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, f w ∂backwardHeatTransition hK hg h z) =
      ∫⁻ y, f (backwardClock h z.1, y)
        ∂conjugateKernelMeasure g K z.1 z.2 (backwardClock h z.1) := by
  rw [backwardHeatTransition_apply, lintegral_map hf measurable_prodMk_left]

/-- The spacetime transitions satisfy Chapman--Kolmogorov for all
nonnegative elapsed times, including steps past the initial slice. -/
theorem backwardHeatTransition_comp (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (h k : ℝ≥0) :
    (backwardHeatTransition hK hg k) ∘ₖ (backwardHeatTransition hK hg h) =
      backwardHeatTransition hK hg (h + k) := by
  ext z : 1
  apply Measure.ext_of_lintegral
  intro f hf
  have hi : Measurable (fun w => ∫⁻ v, f v ∂backwardHeatTransition hK hg k w) :=
    hf.lintegral_kernel
  rw [Kernel.lintegral_comp _ _ _ hf, lintegral_backwardHeatTransition hK hg h z hi,
    lintegral_backwardHeatTransition hK hg (h + k) z hf]
  simp_rw [lintegral_backwardHeatTransition hK hg k _ hf, backwardClock_add]
  let c := backwardClock h z.1
  let d := backwardClock k c
  have hc := conjugateTransitionKernel_comp g K hK d.property.1
    (backwardClock_le k c) (backwardClock_le h z.1) z.1.property.2
  have hli := congrArg (fun κ : Kernel M M => ∫⁻ y, f (d, y) ∂κ z.2) hc
  rw [Kernel.lintegral_comp _ _ _ (show Measurable (fun y => f (d, y)) from
    hf.comp measurable_prodMk_left)] at hli
  simpa only [conjugateTransitionKernel_apply] using hli

/-- The conservative semigroup constructed from the actual evolving heat
transitions and the deterministic stopped clock. -/
def backwardHeatSemigroup (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) :
    MarkovProcess.SubMarkovKernelSemigroup (Icc a b × M) where
  kernel := backwardHeatTransition hK hg
  measurable_kernel := measurable_backwardHeatTransition hK hg
  kernel_zero := backwardHeatTransition_zero hK hg
  kernel_add h k := (backwardHeatTransition_comp hK hg h k).symm
  isSubMarkovKernel _ := MarkovProcess.IsSubMarkovKernel.of_isMarkovKernel _

/-- The constructed spacetime heat semigroup never loses mass. -/
theorem backwardHeatSemigroup_isConservative (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) :
    (backwardHeatSemigroup hK hg).IsConservative := by
  intro h z
  change backwardHeatTransition hK hg h z univ = 1
  exact measure_univ

/-- For a fixed source spacetime point, every continuous spatial test has
a continuous expectation along the stopped backward clock, including zero
elapsed time and the initial slice. -/
theorem continuous_backwardHeat_spatial_expectation
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (z : Icc a b × M) (φ : M → ℝ) (hφ : Continuous φ) :
    Continuous (fun h : ℝ≥0 => ∫ y, φ y
      ∂conjugateKernelMeasure g K z.1 z.2 (backwardClock h z.1)) := by
  by_cases he : a = (z.1 : ℝ)
  · have hc (h : ℝ≥0) : backwardClock h z.1 = z.1 := by
      apply Subtype.ext
      rw [backwardClock_coe]
      exact (congrArg (fun q : ℝ => max q ((z.1 : ℝ) - h)) he).trans
        (max_eq_left (sub_le_self _ h.coe_nonneg))
    simp only [hc, conjugateKernelMeasure_self]
    exact continuous_const
  · have ht : a < (z.1 : ℝ) := lt_of_le_of_ne z.1.property.1 he
    exact (hK.continuousOn_conjugate_integral hg ht z.1.property.2 z.2 φ hφ).comp_continuous
      (continuous_subtype_val.comp (continuous_backwardClock.comp
        (continuous_id.prodMk continuous_const)))
      (fun h => ⟨(backwardClock h z.1).property.1, backwardClock_le h z.1⟩)

end RicciFlow.Analysis.Heat.Evolving
