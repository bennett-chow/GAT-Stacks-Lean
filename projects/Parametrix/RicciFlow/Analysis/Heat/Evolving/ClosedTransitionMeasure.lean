/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCore
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Actual kernel measures on the closed time triangle -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving

/-- The original ordered endpoint pairs in the closed slab. -/
abbrev ClosedTimeTriangle (a b : ℝ) :=
  {p : Icc a b × Icc a b // p.1.val ≤ p.2.val}

instance closedTimeTriangle_compactSpace (a b : ℝ) : CompactSpace (ClosedTimeTriangle a b) := by
  apply isCompact_iff_compactSpace.mp
  exact (isClosed_le (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)).isCompact

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual density against the original earlier volume, with exactly
Dirac mass at equal time. Off-triangle values are irrelevant to the contract. -/
def closedTransitionMeasure (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x : M) : Measure M :=
  if t = s then Measure.dirac x else
    (sliceVolume g s).withDensity (fun y => ENNReal.ofReal (K x t y s))

/-- The diagonal row is exactly the Dirac measure, with no density value required. -/
@[simp] theorem closedTransitionMeasure_self
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) (t : ℝ) (x : M) :
    closedTransitionMeasure g K t t x = Measure.dirac x := by
  simp only [closedTransitionMeasure, ite_true]

/-- Every positive-gap row is the original kernel density against its earlier volume. -/
theorem closedTransitionMeasure_pos
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {s t : ℝ}
    (hst : s < t) (x : M) :
    closedTransitionMeasure g K s t x =
      (sliceVolume g s).withDensity (fun y => ENNReal.ofReal (K x t y s)) := by
  simp only [closedTransitionMeasure, ite_eq_right hst.ne']

/-- Integrating against the actual row is the original kernel evolution,
including its identity at equal time. This equality also applies to arbitrary
scalar tests; integrability is supplied separately when it is needed. -/
theorem IsClassicalHeatKernelCore.integral_closedTransitionMeasure
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K) {s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x : M) (φ : M → ℝ) :
    (∫ y, φ y ∂closedTransitionMeasure g K s t x) = kernelEvolution g K s φ t x := by
  rcases lt_or_eq_of_le hst with hst | heq
  · have hc : Continuous (fun y => K x t y s) :=
      (hK.continuousPoles s t has hst htb).comp (continuous_id.prodMk continuous_const)
    rw [closedTransitionMeasure_pos g K hst x,
      integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal (by simp)]
    simp only [ENNReal.toReal_ofReal (hK.nonnegative s t has hst htb x _), smul_eq_mul,
      kernelEvolution, ite_eq_right hst.ne']
  · subst t
    simp only [closedTransitionMeasure_self, integral_dirac, kernelEvolution_self]

/-- The actual row is a probability at every ordered pair, including both
outer time faces and all equal-time pairs, even on a degenerate slab. -/
theorem IsClassicalHeatKernelCore.closedTransitionMeasure_isProbability
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K) {s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x : M) :
    IsProbabilityMeasure (closedTransitionMeasure g K s t x) := by
  rcases lt_or_eq_of_le hst with hst | heq
  · let : IsFiniteMeasure (sliceVolume g s) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
    have hi : Integrable (fun y => K x t y s) (sliceVolume g s) := by
      simpa only [mul_one] using hK.integrableEarlier s t has hst htb x (fun _ => 1)
        continuous_const
    let : IsFiniteMeasure (closedTransitionMeasure g K s t x) := by
      rw [closedTransitionMeasure_pos g K hst x]
      exact isFiniteMeasure_withDensity_ofReal hi.2
    apply isProbabilityMeasure_iff_real.mpr
    have he := hK.integral_closedTransitionMeasure has hst.le htb x (fun _ => 1)
    simpa only [integral_const, smul_eq_mul, mul_one, kernelEvolution,
      ite_eq_right hst.ne', hK.mass s t has hst htb x] using he
  · subst t
    rw [closedTransitionMeasure_self]
    infer_instance

/-- The actual probability-valued row on the whole closed time triangle. -/
def IsClassicalHeatKernelCore.closedTransitionProbability
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K) (p : ClosedTimeTriangle a b) (x : M) :
    ProbabilityMeasure M :=
  ⟨closedTransitionMeasure g K p.val.1.val p.val.2.val x,
    hK.closedTransitionMeasure_isProbability p.val.1.property.1 p.property p.val.2.property.2 x⟩

/-- Bundling retains exactly the original density-or-Dirac measure. -/
@[simp] theorem IsClassicalHeatKernelCore.coe_closedTransitionProbability
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K) (p : ClosedTimeTriangle a b) (x : M) :
    (hK.closedTransitionProbability p x : Measure M) =
      closedTransitionMeasure g K p.val.1.val p.val.2.val x := rfl

end RicciFlow.Analysis.Heat.Evolving
