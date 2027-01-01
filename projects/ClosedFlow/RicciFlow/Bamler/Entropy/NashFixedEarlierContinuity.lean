/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.Nash
import RicciFlow.Analysis.Heat.Evolving.KernelUniqueness
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Original entropy continuity at a terminal kernel face

The earlier time and its Riemannian volume are fixed. Thus no joint metric
smoothness or extension beyond the supplied heat-kernel slab is required.
This is an endpoint-continuity ingredient, not the local Bamler I bridge.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- With the original earlier time fixed, pointed Nash entropy is continuous
in the later pole time through the actual outer terminal face. Only the
supplied positive-gap kernel slab is used. -/
theorem pointedNashEntropy_continuousOn_fixed_earlier_time
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s c : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsc : s < c) (p : M) :
    ContinuousOn (fun t => pointedNashEntropy g K s t p) (Icc c b) := by
  let : CompactSpace (Icc c b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let : IsFiniteMeasure (sliceVolume g s) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  have hk : Continuous (fun q : (Icc c b) × M => K p q.1 q.2 s) :=
    hK.smooth.continuousOn.comp_continuous
      (f := fun q : (Icc c b) × M => (((q.1 : ℝ), p), (s, q.2)))
      (by fun_prop) (fun q => ⟨has, hsc.trans_le q.1.property.1, q.1.property.2⟩)
  have hp (q : (Icc c b) × M) : 0 < K p q.1 q.2 s :=
    hK.positive s q.1 has (hsc.trans_le q.1.property.1) q.1.property.2 p q.2
  have hi : Continuous (fun t : Icc c b =>
      ∫ y, K p t y s * Real.log (K p t y s) ∂sliceVolume g s) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := sliceVolume g s)
        (hk.mul (hk.log (fun q => (hp q).ne'))) isCompact_univ
  have hl : Continuous (fun t : Icc c b => Real.log (4 * Real.pi * ((t : ℝ) - s))) := by
    apply (show Continuous (fun t : Icc c b => 4 * Real.pi * ((t : ℝ) - s)) from
      by fun_prop).log
    intro t
    exact (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (sub_pos.mpr (hsc.trans_le t.property.1))).ne'
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (hi.neg.sub (continuous_const.mul hl)).sub continuous_const

end RicciFlow.Bamler.Entropy
