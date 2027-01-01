/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.KernelPotentialRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Closed-band continuity of the squared-test potential moment -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual scaled squared-test potential moment is continuous through
both time endpoints. The test need only be jointly continuous, the anchor
is arbitrary, and even an empty time band is allowed. -/
theorem integral_scaled_sq_kernelPotential_continuousOn_closed_band
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (W : ℝ) (u : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ)) :
    ContinuousOn (fun t => ∫ x, (T - t)⁻¹ * u t x ^ 2 *
      (kernelPotential g K t T p x - ((Module.finrank ℝ E : ℝ) / 2 + W))
      ∂conjugateKernelMeasure g K T p t) (Icc s d) := by
  by_cases hsd : s ≤ d
  · have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
    have hfc : ContinuousOn (fun z : ℝ × M => kernelPotential g K z.1 T p z.2)
        (Icc s d ×ˢ univ) :=
      (kernelPotential_contMDiffOn_earlier hK hTb p).continuousOn.mono
        (fun z hz => ⟨⟨has.trans hz.1.1, hz.1.2.trans_lt hdT⟩, hz.2⟩)
    have hτc : ContinuousOn (fun t => (T - t)⁻¹) (Icc s d) :=
      (continuousOn_const.sub continuousOn_id).inv₀
        (fun t ht => ne_of_gt (sub_pos.mpr (ht.2.trans_lt hdT)))
    have hτjc : ContinuousOn (fun q : ℝ × M => (T - q.1)⁻¹) (Icc s d ×ˢ univ) :=
      hτc.comp continuousOn_fst (fun q hq => hq.1)
    apply hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT))
      hTb p htime
    intro z hz
    exact ((hτjc z hz).mul ((hu z hz).pow 2)).mul
      ((hfc z hz).sub continuousWithinAt_const)
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hsd)]
    exact continuousOn_empty _

end RicciFlow.Bamler.Entropy
