/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialSolutionCongr

/-!
# Locality of the full heat-kernel contract in its positive-gap values

Every field of the actual kernel contract depends only on its values at
`a ≤ s < t ≤ b`. Equal-time evolution is the identity independently of
the density at the diagonal. Derivative and weak-limit congruence use
only the appropriate neighborhoods inside the positive-gap domain.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open scoped ContDiff Topology Manifold

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M

/-- Agreement on the genuine positive-gap kernel domain preserves every
field of the full contract, including both outer endpoints and both
diagonal trace laws. No diagonal density equality is required. -/
theorem IsEvolvingHeatKernel.congr_kernel
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K L : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K)
    (he : EqOn (kernelUncurry L) (kernelUncurry K) (kernelDomain M a b)) :
    IsEvolvingHeatKernel g a b L := by
  have hvalue (s t : ℝ) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M) :
      L x t y s = K x t y s :=
    he (x := ((t, x), (s, y))) ⟨has, hst, htb⟩
  have hevolution (s : ℝ) (has : a ≤ s) (φ : M → ℝ)
      (t : ℝ) (ht : t ∈ Icc s b) (x : M) :
      kernelEvolution g L s φ t x = kernelEvolution g K s φ t x := by
    by_cases hts : t = s
    · simp only [kernelEvolution, ite_eq_left hts]
    · simp only [kernelEvolution, ite_eq_right hts]
      apply integral_congr_ae
      filter_upwards with y
      rw [hvalue s t has (lt_of_le_of_ne ht.1 (Ne.symm hts)) ht.2 x y]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨U, hU, F, hF, hFK⟩ := hK.smooth p hp
    exact ⟨U, hU, F, hF, fun q hq => (hFK hq).trans (he hq.2).symm⟩
  · intro s t has hst htb x y
    rw [hvalue s t has hst htb x y]
    exact hK.positive s t has hst htb x y
  · intro s t has hst htb x y
    have hnear : (fun r => L x r y s) =ᶠ[𝓝[Icc s b] t] (fun r => K x r y s) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)] with r hr hsr
      exact hvalue s r has hsr hr.2 x y
    have hd := (hK.forward s t has hst htb x y).congr_of_eventuallyEq hnear
      (hvalue s t has hst htb x y)
    have hspace : (fun z => L z t y s) = (fun z => K z t y s) :=
      funext (fun z => hvalue s t has hst htb z y)
    simpa only [hspace] using hd
  · intro s t has hst htb x y
    have hnear : (fun r => L x t y r) =ᶠ[𝓝[Icc a t] s] (fun r => K x t y r) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hst)] with r hr hrt
      exact hvalue r t hr.1 hrt htb x y
    have hd := (hK.adjoint s t has hst htb x y).congr_of_eventuallyEq hnear
      (hvalue s t has hst htb x y)
    have hspace : (fun z => L x t z s) = (fun z => K x t z s) :=
      funext (fun z => hvalue s t has hst htb x z)
    simpa only [hspace, hvalue s t has hst htb x y] using hd
  · intro s t has hst htb x φ hφ
    simpa only [hvalue s t has hst htb] using hK.integrableEarlier s t has hst htb x φ hφ
  · intro s t has hst htb y φ hφ
    simpa only [hvalue s t has hst htb] using hK.integrableLater s t has hst htb y φ hφ
  · intro s t has hst htb x
    simpa only [hvalue s t has hst htb] using hK.mass s t has hst htb x
  · intro s r t has hsr hrt htb x y
    simpa only [hvalue s t has (hsr.trans hrt) htb,
      hvalue r t (has.trans hsr.le) hrt htb, hvalue s r has hsr (hrt.le.trans htb)] using
      hK.composition s r t has hsr hrt htb x y
  · intro s hs φ hφ
    apply (isHeatSolution_iff_potential_zero g s b φ _).mpr
    exact ((isHeatSolution_iff_potential_zero g s b φ _).mp
      (hK.solvesContinuousData s hs φ hφ)).congr hs.2.le (hevolution s hs.1 φ)
  · intro s hs φ hφ u hu t ht x
    rw [hevolution s hs.1 φ t ht x]
    exact hK.uniqueContinuousData s hs φ hφ u hu t ht x
  · intro s hs φ hφ
    exact (hK.smoothPositiveTimeData s hs φ hφ).congr
      (fun p hp => hevolution s hs.1 φ p.1 (Ioc_subset_Icc_self hp.1) p.2)
  · intro s hs φ hφ
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin,
      (Metric.tendstoUniformly_iff.mp (hK.uniformInitial s hs φ hφ)) ε hε] with t ht hbound
    intro x
    rw [hevolution s hs.1 φ t (Ioc_subset_Icc_self ht) x]
    exact hbound x
  · intro s hs φ hφ
    exact (hK.smoothInitial s hs φ hφ).congr
      (fun p hp => hevolution s hs.1 φ p.1 hp.1 p.2)
  · intro t ht x φ hφ
    apply (hK.weakEarlier t ht x φ hφ).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    apply integral_congr_ae
    filter_upwards with y
    rw [hvalue s t hs.1 hs.2 ht.2 x y]
  · intro s hs y φ hφ
    apply (hK.weakLater s hs y φ hφ).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply integral_congr_ae
    filter_upwards with x
    rw [hvalue s t hs.1 ht.1 ht.2 x y]

end RicciFlow.Analysis.Heat.Evolving
