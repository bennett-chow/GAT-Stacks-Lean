/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HeatSolutionCongr

/-! # Locality of the full heat-kernel contract in its density

Only equality on the genuine positive-gap kernel domain is used. In
particular, no equality is asserted for meaningless off-domain values.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Physical-domain equality of two densities gives equality of their
actual evolutions, including the common equal-time initial value. -/
theorem kernelEvolution_congr_kernel (g : ℝ → SmoothRiemannianMetric I M)
    {K L : KernelFunction M} {a b s t : ℝ}
    (he : EqOn (kernelUncurry L) (kernelUncurry K) (kernelDomain M a b))
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (φ : M → ℝ) (x : M) :
    kernelEvolution g L s φ t x = kernelEvolution g K s φ t x := by
  classical
  by_cases hts : t = s
  · subst t
    rw [kernelEvolution_self, kernelEvolution_self]
  have hst' : s < t := lt_of_le_of_ne hst (Ne.symm hts)
  simp only [kernelEvolution, ite_eq_right hts]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => congrArg (fun q => q * φ y)
    (he (x := ((t, x), (s, y))) ⟨has, hst', htb⟩))

/-- Every original kernel field is unchanged by modifying the density
outside its physical domain. Endpoint derivatives are transferred by
equality of the appropriate one-sided germs, not by off-domain equality. -/
theorem IsEvolvingHeatKernel.congr_kernel
    {g : ℝ → SmoothRiemannianMetric I M} {K L : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (he : EqOn (kernelUncurry L) (kernelUncurry K) (kernelDomain M a b)) :
    IsEvolvingHeatKernel g a b L := by
  have hp {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M) :
      L x t y s = K x t y s := he (x := ((t, x), (s, y))) ⟨has, hst, htb⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨U, hU, F, hF, hFK⟩ := hK.smooth z hz
    exact ⟨U, hU, F, hF, fun w hw => (hFK hw).trans (he hw.2).symm⟩
  · intro s t has hst htb x y
    rw [hp has hst htb x y]
    exact hK.positive s t has hst htb x y
  · intro s t has hst htb x y
    have hevent : (fun r => L x r y s) =ᶠ[𝓝[Icc s b] t] (fun r => K x r y s) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)] with r hr hsr
      exact hp has hsr hr.2 x y
    have hd := (hK.forward s t has hst htb x y).congr_of_eventuallyEq hevent
      (hp has hst htb x y)
    have hslices : (fun z => L z t y s) = (fun z => K z t y s) :=
      funext (fun z => hp has hst htb z y)
    rw [hslices]
    exact hd
  · intro s t has hst htb x y
    have hevent : (fun r => L x t y r) =ᶠ[𝓝[Icc a t] s] (fun r => K x t y r) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hst)] with r hr hrt
      exact hp hr.1 hrt htb x y
    have hd := (hK.adjoint s t has hst htb x y).congr_of_eventuallyEq hevent
      (hp has hst htb x y)
    have hslices : (fun z => L x t z s) = (fun z => K x t z s) :=
      funext (fun z => hp has hst htb x z)
    rw [hslices, hp has hst htb x y]
    exact hd
  · intro s t has hst htb x φ hφ
    simpa only [hp has hst htb] using hK.integrableEarlier s t has hst htb x φ hφ
  · intro s t has hst htb y φ hφ
    simpa only [hp has hst htb] using hK.integrableLater s t has hst htb y φ hφ
  · intro s t has hst htb x
    simpa only [hp has hst htb] using hK.mass s t has hst htb x
  · intro s r t has hsr hrt htb x y
    simpa only [hp has (hsr.trans hrt) htb, hp (has.trans hsr.le) hrt htb,
      hp has hsr (hrt.le.trans htb)] using hK.composition s r t has hsr hrt htb x y
  · intro s hs φ hφ
    exact (hK.solvesContinuousData s hs φ hφ).congr hs.2.le (fun t ht x =>
      kernelEvolution_congr_kernel g he hs.1 ht.1 ht.2 φ x)
  · intro s hs φ hφ u hu t ht x
    rw [kernelEvolution_congr_kernel g he hs.1 ht.1 ht.2 φ x]
    exact hK.uniqueContinuousData s hs φ hφ u hu t ht x
  · intro s hs φ hφ
    exact (hK.smoothPositiveTimeData s hs φ hφ).congr (fun z hz =>
      kernelEvolution_congr_kernel g he hs.1 hz.1.1.le hz.1.2 φ z.2)
  · intro s hs φ hφ
    have hevent : (fun t => kernelEvolution g L s φ t) =ᶠ[𝓝[Ioc s b] s]
        (fun t => kernelEvolution g K s φ t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact funext (kernelEvolution_congr_kernel g he hs.1 ht.1.le ht.2 φ)
    exact (tendstoUniformly_congr hevent).mpr (hK.uniformInitial s hs φ hφ)
  · intro s hs φ hφ
    exact (hK.smoothInitial s hs φ hφ).congr (fun z hz =>
      kernelEvolution_congr_kernel g he hs.1 hz.1.1 hz.1.2 φ z.2)
  · intro t ht x φ hφ
    apply (hK.weakEarlier t ht x φ hφ).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [hp hs.1 hs.2 ht.2]
  · intro s hs y φ hφ
    apply (hK.weakLater s hs y φ hφ).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [hp hs.1 ht.1 ht.2]

end RicciFlow.Analysis.Heat.Evolving
