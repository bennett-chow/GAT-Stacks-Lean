/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.CrossPotentialEvolution
import RicciFlow.Bamler.Entropy.PointedHarnack
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # A terminal bound for the actual cross-pole potential mean

Perelman's differential Harnack inequality gives a lower bound for the
derivative of the scaled cross-potential expectation. Weak continuity of the
actual conjugate measure supplies its Dirac terminal value. This is the
expectation estimate used before Markov selection of an intermediate
transport slice; no comparison of microscopic and macroscopic kernels is
assumed.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual macroscopic potential averaged against a microscopic pole
has an explicit upper bound from its value at that pole. Both use the SAME
supplied kernel and ordinary conjugate probability, including the Dirac
terminal endpoint of the smaller pole. -/
theorem integral_scaled_cross_potential_le_terminal
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b v T U : ℝ} (hflow : Ioo a U ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hav : a ≤ v) (hvT : v < T) (hTU : T < U) (hUb : U ≤ b) (p q : M) :
    (U - v) * (∫ x, kernelPotential S.base.metric K v U q x
      ∂conjugateKernelMeasure S.base.metric K T p v) ≤
      (U - T) * kernelPotential S.base.metric K T U q p +
        (Module.finrank ℝ E : ℝ) / 2 * (T - v) := by
  let P := fun t => (U - t) * (∫ x, kernelPotential S.base.metric K t U q x
    ∂conjugateKernelMeasure S.base.metric K T p t)
  let n : ℝ := Module.finrank ℝ E
  have hTb : T ≤ b := hTU.le.trans hUb
  have haT : a < T := hav.trans_lt hvT
  have htimes : Icc v T ⊆ Icc a T := Icc_subset_Icc hav le_rfl
  have hpotential : ContinuousOn
      (Function.uncurry (fun t x => kernelPotential S.base.metric K t U q x))
        (Icc v T ×ˢ univ) :=
    (kernelPotential_contMDiffOn_earlier hK hUb q).continuousOn.mono
      (prod_mono (fun t ht => ⟨hav.trans ht.1, ht.2.trans_lt hTU⟩) Subset.rfl)
  have hPc : ContinuousOn P (Icc v T) :=
    (continuousOn_const.sub continuousOn_id).mul
      (hK.continuousOn_conjugate_moving_integral hg haT hTb p htimes _ hpotential)
  have hd (t : ℝ) (ht : t ∈ Ioo v T) :=
    integral_scaled_cross_potential_hasDerivAt S hS hflow hg hK
      (hav.trans_lt ht.1) ht.2 (ht.2.trans hTU) hTb hUb p q
  have hbound (t : ℝ) (ht : t ∈ Ioo v T) : -n / 2 ≤ deriv P t := by
    let ν := conjugateKernelMeasure S.base.metric K T p t
    let w := fun x => perelmanDifferentialBracket (S.base.metric t) (U - t)
      (kernelPotential S.base.metric K t U q) x
    let _ : IsProbabilityMeasure ν :=
      hK.isProbabilityMeasure_conjugate (hav.trans ht.1.le) ht.2.le hTb p
    have hwc : Continuous w := (perelmanDifferentialBracket_contMDiff _ _
      (kernelPotential_contMDiff hK (hav.trans ht.1.le) (ht.2.trans hTU) hUb q)).continuous
    have hi : Integrable (fun x => -w x - n / 2) ν :=
      (hwc.neg.sub continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [(hd t ht).deriv]
    calc
      -n / 2 = ∫ _ : M, -n / 2 ∂ν := by simp only [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ x, -w x - n / 2 ∂ν := by
        apply integral_mono (integrable_const _) hi
        intro x
        have hw := kernel_perelmanDifferentialBracket_nonpos S hS hflow hg hK
          (hav.trans ht.1.le) (ht.2.trans hTU) hUb q x
        change w x ≤ 0 at hw
        linarith only [hw]
      _ = _ := rfl
  have hdplus (t : ℝ) (ht : t ∈ Ioo v T) :
      HasDerivAt (fun t => P t + n / 2 * t) (deriv P t + n / 2) t := by
    have hdP : HasDerivAt P (deriv P t) t := (hd t ht).differentiableAt.hasDerivAt
    convert! hdP.add ((hasDerivAt_id t).const_mul (n / 2)) using 1
    first | rfl | simp only [mul_one]
  have hmono : MonotoneOn (fun t => P t + n / 2 * t) (Icc v T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc v T)
      (hPc.add (continuousOn_const.mul continuousOn_id)) ?_ ?_
    · intro t ht
      have ht' : t ∈ Ioo v T := by simpa only [interior_Icc] using ht
      exact (hdplus t ht').differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Ioo v T := by simpa only [interior_Icc] using ht
      rw [(hdplus t ht').deriv]
      linarith only [hbound t ht']
  have hm := hmono ⟨le_rfl, hvT.le⟩ ⟨hvT.le, le_rfl⟩ hvT.le
  have hPT : P T = (U - T) * kernelPotential S.base.metric K T U q p := by
    simp only [P, conjugateKernelMeasure_self, integral_dirac]
  change P v + n / 2 * v ≤ P T + n / 2 * T at hm
  rw [hPT] at hm
  change P v ≤ _
  dsimp only [n] at hm
  linarith only [hm]

end RicciFlow.Bamler.Entropy
