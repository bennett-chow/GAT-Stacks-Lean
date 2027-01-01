/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedSolitonDefect
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Joint and integral continuity of the actual weighted soliton energy -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual weighted tensor energy is jointly continuous on every
nondegenerate closed band before the pole, including the earliest slab face. -/
theorem exp_kernelPotential_soliton_energy_continuousOn
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hsd : s < d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) (p : M) (α : ℝ) :
    ContinuousOn (fun q : ℝ × M => (T - q.1) *
      kernelSolitonDefectSq S.family.metric K q.1 T p q.2 *
        Real.exp (α * kernelPotential S.family.metric K q.1 T p q.2)) (Icc s d ×ˢ univ) := by
  have htime : Icc s d ⊆ Ico a T := fun _ ht => ⟨has.trans ht.1, ht.2.trans_lt hdT⟩
  have hf := ((kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono htime Subset.rfl)).continuousOn
  have hD := kernelSolitonDefectSq_continuousOn S hS hK hg has hsd hdT hTb hcarrier p
  exact ((continuousOn_const.sub continuousOn_fst).mul hD).mul
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hf))

/-- The moving actual kernel integral of the weighted tensor energy is
continuous, with spatial and time regularity derived from the same flow/kernel. -/
theorem integral_exp_kernelPotential_soliton_energy_continuousOn
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hsd : s < d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) (p : M) (α : ℝ) :
    ContinuousOn (fun t => ∫ x, (T - t) * kernelSolitonDefectSq S.family.metric K t T p x *
      Real.exp (α * kernelPotential S.family.metric K t T p x)
        ∂conjugateKernelMeasure S.family.metric K T p t) (Icc s d) := by
  let F := fun t x => (T - t) * kernelSolitonDefectSq S.family.metric K t T p x *
    Real.exp (α * kernelPotential S.family.metric K t T p x)
  have hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ) :=
    exp_kernelPotential_soliton_energy_continuousOn S hS hK hg has hsd hdT hTb hcarrier p α
  exact hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans hdT)) hTb p
    (fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩) F hF

end RicciFlow.Bamler.Entropy
