/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialSolutionBackward
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelContract
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelRestriction

/-! # Injectivity of the actual signed heat-potential evolution -/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian RicciFlow.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Every positive-gap operator of the same actual potential kernel is
injective on signed continuous data, including either outer time face. -/
theorem IsEvolvingPotentialKernel.evolution_injective
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : PotentialLocallySmoothOn (I := I) Q a b)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {φ ψ : M → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (heq : ∀ x, kernelEvolution g K s φ t x = kernelEvolution g K s ψ t x) : φ = ψ := by
  have hs : s ∈ Ico a b := ⟨has, hst.trans_le htb⟩
  have hφsol := (hK.solvesContinuousData s hs φ hφ).restrict_terminal htb
  have hψsol := (hK.solvesContinuousData s hs ψ hψ).restrict_terminal htb
  have hφsm := (hK.smoothPositiveTimeData s hs φ hφ).mono
    (prod_mono (show Ioo s t ⊆ Ioc s b from fun r hr => ⟨hr.1, hr.2.le.trans htb⟩) Subset.rfl)
  have hψsm := (hK.smoothPositiveTimeData s hs ψ hψ).mono
    (prod_mono (show Ioo s t ⊆ Ioc s b from fun r hr => ⟨hr.1, hr.2.le.trans htb⟩) Subset.rfl)
  obtain ⟨Qext, hsmooth, he⟩ := exists_contMDiff_potential_extension hQ
  have hQst : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry Q) (Icc s t ×ˢ univ) := by
    apply hsmooth.contMDiffOn.congr
    intro p hp
    exact congrFun (he ⟨has.trans hp.1.1, hp.1.2.trans htb⟩) p.2 |>.symm
  have hz := hφsol.backward_unique (hg.mono has htb) hQst
    hψsol hφsm hψsm heq
  funext x
  have heq₀ := hz s (left_mem_Icc.mpr hst.le) x
  rwa [hφsol.initial, hψsol.initial] at heq₀

end RicciFlow.Analysis.Heat.Evolving
