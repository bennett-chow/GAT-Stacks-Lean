/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.KernelPotentialRegularity

/-! # The actual potential-difference test function in Bamler III -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The test function before `Cl_bounds_zi`, using the actual two kernel
potentials and their scale-`r²` Nash entropy anchors. -/
def kernelPotentialDifference (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T U r : ℝ) (p q : M) (t : ℝ) (x : M) : ℝ :=
  (U - t) * kernelPotential g K t U q x - (T - t) * kernelPotential g K t T p x -
    (pointedNashEntropy g K (U - r ^ 2) U q -
      pointedNashEntropy g K (T - r ^ 2) T p) * (T - t)

/-- The actual test function is jointly smooth up to the earliest kernel
slab face and strictly before both poles. No ordering of the poles is needed. -/
theorem kernelPotentialDifference_contMDiffOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T U : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hTb : T ≤ b) (hUb : U ≤ b)
    (r : ℝ) (p q : M) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (kernelPotentialDifference g K T U r p q))
      (Ico a (min T U) ×ˢ univ) := by
  have hfT : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => kernelPotential g K z.1 T p z.2)
      (Ico a (min T U) ×ˢ univ) := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (fun z hz => ⟨⟨hz.1.1, hz.1.2.trans_le (min_le_left T U)⟩, hz.2⟩)
  have hfU : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => kernelPotential g K z.1 U q z.2)
      (Ico a (min T U) ×ˢ univ) := (kernelPotential_contMDiffOn_earlier hK hUb q).mono
    (fun z hz => ⟨⟨hz.1.1, hz.1.2.trans_le (min_le_right T U)⟩, hz.2⟩)
  have hτ (V : ℝ) : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => V - z.1) (Ico a (min T U) ×ˢ univ) :=
    contMDiffOn_const.sub contMDiffOn_fst
  exact (((hτ U).mul hfU).sub ((hτ T).mul hfT)).sub (contMDiffOn_const.mul (hτ T))

end RicciFlow.Bamler.Entropy
