/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedScalarSoliton
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Scalar soliton observables through closed-band endpoints

Only local metric smoothness and the actual kernel are needed; no Ricci
equation, almost-selfsimilarity, or entropy assumption is used.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- The actual normalized soliton trace is jointly smooth on a closed band
strictly before the pole, including the earliest metric-slab face. -/
theorem kernelSolitonTrace_contMDiffOn_closed_band
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hdT : d < T) (hTb : T ≤ b) (p : M) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => kernelSolitonTrace g K z.1 T p z.2) (Icc s d ×ˢ univ) := by
  have htime : Icc s d ⊆ Ico a T := fun t ht => ⟨has.trans ht.1, ht.2.trans_lt hdT⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (fun t ht => ⟨(htime ht).1, (htime ht).2.le.trans hTb⟩) Subset.rfl)
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono (prod_mono htime Subset.rfl)
  have hR := contMDiffOn_scalar_of_joint_metric_normed g hmetric
  have hL := contMDiffOn_laplacian_of_joint_metric_within_normed g
    (u := fun t => kernelPotential g K t T p) hmetric hf
  exact ((contMDiffOn_const.sub contMDiffOn_fst).mul (hR.add hL)).sub contMDiffOn_const

/-- The actual Perelman differential bracket is jointly smooth on the
same closed band; the potential and dimension terms keep their canonical
normalization. -/
theorem kernelPotential_bracket_contMDiffOn_closed_band
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hdT : d < T) (hTb : T ≤ b) (p : M) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => perelmanDifferentialBracket (g z.1) (T - z.1)
        (kernelPotential g K z.1 T p) z.2) (Icc s d ×ˢ univ) := by
  have htime : Icc s d ⊆ Ico a T := fun t ht => ⟨has.trans ht.1, ht.2.trans_lt hdT⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (fun t ht => ⟨(htime ht).1, (htime ht).2.le.trans hTb⟩) Subset.rfl)
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono (prod_mono htime Subset.rfl)
  have hR := contMDiffOn_scalar_of_joint_metric_normed g hmetric
  have hL := contMDiffOn_laplacian_of_joint_metric_within_normed g
    (u := fun t => kernelPotential g K t T p) hmetric hf
  have hq := contMDiffOn_gradient_energy_of_joint_metric_within_normed g
    (u := fun t => kernelPotential g K t T p) hmetric hf
  exact (((contMDiffOn_const.sub contMDiffOn_fst).mul
    (((contMDiffOn_const.mul hL).sub hq).add hR)).add hf).sub contMDiffOn_const

end RicciFlow.Bamler.Entropy
