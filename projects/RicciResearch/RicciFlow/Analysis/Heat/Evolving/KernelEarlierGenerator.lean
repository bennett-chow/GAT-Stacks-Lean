/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GradientComparison
import RicciFlow.Geometry.Operator.Family.WithinRegularity
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! # The earlier-time generator at the diagonal of the actual heat propagator -/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At the moving-earlier-time diagonal the generator is minus the terminal
Laplacian, with the derivative taken from below inside the actual slab. -/
theorem IsEvolvingHeatKernel.hasDerivWithinAt_earlier_diagonal
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hat : a < t) (htb : t ≤ b) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (x : M) :
    HasDerivWithinAt (fun s => kernelEvolution g K s φ t x)
      (-sliceLaplacian g t φ x) (Iic t) t := by
  let F : ℝ → ℝ := fun s => kernelEvolution g K s φ t x
  let H : ℝ → M → ℝ := fun s y => -sliceLaplacian g s φ y
  have hφt : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => φ p.2) :=
    hφ.comp contMDiff_snd
  have hD (s : ℝ) (hs : s ∈ Ioo a t) : HasDerivAt F
      (kernelEvolution g K s (H s) t x) s := by
    have h := kernelEvolution_moving_hasDerivAt hK hg le_rfl htb hs
      (fun _ => φ) hφt.contMDiffOn x
    simpa only [F, H, deriv_const, zero_sub, sliceLaplacian] using h
  have hL := (contMDiffOn_laplacian_of_joint_metric_within g hg.contMDiffOn
    (u := fun _ => φ) hφt.contMDiffOn).neg
  have hH : ContinuousOn (Function.uncurry H) (Icc a t ×ˢ univ) :=
    hL.continuousOn.mono (prod_mono (Icc_subset_Icc le_rfl htb) Subset.rfl)
  have hC := hK.continuousOn_conjugate_moving_integral hg hat htb x
    (J := Icc a t) Subset.rfl H hH
  have hCt : Tendsto (fun s => kernelEvolution g K s (H s) t x) (𝓝[<] t)
      (𝓝 (-sliceLaplacian g t φ x)) := by
    have hh := (hC t ⟨hat.le, le_rfl⟩).mono_of_mem_nhdsWithin
      (show Icc a t ∈ 𝓝[<] t from mem_of_superset (Ico_mem_nhdsLT hat) Ico_subset_Icc_self)
    simp only [ContinuousWithinAt, conjugateKernelMeasure_self, integral_dirac] at hh
    apply hh.congr'
    filter_upwards [Ico_mem_nhdsLT hat] with s hs
    exact (hK.kernelEvolution_eq_integral hs.1 hs.2.le htb x (H s)).symm
  have hFc : ContinuousWithinAt F (Ioo a t) t := by
    change Tendsto F (𝓝[Ioo a t] t) (𝓝 (kernelEvolution g K t φ t x))
    rw [kernelEvolution_self]
    have h := hK.weakEarlier t ⟨hat, htb⟩ x φ hφ.continuous
    apply ((h.mono_left (nhdsWithin_mono t Ioo_subset_Ico_self))).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [F, kernelEvolution, ite_eq_right hs.2.ne']
  apply hasDerivWithinAt_Iic_of_tendsto_deriv
    (fun s hs => (hD s hs).differentiableAt.differentiableWithinAt) hFc
    (Ioo_mem_nhdsLT hat)
  apply hCt.congr'
  filter_upwards [Ioo_mem_nhdsLT hat] with s hs
  exact (hD s hs).deriv.symm

end RicciFlow.Analysis.Heat.Evolving
