/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Bundle.PartialMfderiv.Basic
import DifferentialGeometry.Analysis.Integration.Integral.CompactSupportDerivative

/-! Differentiation of jointly smooth scalar integrals with a common compact
spatial support, over an open time interval. -/

noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Time differentiation preserves joint smoothness on an open time domain. -/
theorem timeDeriv_joint_smooth {F : ℝ → M → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => deriv (fun s => F s p.2) p.1) (J ×ˢ univ) := by
  intro p hp
  exact (DifferentialGeometry.timeDeriv_smoothAt
    (hF.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp)) (by simp)).contMDiffWithinAt

/-- Smoothness and a common compact spatial support justify differentiating
under the integral; no global compactness of the manifold is needed. -/
theorem hasDerivAt_integral_of_joint_smooth_compact_support
    [T2Space M] [MeasurableSpace M] [OpensMeasurableSpace M]
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    {F : ℝ → M → ℝ} {J : Set ℝ} {K : Set M} (hJ : IsOpen J) (hK : IsCompact K)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (J ×ˢ univ))
    (hsupp : ∀ s ∈ J, Function.support (F s) ⊆ K)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s => ∫ y, F s y ∂μ) (∫ y, deriv (fun s => F s y) t ∂μ) t := by
  apply DifferentialGeometry.Analysis.hasDerivAt_integral_of_compact_support
    hJ hK _ hF.continuousOn (timeDeriv_joint_smooth hJ hF).continuousOn _ ht
  · intro s y hs hy
    by_contra hn
    exact hy (hsupp s hs hn)
  · intro s hs y
    have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => F p.1 p.2) (s, y) :=
      hF.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨hs, trivial⟩)
    have htime : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r => F r y) s :=
      hat.comp (x := s) (contMDiffAt_id.prodMk contMDiffAt_const)
    exact (htime.mdifferentiableAt (by simp)).differentiableAt.hasDerivAt

end RicciFlow.Analysis
