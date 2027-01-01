/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.NashGaussianReferences
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution

/-!
# Gaussian bounds on the original time interval

Bamler I, arXiv:2008.07093v3, Theorem 7.2
(`Thm_HK_pointwise_Gaussian`), with both original-reference estimates
and both permitted earlier-pole replacements. One unchanged dimensional
coefficient works for every admitted earlier reference. The original
kernel is retained on each closed restriction separately; no common
oldest time is assumed or chosen.

Actual Ricci geometry supplies the solution and metric regularity
contracts. The scalar bound is required only on the original [s,t].
Positive dimension and the preconnected boundaryless manifold convention
remain explicit; no zero-dimensional kernel construction is asserted.
-/

set_option autoImplicit false
noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- All four source Gaussian bounds follow from the actual original flow
and kernel. Ordinary estimates require only [s,t]; each earlier reference
uses its own admitted restriction and the identical coefficient and kernel.
Every actual Hn-center at s satisfies the pointwise estimates. -/
theorem kernel_gaussian_bounds_and_earlier_references_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hJ : OrdConnected J) (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s t ε : ℝ} (hst : s < t) (hwindow : Icc s t ⊆ J)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ r ∈ Icc s t, ∀ y, Rmin ≤ metricScalarAt (g r) y)
    (hε : 0 < ε) (x : M) :
    let C := max (gaussianKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) ε)
      (earlierGaussianKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) ε)
    (∀ z : M, IsHnCenter g K x t s z → ∀ y : M,
      K x t y s ≤ C * (t - s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
        Real.exp (-pointedNashEntropy g K s t x) *
        Real.exp (-(riemannianEDistOf (g s) z y).toReal ^ 2 /
          ((8 + ε) * (t - s)))) ∧
    (∀ y y' : M, K x t y s * K x t y' s ≤
      C * (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-2 * pointedNashEntropy g K s t x) *
        Real.exp (-(riemannianEDistOf (g s) y y').toReal ^ 2 /
          ((8 + ε) * (t - s)))) ∧
    ∀ τ : ℝ, s - τ ∈ J → ε * (t - s) ≤ τ →
      (∀ z : M, IsHnCenter g K x t s z → ∀ y : M,
        K x t y s ≤ C * (t - s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
          Real.exp (-pointedNashEntropy g K (s - τ) s y) *
          Real.exp (-(riemannianEDistOf (g s) z y).toReal ^ 2 /
            ((8 + ε) * (t - s)))) ∧
      (∀ y y' : M, K x t y s * K x t y' s ≤
        C * (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
          Real.exp (-2 * pointedNashEntropy g K (s - τ) s y) *
          Real.exp (-(riemannianEDistOf (g s) y y').toReal ^ 2 /
            ((8 + ε) * (t - s)))) := by
  let D := RealTimeInterval.closed s t hst.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hrestricted : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    hflow.mono hwindow
  have hS : IsSolutionOn S :=
    hrestricted.isSolutionOn_of_ordConnected ordConnected_Icc hst (fun _ ht => ht)
  have hg : MetricFamilyLocallySmoothOn g s t :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
  have h := kernel_gaussian_bounds_and_earlier_references S hS (hK s t hst hwindow)
    hg (fun _ ht => ht) (fun _ ht => ht) le_rfl hst le_rfl hn Rmin hR hε x
  refine ⟨h.1, h.2.1, ?_⟩
  intro τ hpast hscale
  have hτ : 0 < τ := (mul_pos hε (sub_pos.mpr hst)).trans_le hscale
  have hpasts : s - τ ≤ s := sub_le_self s hτ.le
  have hpastt : s - τ < t := hpasts.trans_lt hst
  have hextended : Icc (s - τ) t ⊆ J :=
    hJ.out hpast (hwindow ⟨hst.le, le_rfl⟩)
  let Dτ := RealTimeInterval.closed (s - τ) t hpastt.le
  let Sτ : SolutionOn (I := I) (M := M) Dτ := { base := { metric := g } }
  have hrestrictedτ : RicciFlow.Geometry.Flow.IsRicciFlowOn Sτ.base.metric Dτ.carrier :=
    hflow.mono hextended
  have hSτ : IsSolutionOn Sτ :=
    hrestrictedτ.isSolutionOn_of_ordConnected ordConnected_Icc hpastt
      (fun _ ht => ht)
  have hgτ : MetricFamilyLocallySmoothOn g (s - τ) t :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hextended
  have he := kernel_gaussian_bounds_and_earlier_references Sτ hSτ
    (hK (s - τ) t hpastt hextended) hgτ (fun _ ht => ht) (fun _ ht => ht)
    hpasts hst le_rfl hn Rmin hR hε x
  exact he.2.2 τ le_rfl hscale

end RicciFlow.Bamler.Entropy
