/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetAlgebra

/-!
# Subtraction and function equality for actual finite observations

These laws act on the actual finite-smooth functions and their genuine chart
derivatives. They do not assign compatibility to arbitrary observation fields.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Topology Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

/-- Equal actual functions have equal finite observations, independently of
the proof terms witnessing their finite differentiability. -/
theorem finiteChartJetObservation_congr {ι : Type*}
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) [IsManifold I m M]
    {φ ψ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) m ψ) (h : φ = ψ) :
    finiteChartJetObservation K m φ hφ = finiteChartJetObservation K m ψ hψ := by
  subst ψ
  rfl

/-- Finite observation preserves subtraction of actual finite-smooth inputs. -/
theorem finiteChartJetObservation_sub {ι : Type*}
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) [IsManifold I m M]
    (φ ψ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) m ψ) :
    finiteChartJetObservation K m (φ - ψ) (hφ.sub hψ) =
      finiteChartJetObservation K m φ hφ - finiteChartJetObservation K m ψ hψ := by
  funext i q
  apply ContinuousMap.ext
  intro x
  have hf : ContDiffAt ℝ q.val (φ ∘ (extChartAt I (K i).center).symm) x.val :=
    (((hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm (K i).center)).contDiffOn).contDiffAt
      ((isOpen_extChartAt_target (K i).center).mem_nhds ((K i).subset_target x.property))).of_le
        (by exact_mod_cast (show q.val ≤ m by omega))
  have hg : ContDiffAt ℝ q.val (ψ ∘ (extChartAt I (K i).center).symm) x.val :=
    (((hψ.comp_contMDiffOn (contMDiffOn_extChartAt_symm (K i).center)).contDiffOn).contDiffAt
      ((isOpen_extChartAt_target (K i).center).mem_nhds ((K i).subset_target x.property))).of_le
        (by exact_mod_cast (show q.val ≤ m by omega))
  exact iteratedFDeriv_sub_apply hf hg

end ChartedSpace
