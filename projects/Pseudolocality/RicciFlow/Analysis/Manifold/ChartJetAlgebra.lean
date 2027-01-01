/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetObservation
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Algebra of observations of actual finite jets

The addition and scalar laws follow from actual derivatives on the open chart
collars. The target operations are those of the existing continuous-map spaces.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Topology Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

/-- Actual finite-jet observation preserves addition of finite-smooth inputs. -/
theorem finiteChartJetObservation_add {ι : Type*}
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) [IsManifold I m M]
    (φ ψ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) m ψ) :
    finiteChartJetObservation K m (φ + ψ) (hφ.add hψ) =
      finiteChartJetObservation K m φ hφ + finiteChartJetObservation K m ψ hψ := by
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
  exact iteratedFDeriv_add_apply hf hg

/-- Actual finite-jet observation preserves multiplication by a real constant. -/
theorem finiteChartJetObservation_const_mul {ι : Type*}
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) [IsManifold I m M]
    (c : ℝ) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) :
    finiteChartJetObservation K m (fun x => c * φ x) (contMDiff_const.mul hφ) =
      c • finiteChartJetObservation K m φ hφ := by
  funext i q
  apply ContinuousMap.ext
  intro x
  have hf : ContDiffAt ℝ q.val (φ ∘ (extChartAt I (K i).center).symm) x.val :=
    (((hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm (K i).center)).contDiffOn).contDiffAt
      ((isOpen_extChartAt_target (K i).center).mem_nhds ((K i).subset_target x.property))).of_le
        (by exact_mod_cast (show q.val ≤ m by omega))
  exact iteratedFDeriv_const_smul_apply' (a := c) hf

end ChartedSpace
