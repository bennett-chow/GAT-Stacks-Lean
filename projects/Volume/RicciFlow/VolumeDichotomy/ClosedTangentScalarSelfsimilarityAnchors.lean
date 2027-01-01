/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentSelfsimilarScales
import RicciFlow.VolumeDichotomy.ClosedRebasedNativeConvergence
import RicciFlow.Bamler.Entropy.Signs
import Mathlib.Topology.Sequences

/-! # The original Nash constant for the scalar selfsimilar identity

The constant in Bamler III, arXiv v2, Thm_limit_from_selfsimilar,
eq_soliton_eq_limit_2, is selected from the actual unit Nash anchors of the
closed presenting rows. This selection alone does not identify it with the
entropy of the limiting noncompact flow; that requires entropy convergence.
-/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow
open Bamler Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The original unit Nash anchor of an ordinary closed presenting row. -/
def unitNashAnchor (i : ℕ) : ℝ :=
  pointedNashEntropy (P.metric i)
    (heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth) (-1) 0 (P.pole i)

/-- Nonpositivity concerns this row's actual metric and canonical kernel,
including the possible earliest-time face at minus one. -/
theorem unitNashAnchor_nonpos (i : ℕ) : P.unitNashAnchor i ≤ 0 := by
  let q := -((P.depth i : ℝ) + 1)
  have hq : q < 0 := by dsimp only [q]; linarith [Nat.cast_nonneg (α := ℝ) (P.depth i)]
  let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) (closedPoleSlab (P.depth i) 0 le_rfl) :=
    { base.metric := P.metric i }
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn hq (P.ricciFlow i)
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric i)
    ordConnected_Icc (P.ricciFlow i).locallySmooth q (left_mem_Icc.mpr hq.le) 0
    (right_mem_Icc.mpr hq.le) hq.le
  have hscale : (1 : ℝ) ∈ Ioc 0 (0 - q) := by
    constructor
    · norm_num
    · dsimp only [q]; linarith [Nat.cast_nonneg (α := ℝ) (P.depth i)]
  simpa only [unitNashAnchor, S, SolutionOn.family, zero_sub] using
    pointedNashEntropy_nonpos S hS hK
      ((P.ricciFlow i).locallySmooth q (left_mem_Icc.mpr hq.le) 0
        (right_mem_Icc.mpr hq.le) hq.le) le_rfl
      (fun _ ht => ht) (fun _ ht => ht) hscale (P.pole i)

/-- The intrinsic presentation anchor suffices for a subsequential Nash
constant. No all-poles estimate, tail integrability or entropy-convergence
hypothesis is introduced. -/
theorem exists_unitNashAnchor_limit :
    ∃ W ∈ Icc L (0 : ℝ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (P.unitNashAnchor ∘ σ) atTop (𝓝 W) := by
  have hbound : ∀ᶠ i in atTop, P.unitNashAnchor i ∈ Icc L (0 : ℝ) := by
    filter_upwards [P.entropy] with i hi
    refine ⟨?_, P.unitNashAnchor_nonpos i⟩
    simpa only [unitNashAnchor, zero_sub] using hi
  exact isCompact_Icc.tendsto_subseq' hbound.frequently

/-- Along the chosen anchor subsequence, the same closed presentation of Q
retains every eventual almost-selfsimilar row test and its vanishing schedule. -/
theorem exists_unitNashAnchor_limit_with_selfsimilar_rows {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1) :
    ∃ W ∈ Icc L (0 : ℝ), ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ,
      Tendsto (P.unitNashAnchor ∘ σ) atTop (𝓝 W) ∧
      Tendsto (ε ∘ σ) atTop (𝓝 0) ∧
      let R := P.subsequence σ hσ.tendsto_atTop
      ∀ᶠ i in atTop, R.rowAlmostSelfsimilar i 0 (R.pole i) (ε (σ i)) 1 := by
  obtain ⟨W, hW, σ, hσ, hlim⟩ := P.exists_unitNashAnchor_limit
  refine ⟨W, hW, σ, hσ, hlim, hε.comp hσ.tendsto_atTop, ?_⟩
  intro R
  filter_upwards [hσ.tendsto_atTop.eventually hgood] with i hi
  simpa only [R, subsequence, rowAlmostSelfsimilar] using hi

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
