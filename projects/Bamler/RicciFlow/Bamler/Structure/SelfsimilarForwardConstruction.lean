/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarForward
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel
import RicciFlow.Analysis.Heat.Evolving.CompactKernel

/-! # Forward almost selfsimilarity for the constructed heat kernel -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- A small Nash drop for the canonical constructed kernel gives all
almost-selfsimilarity conditions on a compact regular-time slab. -/
theorem compactHeatKernel_isAlmostSelfsimilar_of_nash_drop
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a T : ℝ} (haT : a < T) (hJ : Icc a T ⊆ J.regular) :
    let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
    let K := compactHeatKernel S.base.metric haT hg
    ∀ (δ ε r Y : ℝ) (p : M),
      a ≤ splittingStart T δ r → 0 < δ → ε ∈ Ioo (0 : ℝ) 1 → 0 < r →
      δ ≤ nashSelfsimilarThreshold (Module.finrank ℝ E) Y ε →
      -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
      pointedNashEntropy S.base.metric K (T - δ * r ^ 2) T p - δ ≤
        pointedNashEntropy S.base.metric K (T - δ⁻¹ * r ^ 2) T p →
      IsAlmostSelfsimilar S K T ε r p := by
  let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric haT hg
  dsimp only
  intro δ ε r Y p ha hδ hε hr hsmall hanchor hdrop
  exact isAlmostSelfsimilar_of_nash_drop S hS hK hg le_rfl
    (Ioo_subset_Icc_self.trans hJ) (hJ.trans J.regular_subset)
    ha hδ hε hr hsmall p hanchor hdrop

end RicciFlow.Bamler.Structure
