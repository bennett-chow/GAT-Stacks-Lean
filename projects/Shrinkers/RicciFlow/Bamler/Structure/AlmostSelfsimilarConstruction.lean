/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostSelfsimilar
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel
import RicciFlow.Analysis.Heat.Evolving.CompactKernel

/-!
# Almost selfsimilarity for the constructed heat kernel

The converse entropy conclusion is applied to the canonical kernel on a
compact connected positive-dimensional Ricci flow's regular-time slab.
No kernel existence, local metric smoothness or entropy derivative remains
an independent hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The source's converse for the canonical constructed kernel, on a compact
regular-time slab containing the whole selfsimilarity band and its pole. -/
theorem compactHeatKernel_selfsimilar_entropy_oscillation_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a T : ℝ} (haT : a < T) (hJ : Icc a T ⊆ J.regular) :
    let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
    let K := compactHeatKernel S.base.metric haT hg
    ∀ (δ ε r Y : ℝ) (p : M),
      IsAlmostSelfsimilar S K T δ r p → a ≤ splittingStart T δ r →
      0 < ε → δ ≤ selfsimilarEntropyThreshold Y ε →
      -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
      ∀ τ₀ ∈ Icc (ε * r ^ 2) (ε⁻¹ * r ^ 2),
      ∀ τ₁ ∈ Icc (ε * r ^ 2) (ε⁻¹ * r ^ 2),
      |pointedNashEntropy S.base.metric K (T - τ₀) T p -
        pointedNashEntropy S.base.metric K (T - τ₁) T p| ≤ ε := by
  let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric haT hg
  dsimp only
  intro δ ε r Y p h ha hε hδ hanchor τ₀ hτ₀ τ₁ hτ₁
  exact h.pointedNashEntropy_oscillation_le_of_le_threshold hS hK hg ha le_rfl
    (Ioo_subset_Icc_self.trans hJ) (hJ.trans J.regular_subset) hε hδ hanchor hτ₀ hτ₁

end RicciFlow.Bamler.Structure
