/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.DistanceExpansionInitialBand
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel
import RicciFlow.Analysis.Heat.Evolving.CompactKernel

/-! # Distance expansion from the wider initial band for the constructed kernel -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The distance-expansion proposition for the canonical heat kernel
constructed from a compact Ricci flow on a closed regular-time slab.
The initial comparison may reach the first terminal pole, including its
Dirac slice; all kernel and metric regularity is constructed from the flow. -/
theorem compactHeatKernel_distance_expansion_from_terminal_band
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hJ : Icc a b ⊆ J.regular) :
    let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
    let K := compactHeatKernel S.base.metric hab hg
    let hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric hab hg
    ∀ (T T₁ δ r Y D β w v : ℝ) (p q : M)
      (h : IsAlmostSelfsimilar S K T δ r p)
      (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (h₁b : T₁ ≤ b)
      (hβ : 0 < β)
      (hsmall : δ ≤ distanceExpansionThreshold (Module.finrank ℝ E) Y D β),
      -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
      ∀ (hsep : |T - T₁| ≤ β⁻¹ * r ^ 2)
        (hw : w ∈ Icc (min T T₁ - β⁻¹ * r ^ 2) (min T T₁))
        (hv : v ∈ Icc (min T T₁ - β⁻¹ * r ^ 2) (min T T₁ - β * r ^ 2)),
      let hδβ := hsmall.trans
        (distanceExpansionThreshold_pos_le (Module.finrank ℝ E) Y D hβ).2
      let hw' := distanceExpansion_initial_time_valid hβ h.epsilon_pos hδβ ha hsep hw
      let hv' := distanceExpansion_time_valid hβ h.epsilon_pos h.radius_pos hδβ ha hsep hv
      (riemannianWassersteinOne (S.base.metric w)
        (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1 hTb p)
        (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2 h₁b q)).toReal ≤ D * r →
      (riemannianWassersteinOne (S.base.metric v)
        (conjugateKernelProbability S.base.metric K hK hv'.1 hv'.2.1.le hTb p)
        (conjugateKernelProbability S.base.metric K hK hv'.1 hv'.2.2.le h₁b q)).toReal ≤
        distanceExpansionBound (Module.finrank ℝ E) Y D β * r := by
  let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric hab hg
  dsimp only
  intro T T₁ δ r Y D β w v p q h ha hTb h₁b hβ hsmall hanchor hsep hw hv hD
  exact h.wassersteinOne_le_from_terminal_band hS hK hg (Ioo_subset_Icc_self.trans hJ)
    (hJ.trans J.regular_subset) ha hTb h₁b hβ hsmall hanchor hsep hw hv q hD

end RicciFlow.Bamler.Structure
