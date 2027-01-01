/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ExplicitDistanceExpansion
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Analysis.Heat.Evolving.KernelConnected

/-! # Original interval data derive the full slab and connectivity for the explicit choice. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩



/-- Original interval data derive the full slab and connectivity for the explicit choice. -/
theorem IsAlmostSelfsimilar.wassersteinOne_le_on_interval_explicit
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {T T₁ δ r Y D β w v : ℝ} {p : M} (h : IsAlmostSelfsimilar S K T δ r p)
    (hT₁ : T₁ ∈ J.carrier) (hβ : 0 < β)
    (hsmall : δ ≤ explicitDistanceExpansionThreshold (Module.finrank ℝ E) Y D β)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hsep : |T - T₁| ≤ β⁻¹ * r ^ 2)
    (hw : w ∈ Icc (min T T₁ - β⁻¹ * r ^ 2) (min T T₁ - β * r ^ 2))
    (hv : v ∈ Icc (min T T₁ - β⁻¹ * r ^ 2) (min T T₁ - β * r ^ 2)) (q : M) :
    let haT : splittingStart T δ r < T :=
      sub_lt_self T (mul_pos (inv_pos.mpr h.epsilon_pos) (sq_pos_of_pos h.radius_pos))
    let hslab : Icc (splittingStart T δ r) (max T T₁) ⊆ J.carrier :=
      hinterval.out (h.time_domain ⟨le_rfl, haT.le⟩) (by
        rcases le_total T T₁ with hh | hh
        · simpa only [max_eq_right hh] using hT₁
        · simpa only [max_eq_left hh] using h.time_domain ⟨haT.le, le_rfl⟩)
    let hKslab := hK (splittingStart T δ r) (max T T₁) (haT.trans_le (le_max_left _ _)) hslab
    letI : PreconnectedSpace M := hKslab.preconnectedSpace (haT.trans_le (le_max_left _ _))
    let hδβ := hsmall.trans
      (explicitDistanceExpansionIteratedThreshold_spec
        (NeZero.pos (Module.finrank ℝ E)) Y D hβ (distanceExpansionStepCount β)).2.1
    let hw' := distanceExpansion_time_valid hβ h.epsilon_pos h.radius_pos hδβ le_rfl hsep hw
    let hv' := distanceExpansion_time_valid hβ h.epsilon_pos h.radius_pos hδβ le_rfl hsep hv
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hKslab hw'.1 hw'.2.1.le (le_max_left _ _) p)
      (conjugateKernelProbability S.base.metric K hKslab hw'.1 hw'.2.2.le
        (le_max_right _ _) q)).toReal
        ≤ D * r →
    (riemannianWassersteinOne (S.base.metric v)
      (conjugateKernelProbability S.base.metric K hKslab hv'.1 hv'.2.1.le (le_max_left _ _) p)
      (conjugateKernelProbability S.base.metric K hKslab hv'.1 hv'.2.2.le
        (le_max_right _ _) q)).toReal ≤
      distanceExpansionBound (Module.finrank ℝ E) Y D β * r := by
  dsimp only
  intro hD
  have haT : splittingStart T δ r < T :=
    sub_lt_self T (mul_pos (inv_pos.mpr h.epsilon_pos) (sq_pos_of_pos h.radius_pos))
  have hslab : Icc (splittingStart T δ r) (max T T₁) ⊆ J.carrier :=
    hinterval.out (h.time_domain ⟨le_rfl, haT.le⟩) (by
      rcases le_total T T₁ with hh | hh
      · simpa only [max_eq_right hh] using hT₁
      · simpa only [max_eq_left hh] using h.time_domain ⟨haT.le, le_rfl⟩)
  have hab := haT.trans_le (le_max_left T T₁)
  have hKslab := hK (splittingStart T δ r) (max T T₁) hab hslab
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hinterval hab hslab
  have hg : MetricFamilyLocallySmoothOn S.base.metric (splittingStart T δ r) (max T T₁) :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab
  have hreg : Ioo (splittingStart T δ r) (max T T₁) ⊆ J.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans hregular
  let : PreconnectedSpace M := hKslab.preconnectedSpace hab
  let : ConnectedSpace M := ⟨⟨p⟩⟩
  exact h.wassersteinOne_le_explicit hS hKslab hg hreg hslab le_rfl (le_max_left _ _)
    (le_max_right _ _) hβ hsmall hanchor hsep hw hv q hD


end RicciFlow.Bamler.Structure
