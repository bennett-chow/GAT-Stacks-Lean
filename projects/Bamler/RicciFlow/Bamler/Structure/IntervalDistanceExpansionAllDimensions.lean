/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.IntervalDistanceExpansion
import RicciFlow.Bamler.Structure.ExplicitIntervalDistanceExpansion
import RicciFlow.Bamler.Structure.ExplicitDistanceExpansionThresholdBounds
import RicciFlow.Bamler.Structure.ZeroDimensionTwoPole

/-!
# Distance expansion on the original interval in every dimension

The rank-zero branch uses the actual extended-real kernel Wasserstein identity.
The positive-dimensional branch retains the accepted original interval proofs.
Both thresholds and the final coefficient are unchanged. Both pole orders,
comparison-time orders and original time-band endpoints are retained.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Original interval distance expansion in every natural dimension, with unchanged constants. -/
theorem IsAlmostSelfsimilar.wassersteinOne_le_on_interval_all_dimensions
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {T T₁ δ r Y D β w v : ℝ} {p : M} (h : IsAlmostSelfsimilar S K T δ r p)
    (hT₁ : T₁ ∈ J.carrier) (hβ : 0 < β)
    (hsmall : δ ≤ distanceExpansionThreshold (Module.finrank ℝ E) Y D β)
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
      (distanceExpansionThreshold_pos_le (Module.finrank ℝ E) Y D hβ).2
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
  classical
  by_cases hn : Module.finrank ℝ E = 0
  · dsimp only
    intro _
    have haT : splittingStart T δ r < T :=
      sub_lt_self T (mul_pos (inv_pos.mpr h.epsilon_pos) (sq_pos_of_pos h.radius_pos))
    have hslab : Icc (splittingStart T δ r) (max T T₁) ⊆ J.carrier :=
      hinterval.out (h.time_domain ⟨le_rfl, haT.le⟩) (by
        rcases le_total T T₁ with hh | hh
        · simpa only [max_eq_right hh] using hT₁
        · simpa only [max_eq_left hh] using h.time_domain ⟨haT.le, le_rfl⟩)
    have hab := haT.trans_le (le_max_left T T₁)
    have hKs := hK (splittingStart T δ r) (max T T₁) hab hslab
    have hδβ := hsmall.trans (distanceExpansionThreshold_pos_le (Module.finrank ℝ E) Y D hβ).2
    have hv' := distanceExpansion_time_valid hβ h.epsilon_pos h.radius_pos hδβ le_rfl hsep hv
    rw [kernelWasserstein_eq_zero_of_finrank_eq_zero hn hKs hab hv'.1 hv'.2.1.le
      (le_max_left _ _) hv'.2.2.le (le_max_right _ _) p q, ENNReal.toReal_zero]
    exact mul_nonneg (distanceExpansionBound_pos (Module.finrank ℝ E) Y D β).le h.radius_pos.le
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    exact h.wassersteinOne_le_on_interval hinterval hregular hflow hK hT₁ hβ
      hsmall hanchor hsep hw hv q


/-- Original interval distance expansion in every natural dimension, with unchanged constants. -/
theorem IsAlmostSelfsimilar.wassersteinOne_le_on_interval_explicit_all_dimensions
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
      (explicitDistanceExpansionIteratedThreshold_le
        (Module.finrank ℝ E) Y D β (distanceExpansionStepCount β))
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
  classical
  by_cases hn : Module.finrank ℝ E = 0
  · dsimp only
    intro _
    have haT : splittingStart T δ r < T :=
      sub_lt_self T (mul_pos (inv_pos.mpr h.epsilon_pos) (sq_pos_of_pos h.radius_pos))
    have hslab : Icc (splittingStart T δ r) (max T T₁) ⊆ J.carrier :=
      hinterval.out (h.time_domain ⟨le_rfl, haT.le⟩) (by
        rcases le_total T T₁ with hh | hh
        · simpa only [max_eq_right hh] using hT₁
        · simpa only [max_eq_left hh] using h.time_domain ⟨haT.le, le_rfl⟩)
    have hab := haT.trans_le (le_max_left T T₁)
    have hKs := hK (splittingStart T δ r) (max T T₁) hab hslab
    have hδβ := hsmall.trans (explicitDistanceExpansionIteratedThreshold_le
        (Module.finrank ℝ E) Y D β (distanceExpansionStepCount β))
    have hv' := distanceExpansion_time_valid hβ h.epsilon_pos h.radius_pos hδβ le_rfl hsep hv
    rw [kernelWasserstein_eq_zero_of_finrank_eq_zero hn hKs hab hv'.1 hv'.2.1.le
      (le_max_left _ _) hv'.2.2.le (le_max_right _ _) p q, ENNReal.toReal_zero]
    exact mul_nonneg (distanceExpansionBound_pos (Module.finrank ℝ E) Y D β).le h.radius_pos.le
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    exact h.wassersteinOne_le_on_interval_explicit hinterval hregular hflow hK hT₁ hβ
      hsmall hanchor hsep hw hv q


end RicciFlow.Bamler.Structure
