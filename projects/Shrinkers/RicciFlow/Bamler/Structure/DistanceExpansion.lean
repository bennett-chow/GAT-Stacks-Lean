/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.DistanceExpansionForward
import RicciFlow.Analysis.Heat.Evolving.TwoPoleWasserstein

/-! # Distance expansion throughout the common time band -/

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

/-- Bamler III, `Prop_dist_expansion_almost_ss`, for an actual evolving
kernel on a compact regular Ricci-flow slab. Both time orders are covered.
All kernel-time validity witnesses follow from the original band and slab
conditions. Constants depend only on n,Y,D,β, before the geometry is chosen. -/
theorem IsAlmostSelfsimilar.wassersteinOne_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T T₁ δ r Y D β w v : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (h₁b : T₁ ≤ b)
    (hβ : 0 < β)
    (hsmall : δ ≤ distanceExpansionThreshold (Module.finrank ℝ E) Y D β)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hsep : |T - T₁| ≤ β⁻¹ * r ^ 2)
    (hw : w ∈ Icc (min T T₁ - β⁻¹ * r ^ 2) (min T T₁ - β * r ^ 2))
    (hv : v ∈ Icc (min T T₁ - β⁻¹ * r ^ 2) (min T T₁ - β * r ^ 2)) (q : M) :
    let hδβ := hsmall.trans
      (distanceExpansionThreshold_pos_le (Module.finrank ℝ E) Y D hβ).2
    let hw' := distanceExpansion_time_valid hβ h.epsilon_pos h.radius_pos hδβ ha hsep hw
    let hv' := distanceExpansion_time_valid hβ h.epsilon_pos h.radius_pos hδβ ha hsep hv
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1.le hTb p)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2.le h₁b q)).toReal ≤ D * r →
    (riemannianWassersteinOne (S.base.metric v)
      (conjugateKernelProbability S.base.metric K hK hv'.1 hv'.2.1.le hTb p)
      (conjugateKernelProbability S.base.metric K hK hv'.1 hv'.2.2.le h₁b q)).toReal ≤
      distanceExpansionBound (Module.finrank ℝ E) Y D β * r := by
  dsimp only
  intro hD
  have hδβ := hsmall.trans
    (distanceExpansionThreshold_pos_le (Module.finrank ℝ E) Y D hβ).2
  have hw' := distanceExpansion_time_valid hβ h.epsilon_pos h.radius_pos hδβ ha hsep hw
  have hv' := distanceExpansion_time_valid hβ h.epsilon_pos h.radius_pos hδβ ha hsep hv
  by_cases hwv : w ≤ v
  · exact h.wassersteinOne_le_forward hS hK hg hflow hcarrier ha hTb h₁b
      ⟨hβ, distanceExpansion_beta_le_one hβ h.radius_pos hw⟩ hsmall hanchor hsep
      hw hv hwv hw'.1 hv'.1 hw'.2.1.le hw'.2.2.le hv'.2.1 hv'.2.2 q hD
  · have hvw : v ≤ w := le_of_not_ge hwv
    have hSR : ∀ t ∈ Ioo v w, ∀ (x : M) (ξ : TangentSpace I x),
        -2 * ricciTensor (S.base.metric t) x ξ ξ ≤
          deriv (fun z => (S.base.metric z).inner x ξ ξ) t := by
      intro t ht x ξ
      have ht' : t ∈ Ioo a b :=
        ⟨hv'.1.trans_lt ht.1, ht.2.trans_le (hw'.2.1.le.trans hTb)⟩
      have hh := metricDerivAt S hS ⟨t, hflow ht'⟩ x ξ ξ
      change HasDerivAt _ (-2 * metricRicciAt (S.base.metric t) x (vec2 ξ ξ)) t at hh
      simpa only [metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using hh.deriv.ge
    have hh := hK.wassersteinOne_two_poles_toReal_mono hg hv'.1 hvw hw'.2.1.le hTb
      hw'.2.2.le h₁b hSR p q
    have hbound : D ≤ distanceExpansionBound (Module.finrank ℝ E) Y D β :=
      (le_abs_self D).trans ((le_max_right _ _).trans (le_max_left _ _))
    exact hh.trans (hD.trans (mul_le_mul_of_nonneg_right hbound h.radius_pos.le))

end RicciFlow.Bamler.Structure
