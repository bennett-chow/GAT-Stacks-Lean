/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.DistanceExpansion

/-! # Distance expansion from comparison times up to the first terminal pole -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Bamler.Structure

/-- The wider initial band is contained in the kernel slab. Its upper
endpoint may be either terminal pole, so only non-strict upper bounds hold. -/
theorem distanceExpansion_initial_time_valid {a T₀ T₁ t δ β r : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hsmall : δ ≤ β / 8)
    (ha : a ≤ splittingStart T₀ δ r) (hsep : |T₀ - T₁| ≤ β⁻¹ * r ^ 2)
    (ht : t ∈ Icc (min T₀ T₁ - β⁻¹ * r ^ 2) (min T₀ T₁)) :
    a ≤ t ∧ t ≤ T₀ ∧ t ≤ T₁ := by
  have hpos : 0 ≤ β⁻¹ * r ^ 2 := mul_nonneg (inv_nonneg.mpr hβ.le) (sq_nonneg r)
  have hmin : T₀ - β⁻¹ * r ^ 2 ≤ min T₀ T₁ :=
    le_min (by linarith only [hpos]) (by linarith only [(abs_le.mp hsep).2])
  have hinv : 2 * β⁻¹ ≤ δ⁻¹ := by
    have hh : (β / 2)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (by linarith only [hsmall, hβ])
    convert hh using 1
    ring
  have hh := mul_le_mul_of_nonneg_right hinv (sq_nonneg r)
  dsimp only [splittingStart] at ha
  exact ⟨by linarith only [ha, hmin, ht.1, hh],
    ht.2.trans (min_le_left _ _), ht.2.trans (min_le_right _ _)⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same uniform distance bound applies when the initial comparison
is anywhere up to the first terminal pole, including its Dirac slice.
This is the initial-time range in `Prop_almost_static`. The target time
remains in the common band strictly before both terminal poles. -/
theorem IsAlmostSelfsimilar.wassersteinOne_le_from_terminal_band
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
    (hw : w ∈ Icc (min T T₁ - β⁻¹ * r ^ 2) (min T T₁))
    (hv : v ∈ Icc (min T T₁ - β⁻¹ * r ^ 2) (min T T₁ - β * r ^ 2)) (q : M) :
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
  dsimp only
  intro hD
  have hδβ := hsmall.trans
    (distanceExpansionThreshold_pos_le (Module.finrank ℝ E) Y D hβ).2
  have hw' := distanceExpansion_initial_time_valid hβ h.epsilon_pos hδβ ha hsep hw
  have hv' := distanceExpansion_time_valid hβ h.epsilon_pos h.radius_pos hδβ ha hsep hv
  by_cases hwv : w ≤ v
  · exact h.wassersteinOne_le hS hK hg hflow hcarrier ha hTb h₁b hβ hsmall
      hanchor hsep ⟨hw.1, hwv.trans hv.2⟩ hv q hD
  · have hvw : v ≤ w := le_of_not_ge hwv
    have hSR : ∀ t ∈ Ioo v w, ∀ (x : M) (ξ : TangentSpace I x),
        -2 * ricciTensor (S.base.metric t) x ξ ξ ≤
          deriv (fun z => (S.base.metric z).inner x ξ ξ) t := by
      intro t ht x ξ
      have ht' : t ∈ Ioo a b :=
        ⟨hv'.1.trans_lt ht.1, ht.2.trans_le (hw'.2.1.trans hTb)⟩
      have hh := metricDerivAt S hS ⟨t, hflow ht'⟩ x ξ ξ
      change HasDerivAt _ (-2 * metricRicciAt (S.base.metric t) x (vec2 ξ ξ)) t at hh
      simpa only [metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using hh.deriv.ge
    have hh := hK.wassersteinOne_two_poles_toReal_mono hg hv'.1 hvw hw'.2.1 hTb
      hw'.2.2 h₁b hSR p q
    have hbound : D ≤ distanceExpansionBound (Module.finrank ℝ E) Y D β :=
      (le_abs_self D).trans ((le_max_right _ _).trans (le_max_left _ _))
    exact hh.trans (hD.trans (mul_le_mul_of_nonneg_right hbound h.radius_pos.le))

end RicciFlow.Bamler.Structure
