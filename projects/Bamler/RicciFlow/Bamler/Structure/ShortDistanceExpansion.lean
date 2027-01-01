/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ShortHeatOverlap
import RicciFlow.Bamler.Structure.HeatOverlapToKernel
import RicciFlow.Bamler.Variance.KernelOverlapScaled

/-! # The short-step distance bound from actual transport and selfsimilarity -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Bamler.Structure

/-- The dimensionless short-step Wasserstein coefficient. -/
def shortDistanceExpansionBound (n : ℕ) (Y η A : ℝ) (D L : ℝ≥0) : ℝ :=
  let C := selfsimilarHeatTestConstant n A (weightedPotentialLowerConstant n (Y + 1))
  let c := shortHeatOverlapLower n Y η A D L / (2 * C)
  let U := shortHeatFirstKernelCoefficient n Y η L
  let V := shortHeatSecondKernelCoefficient n Y η D L
  let τ := η * (1 + (L : ℝ))
  2 * Real.sqrt (Hn n * τ) + Real.sqrt ((2 * V * (Hn n * τ) + 2 * U * (Hn n * τ)) / c)

theorem shortDistanceExpansionBound_pos (n : ℕ) (Y A : ℝ) {η : ℝ} (hη : 0 < η)
    (D L : ℝ≥0) : 0 < shortDistanceExpansionBound n Y η A D L := by
  have hH := Hn_pos n
  have hL : 0 < η * (1 + (L : ℝ)) := mul_pos hη (by positivity)
  unfold shortDistanceExpansionBound
  positivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual initial transport bound controls the later Wasserstein
distance on one short step, with all analytic inputs discharged. The
remaining numerical loss condition admits a uniform positive threshold. -/
theorem IsAlmostSelfsimilar.wassersteinOne_le_of_short_step_data
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T T₁ δ r Y η A Lerr s u w v : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (h₁b : T₁ ≤ b)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ η / 2)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (haw : a ≤ w) (hw₀ : w ≤ T) (hw₁ : w ≤ T₁) (huv : u ≤ v)
    (hav : a ≤ v) (hv₀ : v < T) (hv₁ : v < T₁)
    (hsub : Icc u v ⊆ Icc (splittingStart T η r) (splittingEnd T η r))
    (hσ : u - s = η * r ^ 2) (hΔ : w - u = η * r ^ 2)
    (hshort : v - s ≤ T - v) (hA : (T - u) / (u - s) ≤ A)
    (hgap₁ : η * r ^ 2 ≤ T₁ - v) (hLerr : v - u ≤ Lerr * r ^ 2)
    (D L : ℝ≥0) (hL₀ : T - w ≤ L * (w - u)) (hL₁ : T₁ - w ≤ L * (w - u))
    (q : M)
    (hD : (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK haw hw₀ hTb p)
      (conjugateKernelProbability S.base.metric K hK haw hw₁ h₁b q)).toReal ≤
        D * Real.sqrt (w - u))
    (hloss : selfsimilarHeatTestConstant (Module.finrank ℝ E) A
      (weightedPotentialLowerConstant (Module.finrank ℝ E) (Y + 1)) *
        shortHeatSecondKernelCoefficient (Module.finrank ℝ E) Y η D L *
          selfsimilarHeatOverlapError (Module.finrank ℝ E) Y η η A Lerr δ ≤
            shortHeatOverlapLower (Module.finrank ℝ E) Y η A D L / 2) :
    (riemannianWassersteinOne (S.base.metric v)
      (conjugateKernelProbability S.base.metric K hK hav hv₀.le hTb p)
      (conjugateKernelProbability S.base.metric K hK hav hv₁.le h₁b q)).toReal ≤
      r * shortDistanceExpansionBound (Module.finrank ℝ E) Y η A D L := by
  let n := Module.finrank ℝ E
  let d := (η * r ^ 2) ^ ((n : ℝ) / 2)
  let W := pointedNashEntropy S.base.metric K (T - r ^ 2) T p
  let B := weightedPotentialLowerConstant n (Y + 1)
  let C := selfsimilarHeatTestConstant n A B
  let c := shortHeatOverlapLower n Y η A D L / (2 * C)
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos h.radius_pos
  have hm : 0 < η * r ^ 2 := mul_pos hη.1 hr2
  have hd : 0 < d := Real.rpow_pos_of_pos hm _
  have hsu : s < u := sub_pos.mp (hσ ▸ hm)
  have hsv : s < v := hsu.trans_le huv
  have hA0 : 0 < A := (div_pos (sub_pos.mpr (huv.trans_lt hv₀)) (sub_pos.mpr hsu)).trans_le hA
  have hC : 0 < C := selfsimilarHeatTestConstant_pos n hA0
  have hc : 0 < c := div_pos (shortHeatOverlapLower_pos n Y η A D L) (mul_pos (by norm_num) hC)
  obtain ⟨hP, hU, hV⟩ := h.heat_overlap_and_kernel_bounds hS hK hg hflow hcarrier
    ha hTb h₁b hη hsmall hanchor haw hw₀ hw₁ huv hsub hσ hΔ hshort hA hgap₁ hLerr
    D L hL₀ hL₁ q hD hloss
  have hv : v ∈ Icc u v := ⟨huv, le_rfl⟩
  have hflow₀ : Ioo a T ⊆ J.regular := fun t ht => hflow ⟨ht.1, ht.2.trans_le hTb⟩
  have hcarrier₀ : Icc a T ⊆ J.carrier := fun t ht => hcarrier ⟨ht.1, ht.2.trans hTb⟩
  have hf (x : M) : -B ≤ kernelPotential S.base.metric K v T p x :=
    h.kernelPotential_ge hS hK hg ha hTb hflow₀ hcarrier₀ hη hsmall hanchor (hsub hv) x
  have hri : r ^ 2 ≤ T - a := by
    have hi : 1 ≤ δ⁻¹ := (one_le_inv₀ h.epsilon_pos).mpr h.epsilon_lt_one.le
    have hh := mul_le_mul_of_nonneg_right hi hr2.le
    dsimp only [splittingStart] at ha
    nlinarith only [hh, ha]
  have hW0 : W ≤ 0 := pointedNashEntropy_nonpos S hS hK hg hTb hflow₀ hcarrier₀ ⟨hr2, hri⟩ p
  have hαv : 1 ≤ (T - v) / (v - s) := (one_le_div (sub_pos.mpr hsv)).mpr hshort
  have hAv : (T - v) / (v - s) ≤ A := by
    apply (div_le_iff₀ (sub_pos.mpr hsv)).mpr
    have hh := (div_le_iff₀ (sub_pos.mpr hsu)).mp hA
    have hmul := mul_nonneg hA0.le (sub_nonneg.mpr huv)
    nlinarith only [hh, hmul, huv]
  have hcore := kernel_overlap_ge_of_heatTest hK hav hv₀ hTb hv₁ h₁b hsv hαv hAv
    (show 0 ≤ B from le_max_left _ _) hW0 p q hf hP
  change (shortHeatOverlapLower n Y η A D L / (2 * d)) / C ≤ _ at hcore
  have hoverlap : c / d ≤ ∫ x, K p T x v * K q T₁ x v ∂sliceVolume S.base.metric v := by
    calc
      _ = (shortHeatOverlapLower n Y η A D L / (2 * d)) / C := by dsimp only [c]; ring
      _ ≤ _ := hcore
  have hτ₀ : T - v ≤ (η * (1 + (L : ℝ))) * r ^ 2 := by
    rw [hΔ] at hL₀
    nlinarith only [hL₀, hΔ, huv]
  have hτ₁ : T₁ - v ≤ (η * (1 + (L : ℝ))) * r ^ 2 := by
    rw [hΔ] at hL₁
    nlinarith only [hL₁, hΔ, huv]
  have hSR : ∀ t ∈ Ioo a b, ∀ (x : M) (ξ : TangentSpace I x),
      -2 * ricciTensor (S.base.metric t) x ξ ξ ≤
        deriv (fun z => (S.base.metric z).inner x ξ ξ) t := by
    intro t ht x ξ
    have hh := metricDerivAt S hS ⟨t, hflow ht⟩ x ξ ξ
    change HasDerivAt _ (-2 * metricRicciAt (S.base.metric t) x (vec2 ξ ξ)) t at hh
    simpa only [metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using hh.deriv.ge
  obtain ⟨z, hz⟩ := hK.exists_isHnCenter hg hSR hav hv₀.le hTb p
  obtain ⟨z₁, hz₁⟩ := hK.exists_isHnCenter hg hSR hav hv₁.le h₁b q
  have hh := hz.wassersteinOne_le_of_scaled_kernel_overlap hK hav hv₀ hTb hv₁ h₁b hz₁
    h.radius_pos hd hτ₀ hτ₁ (hU v hv) (hV v hv) hc hoverlap
  convert hh using 1
  dsimp only [shortDistanceExpansionBound, c, C, B, n]
  ring

end RicciFlow.Bamler.Structure
