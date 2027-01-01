/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeComparison
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.TangentComparisons

/-! # Integrating the good-time estimate across an entire slab

In a weak tangent comparison there are both missing and exceptional times.
Their combined outer measure suffices for integral convergence. No
jointly time-measurable choice of ambient embeddings or couplings is needed.
-/
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace BryantBlueprint.SphericalEnd
noncomputable section

/-- An everywhere bound together with an improved bound outside a small
set controls the integral. The discarded set need not be measurable. -/
theorem abs_slabIntegral_sub_le_of_outer_budget {K E : Set ℝ} (hK : MeasurableSet K)
    (hKf : volume K < ∞) {B δ v : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hv : 0 ≤ v)
    (hvol : volume E ≤ ENNReal.ofReal v) {f g : ℝ → ℝ}
    (hf : IntegrableOn f K) (hg : IntegrableOn g K)
    (hall : ∀ t ∈ K, |f t - g t| ≤ B) (hgood : ∀ t ∈ K, t ∉ E → |f t - g t| ≤ δ) :
    |(∫ t in K, f t) - ∫ t in K, g t| ≤ δ * volume.real K + B * v := by
  let V := K ∩ toMeasurable volume E
  have hVm : MeasurableSet V := hK.inter (measurableSet_toMeasurable _ _)
  have hVK : V ⊆ K := inter_subset_left
  have hVf : volume V < ∞ := (measure_mono hVK).trans_lt hKf
  have hVv : volume.real V ≤ v := by
    have hi : volume V ≤ ENNReal.ofReal v :=
      (measure_mono (show V ⊆ toMeasurable volume E from inter_subset_right)).trans
        ((measure_toMeasurable E).le.trans hvol)
    simpa [Measure.real, ENNReal.toReal_ofReal hv] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
  let d := fun t => f t - g t
  have hdi : IntegrableOn d K := hf.sub hg
  have h₁ : |∫ t in K \ V, d t| ≤ δ * volume.real K := by
    have h := norm_setIntegral_le_of_norm_le_const
      (μ := volume) (f := d) ((measure_mono (sdiff_subset : K \ V ⊆ K)).trans_lt hKf)
      (C := δ) (fun x hx => hgood x hx.1 fun he => hx.2 ⟨hx.1, subset_toMeasurable _ _ he⟩)
    exact h.trans (mul_le_mul_of_nonneg_left (measureReal_mono sdiff_subset hKf.ne) hδ)
  have h₂ : |∫ t in V, d t| ≤ B * v :=
    (norm_setIntegral_le_of_norm_le_const (f := d) hVf (fun t ht => hall t (hVK ht))).trans
      (mul_le_mul_of_nonneg_left hVv hB)
  rw [← integral_sub hf hg]
  change |∫ t in K, d t| ≤ _
  have hsplit := setIntegral_sdiff hVm hdi hVK
  rw [show (∫ t in K, d t) = (∫ t in K \ V, d t) + ∫ t in V, d t by linarith]
  exact (abs_add_le ..).trans (add_le_add h₁ h₂)

open Bamler MetricFlow
universe u v

/-- A comparison estimates true slab observations from their intrinsic
values at good times. Radii bound the actual transport, while a separate
budget accounts for parameter times absent from the ambient domain. -/
theorem abs_slabIntegral_sub_le_of_admissibleComparison
    {ι : Type*} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A J K : Set ℝ}
    {C : Correspondence.{u, v} F A} {i j : ι}
    {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow}
    {r v M : ℝ} (D : C.AdmissibleComparison i j μ ν J r)
    (hK : MeasurableSet K) (hKf : volume K < ∞) (hv : 0 ≤ v)
    (habsent : volume (K \ A) ≤ ENNReal.ofReal v)
    (φ : ℝ →ᵇ ℝ) {L : ℝ≥0} (hφ : LipschitzWith L φ) (c : ℝ → ℝ)
    (hM : 0 ≤ M) (hc : ∀ t ∈ K, |c t| ≤ M) {f g : ℝ → ℝ}
    (hf : IntegrableOn f K) (hg : IntegrableOn g K)
    (hfB : ∀ t ∈ K, |f t| ≤ ‖φ‖) (hgB : ∀ t ∈ K, |g t| ≤ ‖φ‖)
    (hleft : ∀ (t : (A \ D.exceptional : Set ℝ)), (t : ℝ) ∈ K →
      f t = pairDistanceProbe φ (c t) (μ.probability (C.leftTime i j (D.commonTime t))))
    (hright : ∀ (t : (A \ D.exceptional : Set ℝ)), (t : ℝ) ∈ K →
      g t = pairDistanceProbe φ (c t) (ν.probability (C.rightTime i j (D.commonTime t)))) :
    |(∫ t in K, f t) - ∫ t in K, g t| ≤
      (2 * (L : ℝ) * M * r) * volume.real K + (2 * ‖φ‖) * (v + r ^ 2) := by
  let E := (K \ A) ∪ D.exceptional
  have hvol : volume E ≤ ENNReal.ofReal (v + r ^ 2) := by
    rw [ENNReal.ofReal_add hv (sq_nonneg _)]
    exact (measure_union_le _ _).trans (add_le_add habsent D.volume_le)
  apply abs_slabIntegral_sub_le_of_outer_budget hK hKf (by positivity)
      (by have := D.positive; positivity) (by positivity) hvol hf hg
  · exact fun t ht => (abs_sub _ _).trans (by linarith [hfB t ht, hgB t ht])
  · intro t ht hE
    have hA : t ∈ A := by
      by_contra hn
      exact hE (Or.inl ⟨ht, hn⟩)
    let s : (A \ D.exceptional : Set ℝ) := ⟨t, hA, fun he => hE (Or.inr he)⟩
    rw [hleft s ht, hright s ht]
    apply (abs_pairDistanceProbe_sub_le_of_admissibleComparison D s φ hφ (c t)).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc t ht) (by positivity)) D.positive.le

end
end BryantBlueprint.SphericalEnd
