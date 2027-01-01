/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRegularRowTest
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedCapped

/-! # One-sided metric distortion for genuine regularly tracked endpoints of a weak round tangent -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology NNReal ENNReal
namespace BryantBlueprint
open SphericalEnd
universe u
variable {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- A single measurable full set of negative times supports the metric
markings for all subsequent choices of charts, endpoints and tests. -/
theorem exists_measurable_round_marked_times (hq : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry V) :
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Iio 0 ∧ volume (Iio 0 \ S) = 0 ∧
      ∀ t ∈ S, Nonempty (RoundSliceMarking V t) := by
  have h := ae_iff.mp (ae_nonempty_roundSliceMarking hq e)
  obtain ⟨N,hN,hNm,hNz⟩ := exists_measurable_superset_of_null h
  refine ⟨Iio 0 \ N,measurableSet_Iio.diff hNm,sdiff_subset,measure_mono_null ?_ hNz,?_⟩
  · intro x h
    by_contra hn
    exact h.2 ⟨h.1,hn⟩
  · intro t ht
    by_contra hh
    exact ht.2 (hN (fun hf => hh (hf ht.1)))

/-- The actual slice distance when both regular endpoints are tracked. -/
def regularTrackDistance (φ ψ : V.flow.RegularChart) (p : φ.Carrier) (q : ψ.Carrier) (t : ℝ) :
    ℝ := by
  classical
  exact if h : t ∈ φ.times ∧ t ∈ ψ.times then dist (φ.slice ⟨t,h.1⟩ p) (ψ.slice ⟨t,h.2⟩ q) else 0

theorem regularTrackDistance_eq (φ ψ : V.flow.RegularChart) (p : φ.Carrier) (q : ψ.Carrier) {t : ℝ}
    (hφ : t ∈ φ.times) (hψ : t ∈ ψ.times) :
    regularTrackDistance φ ψ p q t = dist (φ.slice ⟨t,hφ⟩ p) (ψ.slice ⟨t,hψ⟩ q) := by
  simp [regularTrackDistance,hφ,hψ]

/-- Capped distances at two genuine tracked endpoints satisfy the one-sided
linear estimate uniformly on each common compact interior slab. Only the
earlier time needs a distance marking. -/
theorem regularTrackDistance_backward_linear_capped (hq : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry V) {H : ℝ≥0} (hV : V.flow.IsHConcentrated H)
    (hI : V.times.OrdConnected) (hl : ∀ t ∈ V.times, ∃ r ∈ V.times, r < t)
    (φ ψ : V.flow.RegularChart) (p : φ.Carrier) (q : ψ.Carrier) {a b c d t₀ : ℝ}
    (hb : b ≤ 0) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hφ : Icc a b ⊆ φ.times) (hψ : Icc a b ⊆ ψ.times)
    (ht₀ : t₀ ∈ Ioo a b) (θ₀ : RoundSliceMarking V t₀) {B : ℝ} (hB : 0 < B)
    (hR : B ≤ sliceRadius ⟨d, hdb.trans_le hb⟩ * (Real.pi / 4)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc c d, ∀ T ∈ Icc c d, s ≤ T →
      Nonempty (RoundSliceMarking V s) →
      min (regularTrackDistance φ ψ p q s) B ≤
        min (regularTrackDistance φ ψ p q T) B + C*(T-s) := by
  obtain ⟨P⟩ := nonempty_roundNormingProfiles hB
  obtain ⟨C₁,h₁,hp⟩ := regularChart_uniform_round_row_error hq e hV hI hl φ p hb hac hcd hdb
    hφ ht₀ θ₀ hB.le P
  obtain ⟨C₂,h₂,hq'⟩ := regularChart_uniform_round_row_error hq e hV hI hl ψ q hb hac hcd hdb
    hψ ht₀ θ₀ hB.le P
  refine ⟨C₁+C₂,add_nonneg h₁ h₂,fun s hs T hT hst ⟨θ⟩ => ?_⟩
  rcases hst.eq_or_lt with rfl | hst
  · simp
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac.le hdb.le
  let S : V.times := ⟨s,θ.mem⟩
  let Tt : V.times := ⟨T,φ.times_subset (hφ (hsub hT))⟩
  let u := φ.slice ⟨s,hφ (hsub hs)⟩ p
  let v := ψ.slice ⟨s,hψ (hsub hs)⟩ q
  let u' := φ.slice ⟨T,hφ (hsub hT)⟩ p
  let v' := ψ.slice ⟨T,hψ (hsub hT)⟩ q
  have hr : B ≤ sliceRadius ⟨s,θ.neg⟩ * (Real.pi/4) :=
    hR.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith only [hs.2]))
      (by positivity))
  obtain ⟨ξ,c₁,c₂,m,hc,hn⟩ := θ.exists_observed_norms_capped P hB hr u v
  let U := θ.observed P c₁ c₂ m ξ
  have hU := θ.observed_lipschitz P hc m ξ
  have hi (y : V.flow.Slice Tt) : Integrable U (V.flow.kernel S Tt hst.le y) := by
    let : IsProbabilityMeasure (V.flow.kernel S Tt hst.le y) :=
      (V.flow.kernelProbability S Tt hst.le y).property
    exact Integrable.of_bound hU.continuous.measurable.aestronglyMeasurable _
      (ae_of_all _ (θ.observed_abs_le P hc m ξ le_rfl))
  have hpu := abs_le.mp (hp s T hs hT hst θ hc m ξ)
  have hqv := abs_le.mp (hq' s T hs hT hst θ hc m ξ)
  have h := capped_dist_le_of_heat_endpoint_errors V.flow S Tt hst u v u' v' U hU hi
    B (C₁*(T-s)) (C₂*(T-s)) hn (by linarith only [hpu.2]) (by linarith only [hqv.1])
    (add_nonneg (mul_nonneg h₁ (sub_nonneg.mpr hst.le)) (mul_nonneg h₂ (sub_nonneg.mpr hst.le)))
  rw [regularTrackDistance_eq φ ψ p q (hφ (hsub hs)) (hψ (hsub hs)),
    regularTrackDistance_eq φ ψ p q (hφ (hsub hT)) (hψ (hsub hT)),add_mul]
  exact h

end BryantBlueprint
