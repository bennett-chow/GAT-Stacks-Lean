/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialForceCutoff

/-! # Local first metric derivatives in the exponential equation -/

noncomputable section

open Filter Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)


open private forcedBounds forcedControl chart_control from SpatialForceControl
open private cutoff_data from SpatialForceCutoff
open private attain_triple field_contact scale_component from
  RicciFlow.Geometry.Flow.RicciFlow.NativeAffineBall
open private cutoff_component_bound from OriginalUniformContactSources
open private metric_derivative from RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerConnection
open private direction_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeUniformContact
open private fixed_trace_sum from RicciFlow.Geometry.Flow.RicciFlow.NativeCoerciveTrace

private theorem triple_bound (U V : Set E) (G : E → Bilin) (h : nativePositiveChart U G)
    (b : Frame) (L ρ : E → ℝ) (μ R K : ℝ) (he : nativeFrameCover U G)
    (hc : forcedControl U G b L μ) (hV : IsCompact V) (hu : V ⊆ U)
    (hρ : ∀ z ∈ V, ContDiffAt ℝ ∞ ρ z) (hi : ∀ z ∈ V, ρ z ≠ 0 → V ∈ 𝓝 z)
    (hr : ∀ z ∈ V, ∀ a : E, G z a a = 1 → ‖a‖ ≤ R) (hk : 1 ≤ K)
    (hb : ∀ z ∈ V, ∀ e : Frame, Matrix.of (fun i j => G z (e i) (e j)) = 1 →
      forcedBounds b e z G L ρ μ K) (z : E) (hz : z ∈ V)
    (a d v : E) (ha : G z a a = 1) (hd : G z d d = 1) (hv : G z v v = 1) :
    (ρ z * G z (nativeKahlerGamma G z v d) a) ^ 2 ≤ nativeTraceCeiling K := by
  let T := fun p => ∑ i, G p (b i) (b i)
  let A := nativeTraceWeight K
  have ht (p : E) (hp : p ∈ V) : ContinuousAt T p := by
    have hl (i) := h.1.2.1 p (hu hp) (b i) (b i)
    exact (fixed_trace_sum b p (fun i q => G q (b i) (b i)) hl Finset.univ).1.continuousAt
  have hk₀ : 0 ≤ K := zero_le_one.trans hk
  have hA : 0 ≤ A := by unfold A nativeTraceWeight; positivity
  obtain ⟨y, hy, u, w, t, h₁, h₂, h₃, hm⟩ := attain_triple U V G h hV hu R hr ρ T
    (fun p hp => (hρ p hp).continuousAt) ht A z hz a d v ha hd hv
  have ht₀ : 0 ≤ T z := by
    refine Finset.sum_nonneg fun i _ => ?_
    exact ((h.2 z (hu hz)).2 (b i) (b.ne_zero i)).le
  refine (le_add_of_nonneg_right (mul_nonneg hA ht₀)).trans ((hm z hz a d v ha hd hv).trans ?_)
  obtain ⟨e, he'⟩ := he y (hu hy)
  have hdata := hb y hy e he'
  by_cases hzero : ρ y = 0
  · have ht' : T y ≤ K := hdata.2.2.2.1
    have hbig : A * K ≤ nativeTraceCeiling K := by
      unfold nativeTraceCeiling
      exact le_add_of_nonneg_left
        (mul_nonneg (sq_nonneg K) (add_nonneg (by positivity) (mul_nonneg hA hk₀)))
    simp only [hzero, zero_mul, sq, zero_add]
    exact (mul_le_mul_of_nonneg_left ht' hA).trans hbig
  obtain ⟨hval, htop⟩ := field_contact U V G h hu ρ T A y hy (hi y hy hzero) u w t
    h₁ h₂ h₃ hm
  exact hc y (hu hy) e he' ρ K (hρ y hy) hk hdata u w t h₁ h₂ h₃ _ hval htop

/- The compact maximum and homogeneity argument of NativeAffineBall
works with the modified contact control, including zero vectors. -/
private theorem ball_bound (U : Set E) (G : E → Bilin) (b : Frame) (L : E → ℝ)
    (μ : ℝ) (h : nativePositiveChart U G) (he : nativeFrameCover U G)
    (hc : forcedControl U G b L μ) :
  ∀ (V : Set E) (ρ : E → ℝ) (R K : ℝ), IsCompact V → V ⊆ U →
    (∀ z ∈ V, ContDiffAt ℝ ∞ ρ z) → (∀ z ∈ V, ρ z ≠ 0 → V ∈ 𝓝 z) →
    (∀ z ∈ V, ∀ a : E, G z a a = 1 → ‖a‖ ≤ R) → 1 ≤ K →
    (∀ z ∈ V, ∀ e : Frame, Matrix.of (fun i j => G z (e i) (e j)) = 1 →
      forcedBounds b e z G L ρ μ K) →
    ∀ z ∈ V, ∀ a d v : E,
      (ρ z * G z (nativeKahlerGamma G z v d) a) ^ 2 ≤
        nativeTraceCeiling K * (G z a a * G z d d * G z v v) := by
  intro V ρ R K hV hu hρ hi hr hk hb z hz a d v
  have hs := (native_kahler_connection E U G h z (hu hz)).2.2.1
  have hp := (h.2 z (hu hz)).2
  by_cases ha : a = 0
  · simp [ha]
  by_cases hd : d = 0
  · simp [hd]
  by_cases hv : v = 0
  · rw [hs v d]
    simp [hv]
  exact scale_component (G z) (nativeKahlerGamma G z) hs (ρ z) (nativeTraceCeiling K)
    (triple_bound U V G h b L ρ μ R K he hc hV hu hρ hi hr hk hb z hz)
    a d v (hp a ha) (hp d hd) (hp v hv)

/-- Recover both components of the first derivative, using only
the corrected force and two-sided metric bounds on the compact set. -/
theorem spatial_forced_derivative (x : G) (b : Frame) (V : Set E) (ρ : E → ℝ)
    (μ R C : ℝ) : SpatialForcedDerivative x b V ρ μ R C := by
  unfold SpatialForcedDerivative
  intro c hv hsub hρ hi hμ hr _ hb
  obtain ⟨K, hk, hdata⟩ := cutoff_data b V ρ μ R C hv hρ hμ hr hb
  let B := Real.sqrt (nativeTraceCeiling K * (R * R * R))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨B + B, add_nonneg hB hB, ?_⟩
  intro Ω ho hp hc g W L hl horder z hz a d v ha hd hv'
  obtain ⟨G, hg, hpos, ctrl⟩ := chart_control μ hμ Ω ho hp hc x
  have he (p u w : E) : g p u w = G p u w := (hg p u w).symm
  have h₁ (p : E) (h : p ∈ V) (u : E) :
      ‖u‖ ^ 2 ≤ R * G p u u ∧ G p u u ≤ R * ‖u‖ ^ 2 := by
    rw [← he]
    exact horder p h u
  have hh : SpatialForceBounds V (fun y a d => G y a d) L μ R C := by
    have heq : (fun y a d => G y a d) = g := funext fun y => funext fun u =>
      funext fun w => (he y u w).symm
    rw [heq]
    exact hl
  have h₂ := hdata c.target G L hpos hsub hh h₁
  have hz' := hsub hz
  have frame := (native_chart_trace Ω ho hp hc x G hg).1
  have h₃ := ball_bound c.target G b L μ hpos frame (ctrl b) V ρ R K hv hsub hρ hi
    (fun p h => direction_bound R hr (G p) (h₁ p h)) hk h₂ z hz
  have h₄ (u : E) (h : ‖u‖ ≤ 1) : 0 ≤ G z u u ∧ G z u u ≤ R := by
    constructor
    · by_cases h₀ : u = 0
      · simp [h₀]
      exact ((hpos.2 z hz').2 u h₀).le
    · have hl' := pow_le_pow_left₀ (norm_nonneg u) h 2
      rw [one_pow] at hl'
      exact (h₁ z hz u).2.trans (mul_le_of_le_one_right (zero_le_one.trans hr) hl')
  have hm := (native_kahler_connection E c.target G hpos z hz').2.2.2.2.1
  have hsym : ∀ u w, G z u w = G z w u := hpos.1.2.2.1 z hz'
  simp only [he]
  rw [metric_derivative G z ((hpos.2 z hz').1.differentiableAt (by simp)), hm,
    hsym a (nativeKahlerGamma G z v d), mul_add]
  exact (abs_add_le _ _).trans (add_le_add
    (cutoff_component_bound K R _ _ _ _ hk hr (h₄ d hd) (h₄ a ha) (h₄ v hv') (h₃ d a v))
    (cutoff_component_bound K R _ _ _ _ hk hr (h₄ a ha) (h₄ d hd) (h₄ v hv') (h₃ a d v)))

end MMPCheck.Projective
end
