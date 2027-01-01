/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckParameters.Tighten

/-! Alignment on the correction collar with independently prescribed chart and lift tolerances. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {p : M} {Q : RoundSphereQuotient V 3}
  {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}

theorem IsMarkedC1RoundShellApproximation.restrict_band {a b c d ε : ℝ}
    (H : IsMarkedC1RoundShellApproximation Q g p a b ε e) (hl : a ≤ c) (hr : d ≤ b) :
    IsMarkedC1RoundShellApproximation Q g p c d ε e := by
  have hs : roundShell Q c d ⊆ roundShell Q a b := fun _ hx => ⟨hl.trans hx.1,hx.2.trans hr⟩
  exact ⟨⟨hs.trans H.source,H.metric,fun z hz => H.forward z (hs hz),
    fun x hx hx' => H.capture x (hl.trans hx) (hx'.trans hr)⟩,
    fun x hx hx' => H.cartesian x (hl.trans hx) (hx'.trans hr)⟩

theorem common_dyadic_metric (g : SmoothRiemannianMetric (𝓡 4) M) {s : ℝ} (hs : 0 < s) :
    scaleMetric ((2:ℝ)⁻¹^2) (by norm_num)
      (scaleMetric ((s/2)⁻¹^2) (sq_pos_of_pos (inv_pos.mpr (half_pos hs))) g) =
      scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x u v
  simp only [scaleMetric_inner]; field_simp

/-- The cutoff construction uses the fixed lifted Euclidean band from 9/16 to 7/8. -/
def dyadicCorrectionBand : Set V := (fun x : V => ‖x‖) ⁻¹' Icc (9 / 16) (7 / 8)

/-- For a prescribed compact overlap and displacement tolerance, one can take the raw
chart accuracy below any prescribed positive number while retaining the corresponding
sharp Hessian estimate on the actual lifted transition. -/
theorem exists_small_dyadic_alignment (Q D : RoundSphereQuotient.{0, 0} V 3)
    {η β : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 32) (hβ : 0 < β) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ β ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M]
      [IsManifold (𝓡 4) ∞ M] (g : SmoothRiemannianMetric (𝓡 4) M) (p : M) (s : ℝ) (hs : 0 < s)
      (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞)
      (e' : PartialDiffeomorph J (𝓡 4) (positiveRadius × D.Q) M ∞),
      IsMarkedC1RoundShellApproximation Q (scaleMetric (s⁻¹ ^ 2)
        (sq_pos_of_pos (inv_pos.mpr hs)) g) p (1/4) 3 ε e →
      IsMarkedC1RoundShellApproximation D (scaleMetric ((s/2)⁻¹ ^ 2)
        (sq_pos_of_pos (inv_pos.mpr (half_pos hs))) g) p (1/4) 3 ε e' →
      ∃ (A : V ≃ₗᵢ[ℝ] V) (F : V → V), IsAlignedShellTransition Q D e
        (rescaledRoundShellMap D e' (s := 2) (by norm_num)) (17/32) (29/32)
        dyadicCorrectionBand η (2*ε) A F := by
  let K : Set V := {x | 17/32 ≤ ‖x‖} ∩ closedBall 0 (29/32)
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const continuous_norm)
  have hK (x : V) : x ∈ K ↔ ‖x‖ ∈ Icc (17/32) (29/32) := by simp [K]
  have hu : K ⊆ openCartesianAnnulus (1/2) (15/16) := by
    intro x hx
    obtain ⟨hl,hr⟩ := (hK x).mp hx
    exact ⟨by linarith,by linarith⟩
  obtain ⟨t,ht,H⟩ := exists_aligned_original_dyadic_shell_transition Q D (by norm_num) (by norm_num)
    (by norm_num) hk hu hη
  let ε := min (min β t) (1/8)
  have hε : 0 < ε := lt_min (lt_min hβ ht) (by norm_num)
  have hε' : ε ≤ t := (min_le_left ..).trans (min_le_right ..)
  have hε'' : ε ≤ 1/8 := min_le_right ..
  refine ⟨ε,hε,(min_le_left ..).trans (min_le_left ..),?_⟩
  intro M top ch sm g p s hs e e' h₁ h₂
  obtain ⟨A,F,h⟩ := H M g p s hs e e'
    ((h₁.restrict_band (by norm_num) (by norm_num)).mono hε')
    ((h₂.restrict_band (by norm_num) (by norm_num)).mono hε')
  refine ⟨A,F,?_⟩
  have hG := h₂.rescaled (by norm_num) hε (s := 2) (by norm_num)
  rw [common_dyadic_metric g hs] at hG
  apply h.tighten (h₁.mono (by linarith)) hG (by norm_num) (by norm_num) (by linarith)
  · intro x hx
    exact hu ((hK x).mpr ⟨hx.1.le,hx.2.le⟩)
  · rintro x ⟨hx,hy⟩
    exact ⟨by linarith,by linarith⟩
  · intro x hx
    have hc := (h.close x ((hK x).mpr ⟨hx.1.le,hx.2.le⟩)).1
    have hN := abs_norm_sub_norm_le (F x) (A x)
    rw [A.norm_map] at hN
    obtain ⟨hF,hF'⟩ := abs_lt.mp (hN.trans_lt hc)
    have hoo : 17/32 < ‖x‖ ∧ ‖x‖ < 29/32 := hx
    exact ⟨by linarith,by linarith⟩
  · intro x hx
    have hoo : 9/16 ≤ ‖x‖ ∧ ‖x‖ ≤ 7/8 := hx
    exact (hK x).mpr ⟨by linarith,by linarith⟩

end DifferentialGeometry.FourManifold
