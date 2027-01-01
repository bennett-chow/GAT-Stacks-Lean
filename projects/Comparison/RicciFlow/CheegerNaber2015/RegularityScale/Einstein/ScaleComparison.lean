/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.ScaledChart

/-! # The curvature scale compared to the extended harmonic radius on Einstein regions -/

noncomputable section
open Set Metric Manifold
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.HarmonicRadius

universe u
variable {n : ℕ}
local notation "E" => Coordinates n

/-- The ambient upper-radius bound for the entire open coordinate ball. -/
theorem IsEllipticChart.image_ball_subset_riemannianBall
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 n) ∞ M]
    {g : SmoothRiemannianMetric (𝓡 n) M} {p : M} {φ : OpenPartialHomeomorph E M}
    {m L r : ℝ} (h : IsEllipticChart g m L p r φ) (hL : 0 < L) :
    φ '' ball 0 r ⊆ riemannianBallOf g p (L * r) := by
  rintro _ ⟨z, hz, rfl⟩
  change riemannianEDistOf g p (φ z) < _
  rw [← h.chart.center]
  apply (h.chart.edist_map_le h.ellipticity (mem_ball_self h.chart.radius_pos) hz).trans_lt
  rw [edist_dist, dist_zero_left, ← ENNReal.ofReal_mul hL.le]
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hL h.chart.radius_pos)).mpr
    (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hL)

variable [NeZero (Module.finrank ℝ (Coordinates n))]

/-- For a fixed positive cap, a single intrinsic Einstein neighborhood of the center
suffices for comparison with the extended supremum of all valid chart radii. -/
theorem exists_regularityScale_ge_ellipticHarmonicRadius
    {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (N : ℝ) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (p : M) (R c : ℝ), 0 < R → R ≤ 1 →
      HasEinsteinConstantOn g (riemannianBallOf g p (L * R)) c → |c| * R ^ 2 ≤ N →
      ENNReal.ofReal b * min (ENNReal.ofReal R) (ellipticHarmonicRadius g m L p) ≤
        ENNReal.ofReal (regularityScale g p) := by
  obtain ⟨b, hb, hb1, hbound⟩ :=
    exists_regularityScale_bound_of_einstein_chart.{u} (n := n) hm L N
  refine ⟨b, hb, hb1, ?_⟩
  intro M _ _ _ _ _ g p R c hR hR1 hE hc
  let σ := min (ENNReal.ofReal R) (ellipticHarmonicRadius g m L p)
  have hfin : σ ≠ ⊤ := ((min_le_left ..).trans_lt ENNReal.ofReal_lt_top).ne
  have hσ : ENNReal.ofReal σ.toReal = σ := ENNReal.ofReal_toReal hfin
  have hRσ : σ.toReal ≤ R := by
    have := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr
      (show σ ≤ ENNReal.ofReal R from min_le_left ..)
    simpa only [ENNReal.toReal_ofReal hR.le] using this
  change ENNReal.ofReal b * σ ≤ _
  rw [← hσ, ← ENNReal.ofReal_mul hb.le]
  apply ENNReal.ofReal_le_ofReal
  by_contra! hbad
  have hlt : regularityScale g p / b < σ.toReal :=
    (div_lt_iff₀ hb).mpr (by simpa only [mul_comm] using hbad)
  obtain ⟨r, hrlo, hrσ⟩ := exists_between hlt
  have hr : 0 < r := (div_nonneg (regularityScale_nonneg g p) hb.le).trans_lt hrlo
  have hrR := hrσ.le.trans hRσ
  have hrh : ENNReal.ofReal r < σ := by
    rw [← hσ]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mpr hrσ
  obtain ⟨φ, H⟩ := hasEllipticChart_of_lt_radius hr (hrh.trans_le (min_le_right ..))
  have him : φ '' ball 0 r ⊆ riemannianBallOf g p (L * R) := by
    intro y hy
    exact (H.image_ball_subset_riemannianBall hL hy).trans_le
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrR hL.le))
  have hbr := hbound g p r c φ H (hrR.trans hR1) (hE.mono him)
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrR 2) (abs_nonneg c)).trans hc)
  exact (not_lt_of_ge hbr) (by simpa only [mul_comm] using (div_lt_iff₀ hb).mp hrlo)

/-- Below dimension 1000 the entrywise condition of (2.10) gives this comparison for
the harmonic radius in the published definition. -/
theorem exists_regularityScale_ge_harmonicRadius_of_dim_lt (hn : n < 1000) (N : ℝ) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (p : M) (R c : ℝ), 0 < R → R ≤ 1 →
      HasEinsteinConstantOn g (riemannianBallOf g p (Real.sqrt (1 + (n : ℝ) / 1000) * R)) c →
      |c| * R ^ 2 ≤ N → ENNReal.ofReal b * min (ENNReal.ofReal R) (harmonicRadius g p) ≤
        ENNReal.ofReal (regularityScale g p) := by
  have hm : 0 < Real.sqrt (1 - (n : ℝ) / 1000) := by
    apply Real.sqrt_pos.mpr
    have hn' : (n : ℝ) < 1000 := by exact_mod_cast hn
    linarith
  have hL : 0 < Real.sqrt (1 + (n : ℝ) / 1000) := by positivity
  obtain ⟨b, hb, hb1, H⟩ := exists_regularityScale_ge_ellipticHarmonicRadius.{u} (n := n) hm hL N
  refine ⟨b, hb, hb1, ?_⟩
  intro M _ _ _ _ _ g p R c hR hR1 hE hc
  simpa only [ellipticHarmonicRadius_eq_of_dim_lt g hn] using H g p R c hR hR1 hE hc

end DifferentialGeometry.HarmonicRadius
