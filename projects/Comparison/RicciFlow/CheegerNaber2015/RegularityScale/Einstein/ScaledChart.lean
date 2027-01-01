/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.CurvatureBound
import RicciFlow.CheegerNaber2015.HarmonicRadius.ChartDistance

/-! # Scale-invariant curvature and curvature radius on the middle of an Einstein chart -/

noncomputable section
open Set Metric Manifold
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.HarmonicRadius

universe u
variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))]
local notation "E" => Coordinates n

/-- A unit-free interior estimate. The Einstein equation is required only on the image
of the input chart. Both curvature and the Einstein constant scale as inverse length squared. -/
theorem exists_curvature_bound_on_einstein_chart (m L N : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (p : M) (r c : ℝ)
      (φ : OpenPartialHomeomorph (Coordinates n) M), IsEllipticChart g m L p r φ →
      HasEinsteinConstantOn g (φ '' ball 0 r) c → |c| * r ^ 2 ≤ N →
      ∀ y ∈ φ '' ball 0 (r / 2), riemannCurvatureNorm g y ≤ C / r ^ 2 := by
  obtain ⟨D, hD, hbound⟩ := exists_curvature_bound_of_unit_einstein_chart.{u} (n := n) m L N
  refine ⟨4 * D, by positivity, ?_⟩
  intro M _ _ _ _ _ g p r c φ h hE hc y hy
  obtain ⟨b, hb, rfl⟩ := hy
  let t := r / 2
  have hr := h.chart.radius_pos
  have ht : 0 < t := half_pos hr
  have hmap (z : E) (hz : z ∈ ball 0 1) : t • z + b ∈ ball 0 r := by
    rw [mem_ball_zero_iff]
    apply (norm_add_le _ _).trans_lt
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have htz : t * ‖z‖ < t := mul_lt_of_lt_one_right ht (mem_ball_zero_iff.mp hz)
    dsimp [t] at htz ⊢
    linarith [mem_ball_zero_iff.mp hb]
  let ψ := precomposeSimilarity φ t ht b
  have hψ := h.similarity t ht b zero_lt_one (by dsimp [t]; linarith) hmap
  have him : ψ '' ball 0 1 ⊆ φ '' ball 0 r := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨t • z + b, hmap z hz, rfl⟩
  have hsc := (hE.mono him).scaleMetric (sq_pos_of_pos (inv_pos.mpr ht))
  have hc' : |c / (t⁻¹ ^ 2)| ≤ N := by
    rw [div_eq_mul_inv, ← inv_pow, inv_inv, abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le (half_lt_self hr).le 2)
      (abs_nonneg c)).trans hc
  have hcurv := hbound _ _ ψ _ hψ hsc hc'
  rw [riemannCurvatureNorm_scaleMetric g t⁻¹ (inv_pos.mpr ht), inv_inv] at hcurv
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
  dsimp [t] at hcurv
  nlinarith

/-- A controlled Einstein chart supplies an actual curvature-scale bound throughout
the intrinsic ball used to define (1.7). -/
theorem exists_regularityScale_bound_of_einstein_chart {m : ℝ} (hm : 0 < m) (L N : ℝ) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (p : M) (r c : ℝ) (φ : OpenPartialHomeomorph E M),
      IsEllipticChart g m L p r φ → r ≤ 1 → HasEinsteinConstantOn g (φ '' ball 0 r) c →
        |c| * r ^ 2 ≤ N → b * r ≤ regularityScale g p := by
  obtain ⟨C, hC, hbound⟩ := exists_curvature_bound_on_einstein_chart.{u} (n := n) m L N
  let b := min 1 (min (m / 2) (1 / (C + 1)))
  have hb : 0 < b := lt_min zero_lt_one (lt_min (half_pos hm) (by positivity))
  have hb1 : b ≤ 1 := min_le_left ..
  have hbm : b ≤ m / 2 := (min_le_right ..).trans (min_le_left ..)
  have hbC : b ≤ 1 / (C + 1) := (min_le_right ..).trans (min_le_right ..)
  have hscale : C * b ^ 2 ≤ 1 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < C + 1)).mp hbC
    have hb2 : b ^ 2 ≤ b := by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hb1)]
    nlinarith [mul_le_mul_of_nonneg_left hb2 hC.le]
  refine ⟨b, hb, hb1, ?_⟩
  intro M _ _ _ _ _ g p r c φ H hr1 hE hc
  have hr := H.chart.radius_pos
  apply (le_regularityScale_iff g p (mul_pos hb hr)).mpr
  refine ⟨(mul_le_mul_of_nonneg_right hb1 hr.le).trans (by simpa only [one_mul] using hr1), ?_⟩
  intro y hy
  have hx : riemannianEDistOf g (φ 0) y < ENNReal.ofReal ((r / 2) * m) := by
    rw [H.chart.center]
    apply (show riemannianEDistOf g p y < ENNReal.ofReal (b * r) from hy).trans_le
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hbm hr.le).trans_eq (by ring))
  obtain ⟨him, _⟩ := H.chart.mem_image_and_edist_symm_of_edist_lt H.ellipticity 0
    (half_pos hr) (by simpa only [norm_zero, zero_add] using half_lt_self hr) hx
  apply (hbound g p r c φ H hE hc y him).trans
  apply (div_le_div_iff₀ (sq_pos_of_pos hr) (sq_pos_of_pos (mul_pos hb hr))).mpr
  rw [mul_pow, ← mul_assoc, one_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hscale (sq_nonneg r)

end DifferentialGeometry.HarmonicRadius
