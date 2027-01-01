/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.GoodScales.Scaling
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.LocalBallRatio

/-! Global noncollapse (8.65) and its persistence through all generations of a bubble tree. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure
local notation "E" => EuclideanSpace ℝ (Fin 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The lower volume growth used in every rescaled body, at all centers simultaneously. -/
def HasFourVolumeLowerBound (g : SmoothRiemannianMetric (𝓡 4) M) (v : ℝ) : Prop :=
  ∀ x : M, ∀ r : ℝ, 0 < r → r ≤ 1 →
    v * r ^ 4 ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g x r)

/-- A change to any smaller unit preserves the same coefficient in the fourth-power lower bound. -/
theorem HasFourVolumeLowerBound.blowup {g : SmoothRiemannianMetric (𝓡 4) M} {v b : ℝ}
    (H : HasFourVolumeLowerBound g v) (hb : 0 < b) (hb₁ : b ≤ 1) :
    HasFourVolumeLowerBound (scaleMetric (b⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hb)) g) v := by
  intro x r hr hr₁
  have h := H x (b*r) (mul_pos hb hr) ((mul_le_of_le_one_right hb.le hr₁).trans hb₁)
  rw [volume_real_blowup_ball g x hb,finrank_euclideanSpace_fin]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (pow_nonneg (inv_nonneg.mpr hb.le) _))
  apply le_of_eq; field_simp

/-- The diameter and total volume hypotheses in Theorem 8.63 imply (8.65) for all original
balls of radius at most one. The same number works everywhere on every admissible manifold. -/
theorem exists_four_volume_lower_bound_of_diameter {v D : ℝ} (hv : 0 < v) (hD : 0 ≤ D) :
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
      (_hg : RiemannianMetricComplete g), RicciBoundedBelow g (-3) →
      (∀ x y : M, (riemannianEDistOf g x y).toReal ≤ D) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real univ → HasFourVolumeLowerBound g v₀ := by
  let R := D+1
  have hR : 0 < R := by dsimp [R]; linarith
  let C := Real.exp (-(3*R)) / (2*R)^4
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C*v,mul_pos hC hv,?_⟩
  intro M _ _ _ _ _ _ _ g hg hRic hdiam
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol x r hr hr₁
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  let μ := riemannianVolumeMeasure (𝓡 4) M g
  have hball : riemannianBallOf g x R = univ := by
    apply Set.eq_univ_of_forall
    intro y
    change riemannianEDistOf g x y < ENNReal.ofReal R
    rw [← ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top _ _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hR.le]
    exact (hdiam x y).trans_lt (by dsimp [R]; linarith)
  have hbg := riemannianBallOf_volume_ratio_ge_of_ricci_lower g hg x (q := 1) (R := R) zero_le_one
    hr (hr₁.trans (by dsimp [R]; linarith)) (fun y _ z => by simpa using hRic y z)
  change ENNReal.ofReal (Real.exp (-(1 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) *
    (r / (2*R))^Module.finrank ℝ E) * μ (riemannianBallOf g x R) ≤ μ (riemannianBallOf g x r) at hbg
  rw [hball,finrank_euclideanSpace_fin] at hbg
  have he : Real.exp (-(1 * ((4 - 1 : ℕ) : ℝ) * R)) * (r/(2*R))^4 = C*r^4 := by
    norm_num [C,div_pow]; ring
  rw [he] at hbg
  have hfin := (riemannianBallOf_volume_model_comparison g hg (-1) (by simpa using hRic) x
    hr le_rfl (by norm_num)).2.trans_lt ENNReal.ofReal_lt_top
  have h := ENNReal.toReal_mono hfin.ne hbg
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hC.le (pow_nonneg hr.le _))] at h
  change C*r^4*μ.real univ ≤ μ.real (riemannianBallOf g x r) at h
  calc
    _ = C*r^4*v := by ring
    _ ≤ C*r^4*μ.real univ := mul_le_mul_of_nonneg_left hvol (by positivity)
    _ ≤ _ := h
end DifferentialGeometry.FourManifold
