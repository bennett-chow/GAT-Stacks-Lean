/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Body.Rescaling

/-! Strict decrease of the actual spherical deck group in an original terminal body ball. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
  VolumeScales HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]

omit [ConnectedSpace M] in
/-- Comparing two model curvatures on one smooth four-ball costs at most the explicit
hyperbolic model growth. The actual ball volume cancels. -/
theorem logVolumeRatio_le_of_comparison_change (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) (y : M) {k k' s : ℝ} (hk : 0 ≤ k) (hk' : 0 ≤ k')
    (hk₁ : k ≤ 1) (hs : 0 < s) :
    logVolumeRatio g k y s ≤ logVolumeRatio g k' y s + 3*s := by
  have hpos {l : ℝ} (hl : 0 ≤ l) : 0 < modelVolume (-l) 4 s :=
    modelVolume_pos (by decide) hs ⟨hs.le,fun h => (not_lt_of_ge (neg_nonpos.mpr hl) h).elim⟩
  have hzero : 0 < modelVolume 0 4 s := by simpa using hpos (l := 0) le_rfl
  have h₁ := Real.log_le_log (hpos hk) (modelVolume_neg_le_euclidean_mul_exp 4 hk hk₁ hs.le)
  have hlow : modelVolume 0 4 s ≤ modelVolume (-k') 4 s := by
    rw [modelVolume_eq_hypRadVol_of_nonpos 0 4 s le_rfl,
      modelVolume_eq_hypRadVol_of_nonpos (-k') 4 s (neg_nonpos.mpr hk')]
    simp only [neg_zero, Real.sqrt_zero,neg_neg]
    apply mul_le_mul_of_nonneg_left _ (by positivity [euclideanUnitBallVolume_pos 4])
    apply intervalIntegral.integral_mono_on hs.le
      ((hyperbolicDen_continuous 0 _).intervalIntegrable _ _)
      ((hyperbolicDen_continuous _ _).intervalIntegrable _ _)
    intro t ht
    change hyperbolicSn 0 t ^ (4-1) ≤ hyperbolicSn (Real.sqrt k') t ^ (4-1)
    rw [show hyperbolicSn 0 t = t by simp [hyperbolicSn]]
    exact pow_le_pow_left₀ ht.1 (hyperbolicSn_ge_self (Real.sqrt_nonneg k') ht.1) (4-1)
  have h₂ := Real.log_le_log hzero hlow
  rw [Real.log_mul hzero.ne' (Real.exp_pos _).ne',Real.log_exp] at h₁
  norm_num at h₁
  rw [logVolumeRatio,logVolumeRatio,finrank_euclideanSpace_fin,
    Real.log_div (riemannianBall_volume_real_pos g hg y hs).ne' (hpos hk).ne',
    Real.log_div (riemannianBall_volume_real_pos g hg y hs).ne' (hpos hk').ne']
  linarith

/-- The child group has strictly smaller order. Both groups are those of actual marked
quotient approximations. The child's normalization may use a fresh curvature parameter δ
after rescaling, while the comparison parameter transported from its parent is b²δ. -/
theorem IsLabeledBodyCenter.child_order_lt (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hR : RicciBoundedBelow g (-3 * δ)) {x y : M} {i j β : ℕ} {Q Q' : RoundSphereQuotient E 3}
    (H : IsLabeledBodyCenter g hg δ x i Q)
    (hβ : IsGreatest {l : ℕ | Real.log (Nat.card Q.Γ) - δ ≤
      logVolumeRatio g δ x (dyadicRadius l / 4)} β)
    (hy : y ∈ riemannianBallOf g x (2 * dyadicRadius β))
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ dyadicRadius β / 8)
    (H' : IsLabeledBodyCenter (scaleMetric (b⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hb)) g)
      (hg.scaleMetric _ _) δ y j Q') : Nat.card Q'.Γ < Nat.card Q.Γ := by
  let G := scaleMetric (b⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hb)) g
  let hG : RiemannianMetricComplete G := hg.scaleMetric _ _
  let s := dyadicRadius j
  have hs : 0 < s := dyadicRadius_pos j
  have hs₁ : s ≤ 1 := dyadicRadius_antitone (Nat.zero_le j)
  have hT := H.terminal β hβ y hy
  have hR' : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ)*(-δ)) := by
    simpa [mul_neg] using hR
  have hm := logVolumeRatio_monotoneOn g hg hδ.le hR' y (mul_pos hb hs)
    (show 0 < dyadicRadius β / 8 by positivity [dyadicRadius_pos β])
    ((mul_le_of_le_one_right hb.le hs₁).trans hb')
  have hcmp := logVolumeRatio_le_of_comparison_change G hG y hδ.le
    (mul_nonneg (sq_nonneg b) hδ.le) hδ₁ hs
  rw [show logVolumeRatio G (b^2*δ) y s = _ from
    logVolumeRatio_blowup g y (by simp) hb hδ.le s] at hcmp
  have horder := (abs_lt.mp H'.order).1
  change -(δ/2) < logVolumeRatio G δ y s - Real.log (Nat.card Q'.Γ) at horder
  have hsmall : s ≤ δ/1024 := H'.small
  have hlog : Real.log (Nat.card Q'.Γ) < Real.log (Nat.card Q.Γ) := by
    linarith only [horder,hT,hm,hcmp,hsmall,hδ]
  have hp : 0 < (Nat.card Q'.Γ : ℝ) := by exact_mod_cast Nat.card_pos (α := Q'.Γ)
  have hq : 0 < (Nat.card Q.Γ : ℝ) := by exact_mod_cast Nat.card_pos (α := Q.Γ)
  exact_mod_cast (Real.log_lt_log_iff hp hq).mp hlog
end DifferentialGeometry.FourManifold
