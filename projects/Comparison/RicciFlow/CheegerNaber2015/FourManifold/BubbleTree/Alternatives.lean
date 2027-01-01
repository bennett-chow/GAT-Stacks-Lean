/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.BubbleTree.TrivialLeaf

/-! The two alternatives for an original labeled body ball and pinching along its neck scales. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
  VolumeScales HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

/-- Every order-one labeled model is uniformly regular throughout its entire original ball.
A larger order gives a genuine greatest terminal index. Both thresholds are uniform. -/
theorem exists_labeled_body_alternative :
    ∃ τ r : ℝ, 0 < τ ∧ 0 < r ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
      (hg : RiemannianMetricComplete g) (x : M) (i : ℕ) (Q : RoundSphereQuotient.{0,0} E 3),
      ∀ δ : ℝ, 0 < δ → δ ≤ τ → (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3*δ) →
      IsLabeledBodyCenter g hg δ x i Q →
      (Nat.card Q.Γ = 1 ∧ ∀ y ∈ riemannianClosedBallOf g x (dyadicRadius i),
        HasEllipticChart g (1/2) 2 y (r * dyadicRadius i)) ∨
      (1 < Nat.card Q.Γ ∧ ∃ β, IsGreatest {l : ℕ | Real.log (Nat.card Q.Γ) - δ ≤
        logVolumeRatio g δ x (dyadicRadius l / 4)} β) := by
  obtain ⟨t,r,ht,hr,H⟩ := exists_uniform_charts_on_trivial_quotient
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min t (Real.log 2 / 2),r,lt_min ht (half_pos htwo),hr,?_⟩
  intro M _ _ _ _ _ _ _ g hg x i Q δ hδ hδτ hRic hlabel
  by_cases hQ : Nat.card Q.Γ = 1
  · refine Or.inl ⟨hQ,?_⟩
    let s := dyadicRadius i
    have hs : 0 < s := dyadicRadius_pos i
    have hs₁ : s ≤ 1 := dyadicRadius_antitone (Nat.zero_le _)
    let G := scaleMetric (s⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hs)) g
    let hG : RiemannianMetricComplete G := hg.scaleMetric _ _
    have hcur (z : M) : Real.sqrt (normSq0S G z 2 (metricRicciAt G z)) ≤ 3*δ := by
      rw [metricRicci_norm_scale, inv_pow, inv_inv]
      exact (mul_le_mul_of_nonneg_left (hRic z) (sq_nonneg s)).trans
        (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hs.le hs₁))
    intro y hy
    have hball := riemannianClosedBallOf_scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g x s
    rw [Real.sqrt_sq (inv_nonneg.mpr hs.le),inv_mul_cancel₀ hs.ne'] at hball
    have H' := H M G hG x Q hQ δ hδ.le (hδτ.trans (min_le_left ..)) hcur hlabel.model y
      (hball.symm ▸ hy)
    have he : scaleMetric (s^2) (sq_pos_of_pos hs) G = g := by
      apply SmoothRiemannianMetric.ext_inner
      intro z u w
      simp only [G,scaleMetric_inner]; field_simp
    simpa only [he,mul_comm s r] using H'.scaleMetric s hs
  · have hpos := Nat.card_pos (α := Q.Γ)
    have hN : 2 ≤ Nat.card Q.Γ := by omega
    have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ Nat.card Q.Γ by exact_mod_cast hN)
    exact Or.inr ⟨by omega,hlabel.exists_last (by linarith only [hlog,hδτ.trans (min_le_right ..),
      htwo])⟩

/-- The whole interval between an outer good scale and a qualifying inner scale has a
single volume budget. In particular the pinching does not accumulate with the number
of dyadic annuli in the neck. -/
theorem IsLabeledBodyCenter.neck_volume_pinching {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
    [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) {δ : ℝ} (hδ : 0 < δ) (hR : RicciBoundedBelow g (-3 * δ))
    {x : M} {i β : ℕ} {Q : RoundSphereQuotient E 3} (H : IsLabeledBodyCenter g hg δ x i Q)
    (hβ : Real.log (Nat.card Q.Γ) - δ ≤ logVolumeRatio g δ x (dyadicRadius β / 4)) :
    ∀ a b : ℝ, dyadicRadius β / 4 ≤ a → a ≤ b → b ≤ 4 * dyadicRadius i →
      logVolumeRatio g δ x b - logVolumeRatio g δ x a < 5 * δ / 2 := by
  have hR' : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ)*(-δ)) := by
    simpa [mul_neg] using hR
  let s := dyadicRadius i
  have hs : 0 < s := dyadicRadius_pos _
  have h₀ : 0 < dyadicRadius β/4 := div_pos (dyadicRadius_pos β) (by norm_num)
  have mono := logVolumeRatio_monotoneOn g hg hδ.le hR' x
  have h₁ := (abs_lt.mp H.order).2
  have h₂ := (abs_lt.mp H.good).2
  change logVolumeRatio g δ x (4*s) - logVolumeRatio g δ x (s/4) < δ at h₂
  intro a b ha hab hb
  have h₃ := mono h₀ (h₀.trans_le ha) ha
  have h₄ := mono ((h₀.trans_le ha).trans_le hab) (mul_pos (by norm_num : (0:ℝ)<4) hs) hb
  have h₅ := mono (show 0 < s/4 by positivity) hs (show s/4 ≤ s by linarith)
  change logVolumeRatio g δ x s - Real.log (Nat.card Q.Γ) < δ/2 at h₁
  linarith only [hβ,h₁,h₂,h₃,h₄,h₅]
end DifferentialGeometry.FourManifold
