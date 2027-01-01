/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Body.LabeledCenters
import RicciFlow.CheegerNaber2015.FourManifold.GoodScales.Scaling

/-! Rescaling the labeled center, including the set of admissible original dyadic indices. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
  VolumeScales
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Changing the initial unit by a dyadic factor restores every original scale and preserves
the largest qualifying index, including the comparison with coarser original indices. -/
theorem IsLabeledBodyCenter.of_blowup (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) (J : ℕ) {k τ : ℝ} (hk : 0 ≤ k)
    (hR : RicciBoundedBelow g (-3 * k)) (x : M) (i : ℕ) (Q : RoundSphereQuotient E 3) :
    let c := dyadicRadius J
    let G := scaleMetric (c⁻¹^2) (sq_pos_of_pos (inv_pos.mpr (dyadicRadius_pos J))) g
    IsLabeledBodyCenter G (hg.scaleMetric _ _) τ x i Q (c^2*k) →
      IsLabeledBodyCenter g hg τ x (J+i) Q k := by
  let c := dyadicRadius J
  have hc : 0 < c := dyadicRadius_pos J
  let G := scaleMetric (c⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hc)) g
  let hG : RiemannianMetricComplete G := hg.scaleMetric _ _
  change IsLabeledBodyCenter G hG τ x i Q (c^2*k) → IsLabeledBodyCenter g hg τ x (J+i) Q k
  intro H
  have hidx l : dyadicRadius (J+l) = c*dyadicRadius l := pow_add ..
  have hV z r : logVolumeRatio G (c^2*k) z r = logVolumeRatio g k z (c*r) :=
    logVolumeRatio_blowup g z (by simp) hc hk r
  have hball z (r : ℝ) : riemannianBallOf G z r = riemannianBallOf g z (c*r) := by
    have h := riemannianBallOf_scaleMetric (c⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hc)) g z (c*r)
    rwa [Real.sqrt_sq (inv_nonneg.mpr hc.le), inv_mul_cancel_left₀ hc.ne'] at h
  let θ := Real.log (Nat.card Q.Γ) - τ
  let P := {l : ℕ | θ ≤ logVolumeRatio g k x (dyadicRadius l/4)}
  let P' := {l : ℕ | θ ≤ logVolumeRatio G (c^2*k) x (dyadicRadius l/4)}
  have hP l : l ∈ P' ↔ J+l ∈ P := by
    change (θ ≤ logVolumeRatio G _ x _) ↔ (θ ≤ logVolumeRatio g _ x _)
    rw [hV,hidx,mul_div_assoc]
  have hgreat {b : ℕ} (hb : IsGreatest P' b) : IsGreatest P (J+b) := by
    refine ⟨(hP b).mp hb.1,?_⟩
    intro t ht
    by_cases h : J ≤ t
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
      exact Nat.add_le_add_left (hb.2 ((hP l).mpr ht)) J
    · omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [hidx]
    exact (mul_le_of_le_one_left (dyadicRadius_pos i).le
      (dyadicRadius_antitone (Nat.zero_le J))).trans H.small
  · have h := H.good
    change |logVolumeRatio G _ x _ - logVolumeRatio G _ x _| < τ at h
    change |logVolumeRatio g _ x _ - logVolumeRatio g _ x _| < τ
    rw [hV,hV] at h
    rw [hidx,mul_div_assoc]
    simpa only [mul_left_comm c 4] using h
  · have hm : scaleMetric ((dyadicRadius i)⁻¹^2)
        (sq_pos_of_pos (inv_pos.mpr (dyadicRadius_pos i))) G =
        scaleMetric ((dyadicRadius (J+i))⁻¹^2)
          (sq_pos_of_pos (inv_pos.mpr (dyadicRadius_pos _))) g := by
      apply SmoothRiemannianMetric.ext_inner
      intro y u w
      simp only [G,scaleMetric_inner,hidx,mul_inv_rev,mul_pow]; ring
    have transfer {g₁ g₂ : SmoothRiemannianMetric (𝓡 4) M} (h : g₁ = g₂)
        {a : RiemannianMetricComplete g₁} {b : RiemannianMetricComplete g₂} :
        HasRoundQuotientApproximation g₁ a x Q 2 τ →
          HasRoundQuotientApproximation g₂ b x Q 2 τ := by
      cases h; exact id
    exact transfer hm H.model
  · rw [hidx,← hV]; exact H.order
  · intro ht
    obtain ⟨b,hb⟩ := H.exists_last ht
    exact ⟨J+b,hgreat hb⟩
  · intro β hβ
    have hhas : ∃ l, l ∈ P' := by
      by_cases hθ : 0 < θ
      · obtain ⟨l,hl⟩ := H.exists_last hθ
        exact ⟨l,hl.1⟩
      · have hR' : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ)*(-k)) := by
          simpa [mul_neg] using hR
        refine ⟨0,(hP 0).mpr ?_⟩
        exact (le_of_not_gt hθ).trans (logVolumeRatio_nonneg g hg hk hR' x
          (div_pos (dyadicRadius_pos _) (by norm_num)))
    obtain ⟨l,hl⟩ := hhas
    have hJ := hβ.2 ((hP l).mp hl)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show J ≤ β by omega)
    have hb : IsGreatest P' b := ⟨(hP b).mpr hβ.1,fun t ht =>
      Nat.le_of_add_le_add_left (hβ.2 ((hP t).mp ht))⟩
    intro y hy
    have hy' : y ∈ riemannianBallOf G x (2*dyadicRadius b) := by
      rw [hball]; rw [hidx] at hy
      convert hy using 2; ring
    have h := H.terminal b hb y hy'
    rw [hV,← mul_div_assoc,← hidx] at h
    exact h
end DifferentialGeometry.FourManifold
