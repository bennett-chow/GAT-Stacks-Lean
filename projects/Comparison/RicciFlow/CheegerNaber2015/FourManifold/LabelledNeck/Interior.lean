/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckEnds.Exact
import RicciFlow.CheegerNaber2015.FourManifold.BubbleTree.Alternatives
import RicciFlow.CheegerNaber2015.FourManifold.BubbleTree.Order

/-! The original finite logarithmic density interval yields a global neck on all but
a uniformly bounded number of scales at each end. -/
noncomputable section
open Set Manifold Metric MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure DifferentialGeometry.Geometry VolumeScales
  Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩

private theorem dyadic_finite_buffer {L η t : ℝ} (hη : 0 < η) (ht : 0 < t) :
    ∃ k : ℕ, dyadicRadius k ≤ t ∧ L*dyadicRadius k ≤ 1 ∧ L*dyadicRadius k ≤ η/16 := by
  have h₀ : Tendsto dyadicRadius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h₁ : Tendsto (fun k => L*dyadicRadius k) atTop (𝓝 0) := by
    simpa using h₀.const_mul L
  exact ((h₀.eventually_le_const ht).and ((h₁.eventually_le_const zero_lt_one).and
    (h₁.eventually_le_const (by positivity)))).exists

/-- Starting only from the original upper and lower density values on the interval used
in Lemma 8.39, the complete middle of an arbitrarily long neck has the exact model and
target annuli and estimate (8.40). The omitted number of dyadic scales is fixed before
the manifold and the length. No quotient is prescribed in the conclusion. -/
theorem exists_exact_C1_neck_in_density_interval {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε) :
    ∃ (k : ℕ) (δ₀ : ℝ), 0 < δ₀ ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ∀ p : M, v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ q ∈ riemannianBallOf g p 1, ∀ (i N : ℕ) (m : ℝ),
      let β := i + k + N + k
      annularVolumeDrop g δ q (dyadicRadius i) < δ →
      logVolumeRatio g δ q (dyadicRadius i) ≤ m + δ / 2 →
      m - δ ≤ logVolumeRatio g δ q (dyadicRadius β / 4) →
      ∃ (Q : RoundSphereQuotient.{0, 0} V 3)
        (E : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞),
        let a := dyadicRadius (i + k + N)/2
        let b := 2*dyadicRadius (i + k)
        let ρ := fun z : positiveRadius × Q.Q => z.1.val
        let d := fun y : M => (riemannianEDistOf g y q).toReal
        (Nat.card Q.Γ : ℝ) * (Real.exp (-6) / 4^4 * v) ≤ euclideanUnitBallVolume 4 ∧
        E.source = ρ ⁻¹' Ioo a b ∧ d ⁻¹' Ioo a b ⊆ E.target ∧
        E.target ⊆ d ⁻¹' Ioo ((1-ε)*a) ((1+ε)*b) ∧
        ∀ j : Fin (N + 1), dyadicCartesianMetricError
          (pullbackMetricCoefficients g (E ∘ roundShellCover Q)) (dyadicRadius (i+k+j)) < ε := by
  obtain ⟨L,η,t,hL,hη,ht,H⟩ := exists_exact_C1_quotient_neck_of_pinched_dyadic_interval hv hε
  have hL' := zero_lt_one.trans_le hL
  obtain ⟨k,hkt,hkL,hkη⟩ := dyadic_finite_buffer (L := L) hη ht
  refine ⟨k,min 1 (η/8),lt_min zero_lt_one (by positivity),?_⟩
  intro δ hδ hδ₀ M _ _ _ _ _ _ _ g hg hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro p hvol q hq i N m β hgood houter hinner
  have hδ₁ := hδ₀.trans (min_le_left ..)
  have hδη := hδ₀.trans (min_le_right ..)
  have hRic' z : Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 := (hRic z).trans (by linarith)
  have hsmall := (dyadicRadius_antitone (show k ≤ i+k by omega)).trans hkt
  apply H M g hg hRic' p hvol q hq (i+k) N hsmall
  have hmono := logVolumeRatio_monotoneOn g hg hδ.le
    (by simpa [mul_neg] using ricciBoundedBelow_of_metricRicci_norm_le g (3*δ) hRic) q
  let a := dyadicRadius (i+k+N)/L
  let b := L*dyadicRadius (i+k)
  have ha : 0 < a := div_pos (dyadicRadius_pos _) hL'
  have hb : 0 < b := mul_pos hL' (dyadicRadius_pos _)
  have hmul (u : ℕ) : dyadicRadius (u+k) = dyadicRadius u * dyadicRadius k := pow_add ..
  have hb₁ : b ≤ 4*dyadicRadius i := by
    change L*dyadicRadius (i+k) ≤ _
    rw [hmul]
    linarith [mul_le_mul_of_nonneg_left hkL (dyadicRadius_pos i).le,dyadicRadius_pos i]
  have hab : a ≤ b := by
    apply (div_le_self (dyadicRadius_pos _).le hL).trans
    exact (dyadicRadius_antitone (Nat.le_add_right ..)).trans
      (le_mul_of_one_le_left (dyadicRadius_pos _).le hL)
  have hbo : b ≤ η/16 := by
    have h₁ : dyadicRadius i ≤ 1 := dyadicRadius_antitone (Nat.zero_le i)
    change L*dyadicRadius (i+k) ≤ _
    rw [hmul]
    linarith [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hL'.le (dyadicRadius_pos k).le)]
  have hai : dyadicRadius β / 4 ≤ a := by
    change dyadicRadius (i+k+N+k)/4 ≤ dyadicRadius (i+k+N)/L
    rw [hmul,le_div_iff₀ hL']
    linarith [mul_le_mul_of_nonneg_left hkL (dyadicRadius_pos (i+k+N)).le,dyadicRadius_pos (i+k+N)]
  have h₁ := hmono hb (mul_pos (by norm_num : (0:ℝ) < 4) (dyadicRadius_pos i)) hb₁
  have h₂ := hmono (div_pos (dyadicRadius_pos β) (by norm_num : (0:ℝ) < 4)) ha hai
  have h₃ := hmono (div_pos (dyadicRadius_pos i) (by norm_num : (0:ℝ) < 4)) (dyadicRadius_pos i)
    (by linarith [dyadicRadius_pos i])
  have hgood' := (abs_lt.mp hgood).2
  change logVolumeRatio g δ q (4*dyadicRadius i) -
    logVolumeRatio g δ q (dyadicRadius i/4) < δ at hgood'
  have hbo' := logVolumeRatio_le_of_comparison_change g hg q (k := 1) zero_le_one hδ.le le_rfl hb
  have hai' := logVolumeRatio_le_of_comparison_change g hg q hδ.le (k' := 1) zero_le_one hδ₁ ha
  change logVolumeRatio g 1 q b - logVolumeRatio g 1 q a ≤ η
  linarith

end DifferentialGeometry.FourManifold
