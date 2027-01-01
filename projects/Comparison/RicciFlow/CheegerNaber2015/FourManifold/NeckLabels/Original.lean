/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckLabels.Adjacent
import RicciFlow.CheegerNaber2015.FourManifold.NeckLabels.Conjugacy
import RicciFlow.CheegerNaber2015.FourManifold.NeckLabels.Transport
import RicciFlow.CheegerNaber2015.FourManifold.PinchedQuotient.Original
import RicciFlow.CheegerNaber2015.VolumeScales.Counting

/-! One fixed quotient label on a whole dyadic interval of original pinched scales. -/
noncomputable section
open Manifold Filter Set Metric MeasureTheory
open scoped ContDiff Manifold Topology ENNReal NNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure DifferentialGeometry.Geometry VolumeScales
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

/-- A volume drop on one long window, with uniform buffers at the two ends, gives the
same marked quotient two-ball at every intervening dyadic scale, with prescribed error.
Neither the error nor the catalogue depends on the number of scales in the interval. -/
theorem exists_single_quotient_on_pinched_dyadic_interval {v : ℝ} (hv : 0 < v) :
    ∃ models : Finset (RoundSphereQuotient.{0,0} E 3),
      (∀ Q ∈ models,
        (Nat.card Q.Γ : ℝ) * (Real.exp (-6) / 4^4 * v) ≤ euclideanUnitBallVolume 4) ∧
      ∀ ε : ℝ, 0 < ε → ∃ L η t : ℝ, 1 ≤ L ∧ 0 < η ∧ 0 < t ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ∀ p : M, v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ x ∈ riemannianBallOf g p 1, ∀ (s : ℝ) (hs : 0 < s), s ≤ t → ∀ N : ℕ,
      logVolumeRatio g 1 x (L*s) - logVolumeRatio g 1 x ((dyadicRadius N*s)/L) ≤ η →
      ∃ Q ∈ models, ∀ k ≤ N, HasRoundQuotientApproximation
        (scaleMetric ((dyadicRadius k*s)⁻¹^2)
          (sq_pos_of_pos (inv_pos.mpr (mul_pos (dyadicRadius_pos k) hs))) g)
        (hg.scaleMetric _ _) x Q 2 ε := by
  obtain ⟨models,horder,H⟩ := exists_finite_quotient_approximations_of_pinched_volume_window hv
  obtain ⟨δ,hδ,hpair⟩ := exists_adjacent_quotient_label_threshold models
  refine ⟨models,horder,?_⟩
  intro ε hε
  let a := min ε δ
  have ha : 0 < a := lt_min hε hδ
  obtain ⟨L,η,t,hL,hη,ht,hmod⟩ := H 2 (by norm_num) a ha
  refine ⟨L,η,t,hL,hη,ht,?_⟩
  intro M _ _ _ _ _ _ _ g hg hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro p hvol x hx s hs hst N hpin
  let r (k : ℕ) := dyadicRadius k*s
  have hr k : 0 < r k := mul_pos (dyadicRadius_pos k) hs
  have hr₀ : r 0 = s := by simp [r,dyadicRadius]
  have hanti : Antitone r := fun _ _ hij => mul_le_mul_of_nonneg_right (dyadicRadius_antitone hij)
    hs.le
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hm := logVolumeRatio_monotoneOn g hg (δ := 1) zero_le_one
    (by simpa using ricciBoundedBelow_of_metricRicci_norm_le g 3 hRic) x
  let A (k : ℕ) (Q : RoundSphereQuotient.{0,0} E 3) (d : ℝ) := HasRoundQuotientApproximation
    (scaleMetric ((r k)⁻¹^2) (sq_pos_of_pos (inv_pos.mpr (hr k))) g) (hg.scaleMetric _ _) x Q 2 d
  have single (k : ℕ) (hk : k ≤ N) : ∃ D ∈ models, A k D a := by
    have hks : r k ≤ s := hr₀ ▸ hanti (Nat.zero_le k)
    apply hmod M g hg hRic p hvol x hx (r k) (hr k) (hks.trans hst)
    have h₁ := hm (mul_pos hL' (hr k)) (mul_pos hL' hs) (mul_le_mul_of_nonneg_left hks hL'.le)
    have h₂ := hm (div_pos (hr N) hL') (div_pos (hr k) hL')
      (div_le_div_of_nonneg_right (hanti hk) hL'.le)
    exact (sub_le_sub h₁ h₂).trans hpin
  obtain ⟨Q,hQ,hbase⟩ := single 0 (Nat.zero_le _)
  refine ⟨Q,hQ,?_⟩
  have chain (k : ℕ) (hk : k ≤ N) : ∃ D ∈ models, A k D a ∧ HasMarkedQuotientIsometry Q D := by
    induction k with
    | zero => exact ⟨Q,hQ,hbase,.refl Q⟩
    | succ k ih =>
      obtain ⟨D,hD,hd,hiso⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨T,hT,ht'⟩ := single _ hk
      have he : r (k+1) = r k / 2 := by dsimp [r,dyadicRadius]; rw [pow_succ]; ring
      have hd' := HasRoundQuotientApproximation.mono hd (min_le_right ε δ)
      have ht'' := HasRoundQuotientApproximation.mono ht' (min_le_right ε δ)
      simp only [he] at ht''
      have hnext := hpair M g hg x (r k) (hr k) D T hD hT hd' ht''
      exact ⟨T,hT,ht',hiso.trans (hnext.global (by norm_num))⟩
  intro k hk
  obtain ⟨D,_,hd,hiso⟩ := chain k hk
  exact (HasRoundQuotientApproximation.of_marked_isometry hd hiso.symm).mono (min_le_left ε δ)

end DifferentialGeometry.FourManifold
