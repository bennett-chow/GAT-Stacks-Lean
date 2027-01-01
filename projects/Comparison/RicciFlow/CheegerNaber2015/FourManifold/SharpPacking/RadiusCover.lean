/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.SharpPacking.Branching
import RicciFlow.CheegerNaber2015.FourManifold.SharpPacking.RicciNets
import RicciFlow.CheegerNaber2015.FourManifold.SharpPacking.Separated
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.Geodesic

/-! # Sharp four-dimensional packing from the good-annulus regularity conclusion of Theorem 8.6 -/
noncomputable section
open Manifold Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Integral.Measure VolumeScales
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The single-scale geometric input in (8.31). The first J₀ scales may be discarded.
The volume defect is computed from the actual volumes of balls about x. -/
def GoodAnnuliBoundRadius (g : SmoothRiemannianMetric I M) (p : M) (rad : M → ℝ≥0∞)
    (η c : ℝ) (J₀ : ℕ) : Prop :=
  ∀ x ∈ riemannianBallOf g p 1, ∀ j ≥ J₀, annularVolumeDrop g 1 x (dyadicRadius j) < η →
    ∀ y ∈ riemannianBallOf g p 1, dyadicRadius j / 2 ≤ (riemannianEDistOf g x y).toReal →
      (riemannianEDistOf g x y).toReal < 2 * dyadicRadius j →
      ENNReal.ofReal (c * dyadicRadius j) ≤ rad y

/-- Upper bound for the number of radius-ρ balls, independent of ρ. -/
def sharpRadiusCoverCount (v η c : ℝ) (J₀ : ℕ) : ℕ :=
  annularNetCount (min (c / 8) (1 / 4)) ^ (J₀ + annularWindowLength v η + 1)

theorem exists_radius_sublevel_cover_of_good_annuli (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : Module.finrank ℝ E = 4)
    (hRic : RicciBoundedBelow g (-3)) (p : M) {v η c : ℝ} (hv : 0 < v) (hη : 0 < η)
    (hc : 0 < c) (hvol : v ≤ (riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1))
    (rad : M → ℝ≥0∞) (J₀ : ℕ) (hAnn : GoodAnnuliBoundRadius g p rad η c J₀)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ S : Finset M, (S : Set M) ⊆ riemannianBallOf g p 1 ∩ {x | rad x ≤ ENNReal.ofReal ρ} ∧
      S.card ≤ sharpRadiusCoverCount v η c J₀ ∧
      ∀ x ∈ riemannianBallOf g p 1 ∩ {x | rad x ≤ ENNReal.ofReal ρ},
        ∃ t ∈ S, (riemannianEDistOf g x t).toReal < ρ := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let := g.toPseudoMetricSpace
  let := MetricSpace.ofT0PseudoMetricSpace M
  let := hg.properSpace_toPseudoMetricSpace
  have hball (x : M) (s : ℝ) : riemannianBallOf g x s = ball x s := by
    ext y
    change edist x y < ENNReal.ofReal s ↔ dist y x < s
    rw [edist_comm, edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
  let U := riemannianBallOf g p 1 ∩ {x | rad x ≤ ENNReal.ofReal ρ}
  obtain ⟨S, hS, hsep, hnet⟩ := exists_finite_separated_net_in_subset (isCompact_closedBall p 1)
    (show U ⊆ closedBall p 1 by
      dsimp only [U]; rw [hball]; exact inter_subset_left.trans ball_subset_closedBall)
    (half_pos hρ)
  refine ⟨S, hS, ?_, fun x hx => ?_⟩
  · let a := min (c / 8) (1 / 4)
    have ha : 0 < a := lt_min (by positivity) (by norm_num)
    have ha1 : a ≤ 1 / 4 := min_le_right ..
    have hac : a ≤ c / 8 := min_le_left ..
    have hz : Tendsto (fun j => c * dyadicRadius j) atTop (𝓝 0) := by
      simpa only [dyadicRadius, mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
          (by norm_num : (1/2 : ℝ) < 1)).const_mul c
    have hex : ∃ j, c * dyadicRadius j ≤ ρ := (hz.eventually_lt_const hρ).exists.imp fun _ h => h.le
    let J := Nat.find hex
    have hJ : c * dyadicRadius J ≤ ρ := Nat.find_spec hex
    let bad (x : M) := Finset.range J₀ ∪ (Finset.range J).filter
      (fun j => η ≤ annularVolumeDrop g 1 x (dyadicRadius j))
    apply card_le_of_few_annular_scales bad (J := J) (a := a) (ρ := ρ/2)
      (le_max_left ..) ha1 _ hsep _ _ _ _
    · intro x hx y hy
      have hx' : dist x p < 1 := (show x ∈ ball p 1 from hball p 1 ▸ (hS hx).1)
      have hy' : dist y p < 1 := (show y ∈ ball p 1 from hball p 1 ▸ (hS hy).1)
      linarith [dist_triangle x p y, dist_comm y p]
    · nlinarith [mul_le_mul_of_nonneg_right hac (dyadicRadius_pos J).le]
    · intro j _ o
      exact exists_uniform_four_dimensional_mesh g hg hn hRic (dyadicRadius_pos j)
        (by simpa [dyadicRadius] using dyadicRadius_antitone (Nat.zero_le j)) ha (by linarith) o
    · intro j hj x hx y hy hd hd'
      by_cases hj₀ : j < J₀
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hj₀)
      apply Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ?_⟩)
      by_contra! hsmall
      have hh := hAnn x (hS hx).1 j (by omega) hsmall y (hS hy).1 hd hd'
      have hb : ρ < c * dyadicRadius j := lt_of_not_ge (Nat.find_min hex hj)
      exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ.le).mpr hb))
        (hh.trans (hS hy).2)
    · intro x hx
      let V := {j : ℕ | η ≤ annularVolumeDrop g 1 x (dyadicRadius j)}
      have hR : RicciBoundedBelow g (((Module.finrank ℝ E-1 : ℕ) : ℝ)*(-1)) := by
        simpa [hn] using hRic
      have hx₂ : x ∈ riemannianBallOf g p 2 := by
        rw [hball]; exact ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) (hball p 1 ▸ (hS hx).1)
      have hV : V.encard ≤ annularWindowLength v η := by
        apply encard_dyadic_bad_scales_le _ (logVolumeRatio_monotoneOn g hg zero_le_one hR x)
          (fun _ hr => logVolumeRatio_nonneg g hg zero_le_one hR x hr) _ hη
        simpa only [Real.sqrt_one, one_mul] using logVolumeRatio_one_le g hg hn zero_le_one le_rfl
          hv (by simpa using hRic) p hvol hx₂
      have hsub : ((Finset.range J).filter
          (fun j => η ≤ annularVolumeDrop g 1 x (dyadicRadius j)) : Set ℕ) ⊆ V :=
        fun _ hj => (Finset.mem_filter.mp hj).2
      have hlen := (encard_mono hsub).trans hV
      rw [encard_coe_eq_coe_finsetCard] at hlen
      apply (Finset.card_union_le ..).trans
      rw [Finset.card_range]
      exact Nat.add_le_add_left (by exact_mod_cast hlen) _
  · obtain ⟨t, ht, hxt⟩ := hnet x hx
    exact ⟨t, ht, hxt.trans_lt (half_lt_self hρ)⟩

end DifferentialGeometry.FourManifold
