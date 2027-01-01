/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.GoodAnnuli.BudgetCover
import RicciFlow.CheegerNaber2015.RegularityScale.CurvatureIntegral

/-! # The exponent-four tube estimate (1.15) from regularity of the good annuli -/
noncomputable section
open Manifold Set Metric MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original volume of the entire radius-ρ neighborhood of the low-radius set is
bounded by a fixed multiple of ρ⁴, for every 0 < ρ ≤ 1 with the same coefficient. -/
theorem sharp_tube_le_of_annular_budget (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : Module.finrank ℝ E = 4)
    (hRic : RicciBoundedBelow g (-3)) (p : M) {c : ℝ} (hc : 0 < c)
    (rad : M → ℝ≥0∞) (Bad : M → Set ℕ) (N : ℕ)
    (hbudget : ∀ x ∈ riemannianBallOf g p 1, (Bad x).encard ≤ N)
    (hAnn : ∀ x ∈ riemannianBallOf g p 1, ∀ j ∉ Bad x, ∀ y ∈ riemannianBallOf g p 1,
      VolumeScales.dyadicRadius j / 2 ≤ (riemannianEDistOf g x y).toReal →
      (riemannianEDistOf g x y).toReal < 2 * VolumeScales.dyadicRadius j →
      ENNReal.ofReal (c * VolumeScales.dyadicRadius j) ≤ rad y)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    riemannianVolumeMeasure I M g (riemannianTube g ρ (riemannianBallOf g p 1 ∩
      {x | rad x ≤ ENNReal.ofReal ρ})) ≤ ENNReal.ofReal
        (((annularNetCount (min (c/8) (1/4)))^(N+1) : ℝ) * euclideanUnitBallVolume 4 * Real.exp 6 *
          16 * ρ^4) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let := g.toPseudoMetricSpace
  let U := riemannianBallOf g p 1 ∩ {x | rad x ≤ ENNReal.ofReal ρ}
  let μ := riemannianVolumeMeasure I M g
  let V := euclideanUnitBallVolume 4 * Real.exp 6 * 16 * ρ^4
  have hV : 0 ≤ V := by dsimp [V]; positivity [euclideanUnitBallVolume_pos 4]
  have hball (x : M) (s : ℝ) : riemannianBallOf g x s = ball x s := by
    ext y
    change edist x y < ENNReal.ofReal s ↔ dist y x < s
    rw [edist_comm, edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
  have hR : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-1)) := by
    simpa [hn] using hRic
  have hb (x : M) : μ (riemannianBallOf g x (2*ρ)) ≤ ENNReal.ofReal V := by
    have h := (riemannianBallOf_volume_model_comparison g hg (-1) hR x
      (show 0 < 2*ρ by positivity) le_rfl (by norm_num)).2
    rw [hn] at h
    apply h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hm := modelVolume_neg_le_euclidean_mul_exp 4 (δ := 1) (D := 1)
      zero_le_one le_rfl (show 0 ≤ 2*ρ by positivity)
    rw [Real.sqrt_one, one_mul, modelVolume_zero 4 _ (by norm_num)] at hm
    refine hm.trans ?_
    have he : Real.exp ((↑(4-1 : ℕ) : ℝ)*(2*ρ)) ≤ Real.exp 6 := by
      apply Real.exp_le_exp.mpr; norm_num; linarith
    calc
      _ ≤ euclideanUnitBallVolume 4 * (2*ρ)^4 * Real.exp 6 :=
        mul_le_mul_of_nonneg_left he (by positivity [euclideanUnitBallVolume_pos 4])
      _ = V := by dsimp [V]; ring
  obtain ⟨S, _, hcard, hcov⟩ := exists_radius_sublevel_cover_of_annular_budget
    g hg hn hRic p hc rad Bad N hbudget hAnn hρ
  have hsub : riemannianTube g ρ U ⊆ ⋃ t ∈ S, riemannianBallOf g t (2*ρ) := by
    rintro z ⟨y, hy, hyz⟩
    obtain ⟨t, ht, hyt⟩ := hcov y hy
    rw [hball] at hyz
    refine mem_iUnion₂.mpr ⟨t, ht, ?_⟩
    rw [hball]
    change dist z t < 2*ρ
    change dist z y < ρ at hyz
    change dist y t < ρ at hyt
    linarith [dist_triangle z y t]
  calc
    _ ≤ ∑ t ∈ S, μ (riemannianBallOf g t (2*ρ)) :=
      (measure_mono hsub).trans (measure_biUnion_finset_le ..)
    _ ≤ ∑ _t ∈ S, ENNReal.ofReal V := Finset.sum_le_sum (fun x _ => hb x)
    _ = ENNReal.ofReal ((S.card : ℝ) * V) := by simp [ENNReal.ofReal_mul]
    _ ≤ ENNReal.ofReal (((annularNetCount (min (c/8) (1/4)))^(N+1) : ℝ) * V) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hV)
    _ = _ := by congr 1; dsimp [V]; ring

end DifferentialGeometry.FourManifold
