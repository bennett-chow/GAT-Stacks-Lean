import RicciFlow.CheegerNaber2015.CodimensionTwo.GoodFibers
import RicciFlow.CheegerNaber2015.CodimensionTwo.Selection.LocalImage
import RicciFlow.CheegerNaber2015.CodimensionTwo.Selection.Restriction

/-! Regular good values whose original fiber meets a prescribed small source ball. -/

noncomputable section
open Bundle Manifold Set Metric MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry
open Geometry.Riemannian Integral.Measure Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers
universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Eucl" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

/-- The same set of good values works with any enlarged tolerance. -/
theorem IsSlicingGoodValueSet.mono_tolerance {n k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (Eucl n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric (Eucl n) M} {p : M} {u : Fin k → M → ℝ} {G : Set (Euc k)}
    {e ε : ℝ} (hG : IsSlicingGoodValueSet g p u e G) (hle : e ≤ ε) :
    IsSlicingGoodValueSet g p u ε G := by
  obtain ⟨hGB, hm, hv, hf, hsplit⟩ := hG
  refine ⟨hGB, hm, (sub_le_sub_left hle _).trans_lt hv, hf, ?_⟩
  intro x hx hxG r hr hr1
  obtain ⟨L, hL, htri, hdiag, hu⟩ := hsplit x hx hxG r hr hr1
  exact ⟨L, hL, htri, hdiag, hu.mono hle⟩

/-- In (5.4), one can arrange both that the selected value is close to the
central value and that its original fiber actually meets the prescribed
small source ball. This uses (1.34) a second time on the restricted map. -/
theorem exists_regular_slicing_fiber_near_center (n : ℕ) (hn : 2 ≤ n)
    {τ ε : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (Eucl n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (Eucl n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (Eucl n) M) (_ : RiemannianMetricComplete g)
      (p : M) (u : Fin (n - 2) → M → ℝ) {d : ℝ},
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * d) → IsComponentSplittingOnBall g u p 2 d →
      d ≤ δ → ∃ G, IsSlicingGoodValueSet g p u ε G ∧
        ∃ s ∈ ball (euclideanTuple u p) τ, s ∈ G ∧
          (∀ x ∈ riemannianBallOf g p 2, euclideanTuple u x = s →
            Function.Surjective (mfderiv (Eucl n) (Eucl (n - 2)) (euclideanTuple u) x)) ∧
          ∃ w ∈ riemannianBallOf g p τ, euclideanTuple u w = s := by
  let V := volume.real (ball (0 : Euc (n - 2)) τ)
  have hV : 0 < V := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_ne_zero _ ⟨_, mem_ball_self hτ⟩) measure_ball_lt_top.ne
  let e := min ε (V / 4)
  have he : 0 < e := lt_min hε (by positivity)
  obtain ⟨δG, hδG, hδG1, hslice⟩ := exists_slicing_good_fibers.{u} n hn he
  obtain ⟨δI, hδI, _, hcov⟩ := exists_componentSplitting_local_image_coverage.{u}
    n (n - 2) (by omega) he
  obtain ⟨δr, hδr, _, hδrI, hrestrict⟩ := exists_concentric_componentSplitting_tolerance.{u}
    n (by omega) hτ hτ1 hδI
  refine ⟨min δG δr, lt_min hδG hδr, (min_le_left ..).trans hδG1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p u d hRic hu hd
  have hdr := hd.trans (min_le_right δG δr)
  obtain ⟨G, hG⟩ := hslice M g hg p u hRic hu (hd.trans (min_le_left ..))
  have hlocal := hrestrict M g hg p u hRic hu hdr
  have hI := hcov M g hg p u hτ hτ1 (hRic.weaken_dimension_tolerance (hdr.trans hδrI))
    hlocal le_rfl
  let W := ball (euclideanTuple u p) τ
  let A := euclideanTuple u '' riemannianBallOf g p τ
  have hWV : volume.real W = V := Measure.addHaar_real_ball_center _ _ _
  have heV : e ≤ V / 4 := min_le_right ..
  have hvI : volume.real (W \ A) ≤ e := calc
    _ ≤ τ ^ (n - 2) * e := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hI.le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    _ ≤ e := mul_le_of_le_one_left he.le (pow_le_one₀ hτ.le hτ1)
  have hmt : e ≤ volume.real (W ∩ A) := by
    have hcover : W ⊆ (W \ A) ∪ (W ∩ A) := by
      intro y hy
      by_cases h : y ∈ A
      · exact Or.inr ⟨hy, h⟩
      · exact Or.inl ⟨hy, h⟩
    have hfin : volume ((W \ A) ∪ (W ∩ A)) ≠ ⊤ :=
      measure_ne_top_of_subset (union_subset sdiff_subset inter_subset_left) measure_ball_lt_top.ne
    have hvol := (measureReal_mono hcover hfin).trans (measureReal_union_le _ _)
    rw [hWV] at hvol
    linarith
  obtain ⟨s, hs, hsG, hreg, _⟩ := hG.exists_regular_value_in hu
    (inter_subset_left.trans (ball_subset_ball hτ1)) hmt
  exact ⟨G, hG.mono_tolerance (min_le_left ..), s, hs.1, hsG, hreg, hs.2⟩

end DifferentialGeometry
