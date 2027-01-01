import RicciFlow.CheegerNaber2015.CodimensionTwo.RegularValues
import RicciFlow.CheegerNaber2015.Slicing.Theorem
import RicciFlow.CheegerNaber2015.Slicing.HorizontalLift.OriginalBall

/-! Selection of a single regular good fiber in a prescribed target region in Theorem 5.2. -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Metric
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry
open Geometry.Riemannian Integral.Measure Geometry.Riemannian.VolumeComparison

local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Eucl" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (Eucl n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric (Eucl n) M} {u : Fin k → M → ℝ} {p : M} {ε d : ℝ}
  {G : Set (Euc k)}

/-- A region of volume larger than the slicing deficit contains a regular
good value of the original map on its open source ball. The fiber meets the
unit ball and the triangular corrections of Theorem 1.23 apply there. -/
theorem IsSlicingGoodValueSet.exists_regular_value_in
    (hG : IsSlicingGoodValueSet g p u ε G) (hu : IsComponentSplittingOnBall g u p 2 d)
    {T : Set (Euc k)} (hT : T ⊆ ball (euclideanTuple u p) 1) (hmT : ε ≤ volume.real T) :
    ∃ s ∈ T, s ∈ G ∧
      (∀ x ∈ riemannianBallOf g p 2, euclideanTuple u x = s →
        Function.Surjective (mfderiv (Eucl n) (Eucl k) (euclideanTuple u) x)) ∧
      ∃ x ∈ riemannianBallOf g p 1, euclideanTuple u x = s := by
  let B := ball (euclideanTuple u p) 1
  obtain ⟨hGB, hg, hmass, hfib, _⟩ := hG
  have hBfin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hmiss : volume.real (B \ G) < ε := by
    rw [measureReal_sdiff hGB hg hBfin]
    linarith only [hmass]
  have hpos : volume (T ∩ G) ≠ 0 := by
    intro hnull
    have hcover : T ⊆ (B \ G) ∪ (T ∩ G) := by
      intro s hs
      by_cases h : s ∈ G
      · exact Or.inr ⟨hs, h⟩
      · exact Or.inl ⟨hT hs, h⟩
    have huvol : volume ((B \ G) ∪ (T ∩ G)) ≠ ⊤ :=
      measure_ne_top_of_subset (union_subset sdiff_subset (inter_subset_left.trans hT)) hBfin
    have hh := (measureReal_mono hcover huvol).trans (measureReal_union_le _ _)
    have hz : volume.real (T ∩ G) = 0 := by rw [measureReal_def, hnull, ENNReal.toReal_zero]
    rw [hz, add_zero] at hh
    linarith only [hh, hmiss, hmT]
  have hopen : IsOpen (riemannianBallOf g p 2) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hsard := ContMDiffOn.ae_surjective_mfderiv_on_fiber hopen
    (HorizontalLift.contMDiffOn_euclideanTuple hu.smooth) volume
  obtain ⟨s, hs, hreg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos (ae_restrict_of_ae hsard)
  exact ⟨s, hs.1, hs.2, hreg, hfib s hs.2⟩

/-- Cheeger–Naber's choice of s in the centered radius-1/10 target ball.
A threshold in terms of the exact Euclidean ball volume also covers k=0. -/
theorem IsSlicingGoodValueSet.exists_small_regular_value
    (hG : IsSlicingGoodValueSet g p u ε G) (hu : IsComponentSplittingOnBall g u p 2 d)
    (hε : ε ≤ volume.real (ball (euclideanTuple u p) (1 / 10))) :
    ∃ s ∈ ball (euclideanTuple u p) (1 / 10), s ∈ G ∧
      (∀ x ∈ riemannianBallOf g p 2, euclideanTuple u x = s →
        Function.Surjective (mfderiv (Eucl n) (Eucl k) (euclideanTuple u) x)) ∧
      ∃ x ∈ riemannianBallOf g p 1, euclideanTuple u x = s :=
  hG.exists_regular_value_in hu (ball_subset_ball (by norm_num)) hε

end DifferentialGeometry
