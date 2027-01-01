/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.LocalMetricPacking
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

/-! Finite covers of actual Riemannian balls from a Ricci lower bound. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Metric
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A finite net in closed B1 has dimension-controlled local overlap under
Ricci control only on B2. No absolute lower volume bound is assumed. -/
theorem exists_local_ricci_cover_with_overlap
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 12) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) :
    ∃ s : Finset M, (s : Set M) ⊆ riemannianClosedBallOf g o 1 ∧
      (∀ y ∈ riemannianClosedBallOf g o 1, ∃ x ∈ s,
        riemannianEDistOf g y x ≤ ENNReal.ofReal r) ∧
      ∀ p : M,
        ((s.filter (fun x => riemannianEDistOf g p x ≤ ENNReal.ofReal (2 * r))).card : ℝ≥0∞) ≤
          ENNReal.ofReal (hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) (3 * r) /
            hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) (r / 3)) ^ 2 := by
  classical
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  let : ProperSpace M := HopfRinow.properSpace_riemMetric_of_complete_metric g hg
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have he (x y : M) : edist x y = riemannianEDistOf g x y :=
    IsRiemannianManifold.out (I := I) x y
  have hclosed (x : M) {t : ℝ} (ht : 0 ≤ t) :
      closedBall x t = riemannianClosedBallOf g x t := by
    ext y
    change dist y x ≤ t ↔ riemannianEDistOf g x y ≤ ENNReal.ofReal t
    rw [← he, edist_comm, edist_dist, ENNReal.ofReal_le_ofReal_iff ht]
  have hvol (x : M) {t : ℝ} (ht : 0 < t) :
      μ (closedBall x t) = μ (riemannianBallOf g x t) := by
    rw [hclosed x ht.le]
    exact riemannianClosedBallOf_volume_eq_ball g hg x ht
  obtain ⟨s, hsK, hssep, hscover⟩ :=
    (isCompact_closedBall o (1 : ℝ)).exists_finset_isSeparated_isCover
      (r := ⟨r, hr.le⟩) (by intro h; exact hr.ne' (congrArg (fun t : ℝ≥0 => (t : ℝ)) h))
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [← hclosed o (by norm_num : (0 : ℝ) ≤ 1)]
    exact hsK
  · intro y hy
    have hyK : y ∈ closedBall o (1 : ℝ) := by rwa [hclosed o (by norm_num)]
    obtain ⟨x, hx, hxy⟩ := hscover hyK
    refine ⟨x, hx, ?_⟩
    simpa only [Set.mem_ofPred_eq, he, ENNReal.ofReal_eq_coe_nnreal hr.le] using! hxy
  · intro p
    let t := s.filter (fun x => riemannianEDistOf g p x ≤ ENNReal.ofReal (2 * r))
    by_cases ht : t = ∅
    · change (t.card : ℝ≥0∞) ≤ _
      simp only [ht, Finset.card_empty, Nat.cast_zero]
      exact bot_le
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr ht
    have hnear (x : M) (hx : x ∈ t) : dist x p ≤ 2 * r := by
      have hh := (Finset.mem_filter.mp hx).2
      rw [← he, edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hh
      simpa only [dist_comm] using hh
    have hp : dist p o ≤ 1 + 2 * r := by
      have hzK : dist z o ≤ 1 := hsK (Finset.mem_filter.mp hz).1
      have hzp := hnear z hz
      have hh := dist_triangle p z o
      rw [dist_comm p z] at hh
      linarith
    let D := ENNReal.ofReal
      (hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) (3 * r) /
        hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) (r / 3))
    have hgrowth (x : M) (hx : x = p ∨ x ∈ t) :
        μ (closedBall x ((2 + 1) * r)) ≤ D * μ (closedBall x (r / 3)) := by
      have hxo : dist x o ≤ 1 + 2 * r := by
        rcases hx with rfl | hx
        · exact hp
        · have hh : dist x o ≤ 1 := hsK (Finset.mem_filter.mp hx).1
          linarith
      have hRicx : ricciBoundedBelowOn g (riemannianBallOf g x (3 * r))
          (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
        intro y hy v
        have hxy : dist y x < 3 * r := by
          change riemannianEDistOf g x y < ENNReal.ofReal (3 * r) at hy
          rw [← he, edist_dist,
            ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at hy
          simpa only [dist_comm] using hy
        have hyo : y ∈ riemannianBallOf g o 2 := by
          change riemannianEDistOf g o y < ENNReal.ofReal 2
          rw [← he, edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
          have hh := dist_triangle y x o
          rw [dist_comm o y]
          linarith
        simpa only [one_pow, mul_neg, mul_one] using hRic y hyo v
      norm_num only [show (2 : ℝ) + 1 = 3 by norm_num]
      rw [hvol x (by positivity : 0 < 3 * r), hvol x (by positivity : 0 < r / 3)]
      exact riemannianBallOf_volume_le_hyperbolic_ratio g hg x (q := 1) (by norm_num)
        (by positivity) (by linarith) hRicx
    apply card_le_of_separated_subset_closedBall_of_local_growth μ hr p t hgrowth
      hnear
    intro x hx y hy hxy
    have hh := hssep (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
    have hh' : ENNReal.ofReal r < edist x y := by
      simpa only [ENNReal.ofReal_eq_coe_nnreal hr.le] using! hh
    rw [edist_dist] at hh'
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp hh').le
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
