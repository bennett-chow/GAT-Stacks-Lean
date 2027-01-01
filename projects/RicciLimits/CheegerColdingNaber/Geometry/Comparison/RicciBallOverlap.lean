/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.LocalVolumeRatio
import CheegerColdingNaber.MeasureTheory.MetricPacking
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Count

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


/-- Uniformly bounded overlap for actual Ricci-lower-bounded ball nets. The
coefficient is independent of the net scale for `r ≤ r₀`. -/
theorem exists_finset_riemannianBall_cover_uniform_overlap
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {q R r r₀ A : ℝ} (hq : 0 ≤ q) (hR : 0 ≤ R) (hr : 0 < r)
    (hrr₀ : r ≤ r₀) (hA : 0 ≤ A)
    (hRic : RicciBoundedBelow g
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) (o : M) :
    ∃ s : Finset M, (s : Set M) ⊆ riemannianClosedBallOf g o R ∧
      (∀ y ∈ riemannianClosedBallOf g o R, ∃ x ∈ s,
        riemannianEDistOf g y x ≤ ENNReal.ofReal r) ∧
      ((s : Set M).Pairwise fun x y => ENNReal.ofReal r < riemannianEDistOf g x y) ∧
      ∀ p : M, ((s.filter (fun x => riemannianEDistOf g x p ≤
        ENNReal.ofReal (A * r))).card : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) *
          ((A + 1) * r₀)) * (6 * (A + 1)) ^ Module.finrank ℝ E) ^ 2 := by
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
  let d := Module.finrank ℝ E - 1
  let D := Real.exp (q * (d : ℝ) * ((A + 1) * r₀)) * (6 * (A + 1)) ^ Module.finrank ℝ E
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hdim : d + 1 = Module.finrank ℝ E := by
    dsimp [d]; have := NeZero.ne (Module.finrank ℝ E); omega
  have hmodel : hyperbolicRadialVolume q d ((A + 1) * r) /
      hyperbolicRadialVolume q d (r / 3) ≤ D := by
    have hv := hyperbolicRadialVolume_pos (d := d) hq (by positivity : 0 < r / 3)
    apply (div_le_iff₀ hv).mpr
    have h := hyperbolicRadialVolume_ratio_le d hq (by positivity : 0 < r / 3)
      (by nlinarith : r / 3 ≤ (A + 1) * r)
    have hratio : (A + 1) * r / (r / 3 / 2) = 6 * (A + 1) := by field_simp; ring
    rw [hratio, hdim] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ hv.le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrr₀ (by positivity))
      (by positivity)
  have hgrowth (x : M) : μ (closedBall x ((A + 1) * r)) ≤
      ENNReal.ofReal D * μ (closedBall x (r / 3)) := by
    rw [hvol x (by positivity : 0 < (A + 1) * r), hvol x (by positivity : 0 < r / 3)]
    apply (riemannianBallOf_volume_le_hyperbolic_ratio g hg x (r := r / 3)
      (R := (A + 1) * r) hq (by positivity)
      (by nlinarith) (ricciBoundedBelowOn_of_global hRic)).trans
    apply mul_le_mul' _ le_rfl
    exact ENNReal.ofReal_le_ofReal hmodel
  obtain ⟨s, hsK, hscover, hssep, hover⟩ :=
    exists_finset_cover_bounded_overlap_of_measure_growth μ (isCompact_closedBall o R)
      hr (D := D.toNNReal) hgrowth
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · rwa [← hclosed o hR]
  · intro y hy
    have hyK : y ∈ closedBall o R := by rwa [hclosed o hR]
    obtain ⟨x, hx, hxy⟩ := hscover hyK
    exact ⟨x, hx, by simpa only [Set.mem_ofPred_eq, he,
      ENNReal.ofReal_eq_coe_nnreal hr.le] using! hxy⟩
  · intro x hx y hy hxy
    simpa only [he] using! hssep hx hy hxy
  · intro p
    have hfilter : s.filter (fun x => riemannianEDistOf g x p ≤ ENNReal.ofReal (A * r)) =
        s.filter (fun x => dist x p ≤ A * r) := by
      apply Finset.filter_congr
      intro x _
      rw [← he, edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ A * r)]
    rw [hfilter]
    exact hover p
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
