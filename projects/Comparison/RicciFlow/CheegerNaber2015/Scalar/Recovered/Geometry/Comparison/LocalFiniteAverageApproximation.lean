/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalRicciEnlargedOverlap
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Convex.FiniteApproximation
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Manifold.SmoothLocalExtension
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalPoincareL2
import RicciFlow.CheegerNaber2015.Scalar.Recovered.MeasureTheory.FiniteOverlap

/-! Actual finite averaging approximation from Ricci comparison and local L2 Poincare.
Source: Cheeger--Colding 1996, Remark 2.82, and relative Bishop--Gromov comparison. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Metric
open scoped Manifold ContDiff ENNReal NNReal ProbabilityTheory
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


/-- The actual averaging estimate for a prescribed finite net and overlap bound. -/
theorem local_riemannianBall_finite_average_L2_of_cover
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hbuffer : R + 6 * r < 2) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (s : Finset M) (hsK : (s : Set M) ⊆ riemannianClosedBallOf g o R)
    (hscover : ∀ y ∈ riemannianClosedBallOf g o R, ∃ x ∈ s,
      riemannianEDistOf g y x ≤ ENNReal.ofReal r) {N : ℝ≥0∞}
    (hover : ∀ x, ((s.filter (fun z => riemannianEDistOf g z x ≤
      ENNReal.ofReal (6 * r))).card : ℝ≥0∞) ≤ N) :
      let a := fun x => s.centerMass
        (fun z => max 0 (2 * r - (riemannianEDistOf g x z).toReal))
        (fun z => ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g z (2 * r)])
      ContinuousOn a (riemannianClosedBallOf g o R) ∧
      (∫⁻ x in riemannianClosedBallOf g o R, ‖f x - a x‖ₑ ^ 2
        ∂riemannianVolumeMeasure I M g) ≤
      ENNReal.ofReal (8 * (2 * r) ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (4 * r)))) *
      N *
      ∫⁻ y in riemannianBallOf g o (R + 6 * r),
        ENNReal.ofReal (g.inner y (Geometry.Operator.gradFun g f y)
          (Geometry.Operator.gradFun g f y)) ∂riemannianVolumeMeasure I M g := by
  classical
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  let : ProperSpace M := HopfRinow.properSpace_riemMetric_of_complete_metric g hg
  let μ := riemannianVolumeMeasure I M g
  have he (x y : M) : edist x y = riemannianEDistOf g x y :=
    IsRiemannianManifold.out (I := I) x y
  have hd (x y : M) : (riemannianEDistOf g x y).toReal = dist x y := by
    rw [← he, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hclosed (x : M) {t : ℝ} (ht : 0 ≤ t) :
      closedBall x t = riemannianClosedBallOf g x t := by
    ext y
    change dist y x ≤ t ↔ riemannianEDistOf g x y ≤ ENNReal.ofReal t
    rw [← he, edist_comm, edist_dist, ENNReal.ofReal_le_ofReal_iff ht]
  have hball (x : M) (t : ℝ) : ball x t = riemannianBallOf g x t := by
    ext y
    change dist y x < t ↔ riemannianEDistOf g x y < ENNReal.ofReal t
    rw [← he, edist_comm, edist_lt_ofReal]
  have hcover : ∀ x ∈ closedBall o R, ∃ z ∈ s, dist x z ≤ r := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := hscover x (by rwa [hclosed o hR] at hx)
    refine ⟨z, hz, ?_⟩
    rwa [← he, edist_dist, ENNReal.ofReal_le_ofReal_iff hr.le] at hxz
  let v := fun z => ∫ y, f y ∂μ[|riemannianBallOf g z (2 * r)]
  let F := fun y => ENNReal.ofReal (g.inner y (Geometry.Operator.gradFun g f y)
    (Geometry.Operator.gradFun g f y))
  have hF : Measurable F := by
    apply Continuous.measurable
    apply ENNReal.continuous_ofReal.comp
    exact continuous_iff_continuousAt.mpr fun x =>
      continuousAt_inner_gradFun g hf.contMDiffAt hf.contMDiffAt
  have hmult (x : M) : ((s.filter (fun z => x ∈ ball z (6 * r))).card : ℝ≥0∞) ≤ N := by
    have hsub : s.filter (fun z => x ∈ ball z (6 * r)) ⊆
        s.filter (fun z => riemannianEDistOf g z x ≤ ENNReal.ofReal (6 * r)) := by
      intro z hz
      obtain ⟨hzs, hzx⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨hzs, ?_⟩
      rw [← he, edist_comm, edist_dist]
      exact ENNReal.ofReal_le_ofReal (show dist x z ≤ 6 * r from hzx.le)
    apply (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    exact hover x
  have hVU (z : M) (hz : z ∈ s) : ball z (6 * r) ⊆ ball o (R + 6 * r) := by
    intro x hx
    have hzK : dist z o ≤ R := by
      have h := hsK hz
      rwa [← hclosed o hR] at h
    have hxz : dist x z < 6 * r := hx
    exact (dist_triangle x z o).trans_lt (by linarith)
  have hsum := sum_setLIntegral_le_of_bounded_overlap_subset μ s
    (fun z => ball z (6 * r)) (fun _ _ => isOpen_ball.measurableSet) hVU hF hmult
  have hlocal (z : M) (_hz : z ∈ s) :
      (∫⁻ x in ball z (2 * r), ‖f x - v z‖ₑ ^ 2 ∂μ) ≤
      ENNReal.ofReal (8 * (2 * r) ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (4 * r)))) *
      ∫⁻ y in ball z (6 * r), F y ∂μ := by
    have hRicz : ricciBoundedBelowOn g (riemannianBallOf g z (3 * (2 * r)))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
      intro y hy v
      have hy' : y ∈ ball z (6 * r) := by
        rw [hball]
        simpa only [show (3 : ℝ) * (2 * r) = 6 * r by ring] using hy
      have hyo : y ∈ riemannianBallOf g o 2 := by
        rw [← hball]
        exact (hVU z _hz hy').trans hbuffer
      simpa only [one_pow, mul_neg, mul_one] using hRic y hyo v
    simp only [hball]
    simpa only [show (3 : ℝ) * (2 * r) = 6 * r by ring,
      show (2 : ℝ) * (2 * r) = 4 * r by ring, one_mul] using
      lintegral_enorm_sub_ball_average_sq_le_gradient_sq g hg hn z
        (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 < 2 * r) hRicz hf.contMDiffOn
  refine ⟨?_, ?_⟩
  · simp only [hd, ← hclosed o hR]
    exact continuousOn_centerMass_distance_tent s id hr hcover v
  · simp only [hd, ← hclosed o hR]
    apply (setLIntegral_enorm_sub_centerMass_distance_tent_sq_le μ s id hr
      isClosed_closedBall.measurableSet hcover hf.continuous.measurable v).trans
    apply (Finset.sum_le_sum hlocal).trans
    rw [← Finset.mul_sum]
    apply (mul_le_mul' le_rfl hsum).trans_eq
    simp only [hball, F, μ, mul_assoc]




end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
