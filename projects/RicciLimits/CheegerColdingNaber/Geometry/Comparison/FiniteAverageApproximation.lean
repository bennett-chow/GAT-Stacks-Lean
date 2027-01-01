/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.RicciBallOverlap
import CheegerColdingNaber.Analysis.Convex.FiniteApproximation
import CheegerColdingNaber.Geometry.Manifold.SmoothLocalExtension
import CheegerColdingNaber.Geometry.Comparison.LocalPoincareL2
import CheegerColdingNaber.MeasureTheory.FiniteOverlap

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
theorem riemannianBall_finite_average_L2_of_cover
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {q R r : ℝ} (hq : 0 ≤ q) (hR : 0 ≤ R)
    (hr : 0 < r)
    (hRic : RicciBoundedBelow g
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) (o : M)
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
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (4 * r)))) *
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
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (4 * r)))) *
      ∫⁻ y in ball z (6 * r), F y ∂μ := by
    simp only [hball]
    simpa only [show (3 : ℝ) * (2 * r) = 6 * r by ring,
      show (2 : ℝ) * (2 * r) = 4 * r by ring] using
      lintegral_enorm_sub_ball_average_sq_le_gradient_sq g hg hn z hq
        (by positivity : 0 < 2 * r) (ricciBoundedBelowOn_of_global hRic) hf.contMDiffOn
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



/-- A Ricci lower bound gives continuous finite averages with an actual L2
error controlled by the original gradient energy. All coefficients are
independent of absolute ball volume and the number of covering centers. -/
theorem exists_riemannianBall_finite_average_L2_approximation
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {q R r r₀ : ℝ} (hq : 0 ≤ q) (hR : 0 ≤ R)
    (hr : 0 < r) (hrr₀ : r ≤ r₀)
    (hRic : RicciBoundedBelow g
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) (o : M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) :
    ∃ s : Finset M, (s : Set M) ⊆ riemannianClosedBallOf g o R ∧
      (∀ y ∈ riemannianClosedBallOf g o R, ∃ x ∈ s,
        riemannianEDistOf g y x ≤ ENNReal.ofReal r) ∧
      let a := fun x => s.centerMass
        (fun z => max 0 (2 * r - (riemannianEDistOf g x z).toReal))
        (fun z => ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g z (2 * r)])
      ContinuousOn a (riemannianClosedBallOf g o R) ∧
      (∫⁻ x in riemannianClosedBallOf g o R, ‖f x - a x‖ₑ ^ 2
        ∂riemannianVolumeMeasure I M g) ≤
      ENNReal.ofReal (8 * (2 * r) ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (4 * r)))) *
      ENNReal.ofReal (Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) *
        (7 * r₀)) * (42 : ℝ) ^ Module.finrank ℝ E) ^ 2 *
      ∫⁻ y in riemannianBallOf g o (R + 6 * r),
        ENNReal.ofReal (g.inner y (Geometry.Operator.gradFun g f y)
          (Geometry.Operator.gradFun g f y)) ∂riemannianVolumeMeasure I M g := by
  classical
  obtain ⟨s, hsK, hscover, _, hover⟩ :=
    exists_finset_riemannianBall_cover_uniform_overlap g hg hq hR hr hrr₀
      (A := 6) (by norm_num) hRic o
  refine ⟨s, hsK, hscover, ?_⟩
  apply riemannianBall_finite_average_L2_of_cover g hg hn hq hR hr hRic o hf s hsK hscover
  intro x
  simpa only [show (6 : ℝ) + 1 = 7 by norm_num, show (6 : ℝ) * 7 = 42 by norm_num]
    using hover x

/-- The actual finite averaging approximation needs C1 regularity only on an open buffer. -/
theorem exists_riemannianBall_local_finite_average_L2_approximation
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {q R r r₀ ρ : ℝ} (hq : 0 ≤ q) (hR : 0 ≤ R)
    (hr : 0 < r) (hrr₀ : r ≤ r₀) (hρ : R + 6 * r < ρ)
    (hRic : RicciBoundedBelow g
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) (o : M)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (riemannianBallOf g o ρ)) :
    ∃ s : Finset M, (s : Set M) ⊆ riemannianClosedBallOf g o R ∧
      (∀ y ∈ riemannianClosedBallOf g o R, ∃ x ∈ s,
        riemannianEDistOf g y x ≤ ENNReal.ofReal r) ∧
      let a := fun x => s.centerMass
        (fun z => max 0 (2 * r - (riemannianEDistOf g x z).toReal))
        (fun z => ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g z (2 * r)])
      ContinuousOn a (riemannianClosedBallOf g o R) ∧
      (∫⁻ x in riemannianClosedBallOf g o R, ‖f x - a x‖ₑ ^ 2
        ∂riemannianVolumeMeasure I M g) ≤
      ENNReal.ofReal (8 * (2 * r) ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (4 * r)))) *
      ENNReal.ofReal (Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) *
        (7 * r₀)) * (42 : ℝ) ^ Module.finrank ℝ E) ^ 2 *
      ∫⁻ y in riemannianBallOf g o (R + 6 * r),
        ENNReal.ofReal (g.inner y (Geometry.Operator.gradFun g f y)
          (Geometry.Operator.gradFun g f y)) ∂riemannianVolumeMeasure I M g := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let K := riemannianClosedBallOf g o (R + 6 * r)
  have hK : IsCompact K := hg.closedEBall_isCompact o (R + 6 * r)
  have hopen (x : M) (t : ℝ) : IsOpen (riemannianBallOf g x t) :=
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g x) continuous_const
  have hKU : K ⊆ riemannianBallOf g o ρ := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < ρ) |>.mpr hρ)
  obtain ⟨F, hF, hFf⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn_order (1 : ℕ∞)
    hK.isClosed (hopen o ρ) hKU hf
  obtain ⟨s, hsK, hscover, hcont, hbound⟩ :=
    exists_riemannianBall_finite_average_L2_approximation g hg hn hq hR hr hrr₀ hRic o hF
  have hsmall : riemannianClosedBallOf g o R ⊆ K :=
    riemannianClosedBallOf_mono g o (by linarith)
  have hballK (z : M) (hz : z ∈ s) : riemannianBallOf g z (2 * r) ⊆ K := by
    intro x hx
    have hzK := hsK hz
    change riemannianEDistOf g o z ≤ ENNReal.ofReal R at hzK
    change riemannianEDistOf g z x < ENNReal.ofReal (2 * r) at hx
    change riemannianEDistOf g o x ≤ ENNReal.ofReal (R + 6 * r)
    calc _ ≤ riemannianEDistOf g o z + riemannianEDistOf g z x :=
              riemannianEDistOf_triangle g o z x
         _ ≤ ENNReal.ofReal R + ENNReal.ofReal (2 * r) := add_le_add hzK hx.le
         _ = ENNReal.ofReal (R + 2 * r) := (ENNReal.ofReal_add hR (by positivity)).symm
         _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  have hmean (z : M) (hz : z ∈ s) :
      (∫ y, F y ∂μ[|riemannianBallOf g z (2 * r)]) =
        ∫ y, f y ∂μ[|riemannianBallOf g z (2 * r)] := by
    simp only [ProbabilityTheory.cond, integral_smul_measure]
    congr 1
    apply setIntegral_congr_fun (hopen z (2 * r)).measurableSet
    intro x hx
    exact (hFf x (hballK z hz hx)).eq_of_nhds
  let a := fun x => s.centerMass
    (fun z => max 0 (2 * r - (riemannianEDistOf g x z).toReal))
    (fun z => ∫ y, f y ∂μ[|riemannianBallOf g z (2 * r)])
  have ha (x : M) : s.centerMass
      (fun z => max 0 (2 * r - (riemannianEDistOf g x z).toReal))
      (fun z => ∫ y, F y ∂μ[|riemannianBallOf g z (2 * r)]) = a x := by
    apply Finset.centerMass_congr_fun
    intro z hz _
    exact hmean z hz
  simp only [μ] at ha
  simp_rw [ha] at hcont hbound
  have hgEq (x : M) (hx : x ∈ K) :
      Geometry.Operator.gradFun g F x = Geometry.Operator.gradFun g f x := by
    simp only [Geometry.Operator.gradFun_def]
    rw [(hFf x hx).mfderiv_eq]
    rfl
  have hleft : (∫⁻ x in riemannianClosedBallOf g o R, ‖F x - a x‖ₑ ^ 2 ∂μ) =
      ∫⁻ x in riemannianClosedBallOf g o R, ‖f x - a x‖ₑ ^ 2 ∂μ := by
    apply setLIntegral_congr_fun (hg.closedEBall_isCompact o R).measurableSet
    intro x hx
    change ‖F x - a x‖ₑ ^ 2 = ‖f x - a x‖ₑ ^ 2
    rw [(hFf x (hsmall hx)).eq_of_nhds]
  have henergy : (∫⁻ y in riemannianBallOf g o (R + 6 * r),
      ENNReal.ofReal (g.inner y (Geometry.Operator.gradFun g F y)
        (Geometry.Operator.gradFun g F y)) ∂μ) =
      ∫⁻ y in riemannianBallOf g o (R + 6 * r),
        ENNReal.ofReal (g.inner y (Geometry.Operator.gradFun g f y)
          (Geometry.Operator.gradFun g f y)) ∂μ := by
    apply setLIntegral_congr_fun (hopen o (R + 6 * r)).measurableSet
    intro x hx
    change riemannianEDistOf g o x < ENNReal.ofReal (R + 6 * r) at hx
    have hxK : x ∈ K := hx.le
    change ENNReal.ofReal (g.inner x (Geometry.Operator.gradFun g F x)
      (Geometry.Operator.gradFun g F x)) = ENNReal.ofReal (g.inner x
        (Geometry.Operator.gradFun g f x) (Geometry.Operator.gradFun g f x))
    rw [hgEq x hxK]
  refine ⟨s, hsK, hscover, hcont, ?_⟩
  rwa [hleft, henergy] at hbound

/-- Normalized finite approximation retains the model relative-volume ratio. -/
theorem exists_riemannianBall_normalized_finite_average_L2_approximation
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {q R r r₀ ρ : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hr : 0 < r) (hrr₀ : r ≤ r₀) (hρ : R + 6 * r < ρ)
    (hRic : RicciBoundedBelow g
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) (o : M)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (riemannianBallOf g o ρ)) :
    ∃ s : Finset M, (s : Set M) ⊆ riemannianClosedBallOf g o R ∧
      (∀ y ∈ riemannianClosedBallOf g o R, ∃ x ∈ s,
        riemannianEDistOf g y x ≤ ENNReal.ofReal r) ∧
      let a := fun x => s.centerMass
        (fun z => max 0 (2 * r - (riemannianEDistOf g x z).toReal))
        (fun z => ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g z (2 * r)])
      ContinuousOn a (riemannianClosedBallOf g o R) ∧
      (∫⁻ x, ‖f x - a x‖ₑ ^ 2
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) ≤
      ENNReal.ofReal (8 * (2 * r) ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (4 * r)))) *
      ENNReal.ofReal (Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) *
        (7 * r₀)) * (42 : ℝ) ^ Module.finrank ℝ E) ^ 2 *
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (R + 6 * r) /
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R) *
      ∫⁻ y,
        ENNReal.ofReal (g.inner y (Geometry.Operator.gradFun g f y)
          (Geometry.Operator.gradFun g f y))
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (R + 6 * r)] := by
  obtain ⟨s, hsK, hscover, hcont, hbound⟩ :=
    exists_riemannianBall_local_finite_average_L2_approximation g hg hn hq hR.le hr hrr₀
      hρ hRic o hf
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hAK (t : ℝ) : riemannianBallOf g o t ⊆ riemannianClosedBallOf g o t := by
    intro x hx
    exact (show riemannianEDistOf g o x < ENNReal.ofReal t from hx).le
  have hpos {t : ℝ} (ht : 0 < t) : μ (riemannianBallOf g o t) ≠ 0 := by
    apply (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g o)
      continuous_const).measure_ne_zero μ
    refine ⟨o, ?_⟩
    change riemannianEDistOf g o o < ENNReal.ofReal t
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr ht
  have hfin (t : ℝ) : μ (riemannianBallOf g o t) ≠ ⊤ :=
    ((measure_mono (hAK t)).trans_lt (hg.closedEBall_isCompact o t).measure_lt_top).ne
  have hmass := riemannianBallOf_volume_le_hyperbolic_ratio g hg o hq hR
    (by linarith : R ≤ R + 6 * r) (ricciBoundedBelowOn_of_global hRic)
  refine ⟨s, hsK, hscover, hcont, ?_⟩
  exact lintegral_cond_le_of_setLIntegral_le_of_mass_le
    (hpos hR) (hfin R) (hpos (by positivity : 0 < R + 6 * r)) (hfin (R + 6 * r))
    hmass ((lintegral_mono_set (hAK R)).trans hbound)

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
