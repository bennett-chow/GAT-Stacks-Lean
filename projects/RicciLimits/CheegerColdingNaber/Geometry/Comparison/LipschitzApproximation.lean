/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.FiniteAverageApproximation
import CheegerColdingNaber.Geometry.Comparison.RicciSeparatedCard
import CheegerColdingNaber.Analysis.Convex.DistanceTentLipschitz
import CheegerColdingNaber.Geometry.Measure.BallProbability
import CheegerColdingNaber.Topology.MetricSpace.LipschitzCompactness

/-! Uniformly bounded Lipschitz approximants through prescribed actual isometric embeddings. -/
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


/-- The actual finite averaging approximation needs C1 regularity only on an open buffer. -/
theorem exists_bounded_lipschitz_riemannianBall_finite_average
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {q R r r₀ ρ B : ℝ} (hq : 0 ≤ q) (hR : 0 ≤ R)
    (hr : 0 < r) (hrr₀ : r ≤ r₀) (hρ : R + 6 * r < ρ)
    (hRic : RicciBoundedBelow g
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) (o : M)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (riemannianBallOf g o ρ))
    (hB : 0 ≤ B) (hfB : ∀ x ∈ riemannianBallOf g o ρ, |f x| ≤ B) :
    ∃ s : Finset M, (s : Set M) ⊆ riemannianClosedBallOf g o R ∧
      (∀ y ∈ riemannianClosedBallOf g o R, ∃ x ∈ s,
        riemannianEDistOf g y x ≤ ENNReal.ofReal r) ∧
      let a := fun x => s.centerMass
        (fun z => max 0 (2 * r - (riemannianEDistOf g x z).toReal))
        (fun z => ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g z (2 * r)])
      (∀ x ∈ riemannianClosedBallOf g o R, |a x| ≤ B) ∧
      (∀ x ∈ riemannianClosedBallOf g o R, ∀ y ∈ riemannianClosedBallOf g o R,
        dist (a x) (a y) ≤
          (2 * (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (R + r) /
            hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (r / 3)) ^ 2 * B / r) *
          (riemannianEDistOf g x y).toReal) ∧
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
  obtain ⟨s, hsK, hscover, hssep, hover⟩ :=
    exists_finset_riemannianBall_cover_uniform_overlap g hg hq hR hr hrr₀
      (A := 6) (by norm_num) hRic o
  have hover' (x : M) : ((s.filter (fun z => riemannianEDistOf g z x ≤
      ENNReal.ofReal (6 * r))).card : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) *
        (7 * r₀)) * (42 : ℝ) ^ Module.finrank ℝ E) ^ 2 := by
    simpa only [show (6 : ℝ) + 1 = 7 by norm_num, show (6 : ℝ) * 7 = 42 by norm_num]
      using hover x
  obtain ⟨hcont, hbound⟩ := riemannianBall_finite_average_L2_of_cover g hg hn hq hR hr
    hRic o hF s hsK hscover hover'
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
  have hv (z : M) (hz : z ∈ s) :
      |∫ y, f y ∂μ[|riemannianBallOf g z (2 * r)]| ≤ B := by
    let : IsProbabilityMeasure μ[|riemannianBallOf g z (2 * r)] :=
      isProbabilityMeasure_cond_riemannianBall g hg z (by positivity)
    have hh := norm_integral_le_of_norm_le_const (μ := μ[|riemannianBallOf g z (2 * r)])
      (ProbabilityTheory.ae_cond_of_forall_mem (hopen z (2 * r)).measurableSet
        (fun y hy => show ‖f y‖ ≤ B from by
          simpa only [Real.norm_eq_abs] using hfB y (hKU (hballK z hz hy))))
    simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using hh
  have hcard := card_le_of_riemannian_separated_subset_closedBall g hg hq hR hr hRic o s
    hsK (fun _ hx _ hy hxy => (hssep hx hy hxy).le)
  have hratio : 0 ≤ hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (R + r) /
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (r / 3) := by
    exact (div_pos (hyperbolicRadialVolume_pos hq (by positivity))
      (hyperbolicRadialVolume_pos hq (by positivity))).le
  have hcardR := ENNReal.toReal_mono (by finiteness) hcard
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofReal hratio] at hcardR
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have he (x y : M) : edist x y = riemannianEDistOf g x y :=
    IsRiemannianManifold.out (I := I) x y
  have hd (x y : M) : (riemannianEDistOf g x y).toReal = dist x y := by
    rw [← he, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hcover : ∀ x ∈ riemannianClosedBallOf g o R, ∃ z ∈ s, dist x z ≤ r := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := hscover x hx
    refine ⟨z, hz, ?_⟩
    rwa [← he, edist_dist, ENNReal.ofReal_le_ofReal_iff hr.le] at hxz
  refine ⟨s, hsK, hscover, ?_, ?_, hcont, ?_⟩
  · intro x hx
    simp only [hd]
    exact abs_centerMass_distance_tent_le s id hr x (hcover x hx) hv
  · intro x hx y hy
    simp only [hd]
    apply (dist_centerMass_distance_tent_le s id hr hB hcover hv hx hy).trans
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    apply div_le_div_of_nonneg_right _ hr.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcardR (by norm_num)) hB
  · rwa [hleft, henergy] at hbound

/-- Bounded local functions admit uniformly controlled Lipschitz approximants
through any prescribed actual isometric realization of the ball. -/
theorem exists_lipschitz_ambient_riemannianBall_L2_approximation
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {q R r r₀ ρ B : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hr : 0 < r) (hrr₀ : r ≤ r₀) (hρ : R + 6 * r < ρ)
    (hRic : RicciBoundedBelow g
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) (o : M)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (riemannianBallOf g o ρ))
    (hB : 0 ≤ B) (hfB : ∀ x ∈ riemannianBallOf g o ρ, |f x| ≤ B)
    {Z : Type*} [PseudoMetricSpace Z] (e : riemannianClosedBallOf g o R → Z)
    (he : ∀ x y, edist (e x) (e y) = riemannianEDistOf g (x : M) (y : M)) :
    ∃ F : Z → ℝ,
      LipschitzWith (Real.toNNReal (2 *
        (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (R + r) /
          hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (r / 3)) ^ 2 * B / r)) F ∧
      (∀ z, |F z| ≤ B) ∧
      (∫⁻ x : riemannianClosedBallOf g o R, ‖f x - F (e x)‖ₑ ^ 2
        ∂(riemannianBallProbability g hg o R hR : Measure (riemannianClosedBallOf g o R))) ≤
      ENNReal.ofReal (8 * (2 * r) ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (4 * r)))) *
      ENNReal.ofReal (Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) *
        (7 * r₀)) * (42 : ℝ) ^ Module.finrank ℝ E) ^ 2 *
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (R + 6 * r) /
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R) *
      ∫⁻ y, ENNReal.ofReal (g.inner y (Geometry.Operator.gradFun g f y)
        (Geometry.Operator.gradFun g f y))
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (R + 6 * r)] := by
  obtain ⟨s, _, _, hab, hal, _, hbound⟩ :=
    exists_bounded_lipschitz_riemannianBall_finite_average g hg hn hq hR.le hr hrr₀
      hρ hRic o hf hB hfB
  let μ := riemannianVolumeMeasure I M g
  let a := fun x => s.centerMass
    (fun z => max 0 (2 * r - (riemannianEDistOf g x z).toReal))
    (fun z => ∫ y, f y ∂μ[|riemannianBallOf g z (2 * r)])
  let L := 2 * (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (R + r) /
    hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (r / 3)) ^ 2 * B / r
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hed (x y : M) : edist x y = riemannianEDistOf g x y :=
    IsRiemannianManifold.out (I := I) x y
  have hd (x y : M) : (riemannianEDistOf g x y).toReal = dist x y := by
    rw [← hed, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have heiso : Isometry e := fun x y => (he x y).trans (hed x y).symm
  have hlip : LipschitzWith L.toNNReal (fun x : riemannianClosedBallOf g o R => a x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.coe_toNNReal _ hL, hd] using! hal x x.property y y.property
  obtain ⟨F, hF, hFB, hFa⟩ := heiso.exists_lipschitz_extension_real_of_abs_le hlip hB
    (fun x => hab x x.property)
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
  have hnorm := lintegral_cond_le_of_setLIntegral_le_of_mass_le
    (hpos hR) (hfin R) (hpos (by positivity : 0 < R + 6 * r)) (hfin (R + 6 * r))
    hmass ((lintegral_mono_set (hAK R)).trans hbound)
  refine ⟨F, hF, hFB, ?_⟩
  calc
    _ = ∫⁻ x : riemannianClosedBallOf g o R, ‖f x - a x‖ₑ ^ 2
        ∂(riemannianBallProbability g hg o R hR : Measure (riemannianClosedBallOf g o R)) := by
      apply lintegral_congr
      intro x
      rw [hFa]
    _ = ∫⁻ x, ‖f x - a x‖ₑ ^ 2 ∂μ[|riemannianBallOf g o R] :=
      lintegral_riemannianBallProbability g hg o R hR (fun x => ‖f x - a x‖ₑ ^ 2)
    _ ≤ _ := hnorm

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
