/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Measure.AverageMetricGoodSet
import RicciFlow.Geometry.Measure.RicciBallNets

/-! Actual averaged metric distortion controls one measurable inner-ball
good set. Its pairwise estimate holds simultaneously over an entire family;
Ricci curvature supplies the finite net and patch-volume estimates. -/

noncomputable section
open Bundle Manifold Set Filter _root_.MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Geometry
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.VolumeComparison
open Geometry.Riemannian.BonnetMyers Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Small actual averaged metric distortion gives one measurable inner-ball
good set with uniform pairwise comparison. Ricci curvature supplies the
cover and patch volumes, so the threshold depends only on dimension,
curvature scale and the requested errors, with no absolute noncollapse. -/
theorem exists_uniform_metric_good_set_of_ricci_family_integral
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (o : M)
    {q r a η ε β : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hscale : q * r ≤ a)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (hε : 0 < ε) (hβ : 0 ≤ β)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    {Y T : Type*} [MetricSpace Y] {F : T → M → Y}
    (hDmeas : Measurable (fun xy : M × M =>
      ⨆ t : T, ‖dist (F t xy.1) (F t xy.2) - dist xy.1 xy.2‖ₑ))
    (hsmall :
      let μ := riemannianVolumeMeasure I M g
      let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
        (4 / η) ^ Module.finrank ℝ E
      (∫⁻ xy in (riemannianBallOf g o r) ×ˢ (riemannianBallOf g o r),
        ⨆ t : T, ‖dist (F t xy.1) (F t xy.2) - dist xy.1 xy.2‖ₑ ∂μ.prod μ) <
        (ENNReal.ofReal (β * ε * r) / (ENNReal.ofReal D) ^ 2) *
          μ (riemannianBallOf g o r) ^ 2) :
    ∃ G ⊆ riemannianBallOf g o (r / 2), MeasurableSet G ∧
      riemannianVolumeMeasure I M g (riemannianBallOf g o (r / 2) \ G) ≤
        ENNReal.ofReal β * riemannianVolumeMeasure I M g (riemannianBallOf g o r) ∧
      ∀ t : T, ∀ x ∈ G, ∀ y ∈ G, |dist (F t x) (F t y) - dist x y| ≤ (3 * η + 2 * ε) * r := by
  classical
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μ := riemannianVolumeMeasure I M g
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite g
  let A := riemannianBallOf g o r
  let S := riemannianBallOf g o (r / 2)
  let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
    (4 / η) ^ Module.finrank ℝ E
  have hD : 0 < D := by positivity
  let m := μ A / ENNReal.ofReal D
  let τ := ENNReal.ofReal β * ENNReal.ofReal (ε * r) * μ A / ENNReal.ofReal D
  have hεr : 0 < ε * r := mul_pos hε hr
  obtain ⟨s, _hsK, hscover, hcard, hpatch⟩ :=
    exists_inner_ball_net_with_volume_control g hEnorm o hq hr hscale hη hηhalf hRic
  let P := fun z : {z // z ∈ s} => riemannianBallOf g z.val (η * r / 2)
  have hP : ∀ z, MeasurableSet (P z) := fun z =>
    (isOpen_lt (continuous_riemannianEDist g z.val) continuous_const).measurableSet
  have hPA : ∀ z, P z ⊆ A := fun z => (hpatch z.val z.property).1
  have hm : ∀ z, m ≤ μ (P z) := fun z => (hpatch z.val z.property).2
  have hcover : ∀ x ∈ S, ∃ z : {z // z ∈ s}, ∀ y ∈ P z, dist x y ≤ 3 * η * r / 2 := by
    intro x hx
    obtain ⟨z, hz, hdist⟩ := hscover x hx
    refine ⟨⟨z, hz⟩, ?_⟩
    intro y hy
    have hh : dist z y < η * r / 2 := by
      change riemannianEDistOf g z y < ENNReal.ofReal (η * r / 2) at hy
      rw [riemannianEDistOf_eq_riemannianEDist g hEnorm,
        ← IsRiemannianManifold.out (I := I), edist_lt_ofReal] at hy
      exact hy
    exact (dist_triangle x z y).trans (by linarith)
  have hbudget : (ENNReal.ofReal (β * ε * r) / (ENNReal.ofReal D) ^ 2) * μ A ^ 2 = τ * m := by
    rw [show β * ε * r = β * (ε * r) by ring, ENNReal.ofReal_mul hβ]
    simp only [τ, m, div_eq_mul_inv]
    rw [ENNReal.inv_pow]
    ring
  have hsmall' : (∫⁻ xy in A ×ˢ A,
      ⨆ t : T, ‖dist (F t xy.1) (F t xy.2) - dist xy.1 xy.2‖ₑ ∂μ.prod μ) < τ * m :=
    hsmall.trans_eq hbudget
  obtain ⟨G, hGS, hG, hbad, hmetric⟩ :=
    exists_uniform_metric_good_set_of_family_pair_integral hDmeas
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
    (riemannianBallOf_mono g o (show r / 2 ≤ r by linarith)) P hP hPA hm hεr hcover hsmall'
  refine ⟨G, hGS, hG, hbad.trans ?_, ?_⟩
  · have hcard' : (Fintype.card {z // z ∈ s} : ℝ≥0∞) ≤ ENNReal.ofReal D := by
      simpa only [Fintype.card_coe] using hcard
    apply (mul_le_mul' hcard' le_rfl).trans_eq
    change ENNReal.ofReal D * (τ / ENNReal.ofReal (ε * r)) = ENNReal.ofReal β * μ A
    simp only [τ, div_eq_mul_inv]
    calc
      _ = (ENNReal.ofReal D * (ENNReal.ofReal D)⁻¹) *
          (ENNReal.ofReal (ε * r) * (ENNReal.ofReal (ε * r))⁻¹) *
          (ENNReal.ofReal β * μ A) := by ring
      _ = _ := by
        rw [ENNReal.mul_inv_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hD)) ENNReal.ofReal_ne_top,
          ENNReal.mul_inv_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hεr)) ENNReal.ofReal_ne_top,
          one_mul, one_mul]
  · intro t x hx y hy
    exact (hmetric t x hx y hy).trans_eq (by ring)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Small actual averaged metric distortion gives one measurable inner-ball
good set with uniform pairwise comparison. Ricci curvature supplies the
cover and patch volumes, so the threshold depends only on dimension,
curvature scale and the requested errors, with no absolute noncollapse. -/
theorem exists_uniform_metric_good_set_of_ricci_pair_integral
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (o : M)
    {q r a η ε β : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hscale : q * r ≤ a)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (hε : 0 < ε) (hβ : 0 ≤ β)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] {F : M → Y} (hF : Measurable F)
    (hsmall :
      let μ := riemannianVolumeMeasure I M g
      let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
        (4 / η) ^ Module.finrank ℝ E
      (∫⁻ xy in (riemannianBallOf g o r) ×ˢ (riemannianBallOf g o r),
        ‖dist (F xy.1) (F xy.2) - dist xy.1 xy.2‖ₑ ∂μ.prod μ) <
        (ENNReal.ofReal (β * ε * r) / (ENNReal.ofReal D) ^ 2) *
          μ (riemannianBallOf g o r) ^ 2) :
    ∃ G ⊆ riemannianBallOf g o (r / 2), MeasurableSet G ∧
      riemannianVolumeMeasure I M g (riemannianBallOf g o (r / 2) \ G) ≤
        ENNReal.ofReal β * riemannianVolumeMeasure I M g (riemannianBallOf g o r) ∧
      ∀ x ∈ G, ∀ y ∈ G, |dist (F x) (F y) - dist x y| ≤ (3 * η + 2 * ε) * r := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hD : Measurable (fun xy : M × M =>
      ‖dist (F xy.1) (F xy.2) - dist xy.1 xy.2‖ₑ) :=
    (((hF.comp measurable_fst).dist (hF.comp measurable_snd)).sub
      (measurable_fst.dist measurable_snd)).enorm
  obtain ⟨G, hGS, hG, hbad, hmetric⟩ := exists_uniform_metric_good_set_of_ricci_family_integral
    g hEnorm o hq hr hscale hη hηhalf hε hβ hRic
    (F := fun _ : Unit => F) (by simpa using hD) (by simpa using hsmall)
  exact ⟨G, hGS, hG, hbad, hmetric Unit.unit⟩

end RicciFlow.Geometry
