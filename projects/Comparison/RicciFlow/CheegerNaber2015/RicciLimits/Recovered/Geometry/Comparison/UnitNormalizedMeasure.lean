/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Comparison.InteriorBallComparison

/-!
# Fixed-radius limits with unit-ball volume normalization

The denominator is the actual Vol(B_1) of each source. Positive limiting unit-ball
mass follows from full support; interior null spheres and moving-ball convergence
identify the inverse weights. This supplies the local normalization step in
Cheeger--Colding I, (1.5)--(1.7), Theorems 1.6 and 1.10. Compatible pointed
exhaustion still requires the original maps to agree across radii.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory NNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry BonnetMyers _root_.Metric Filter _root_.Topology Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Normalize a prescribed actual measured realization by unit-ball volume without
further extraction. -/
theorem unit_normalized_limit_of_riemannianBall_realization
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q R : ℝ} (hq : 0 ≤ q) (hR : 1 < R)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ n, riemannianClosedBallOf (g n) (o n) R → Z)
    (he : ∀ n x y, edist (e n x) (e n y) = riemannianEDistOf (g n) (x : M n) (y : M n))
    (L : TopologicalSpace.NonemptyCompacts Z) (ν : ProbabilityMeasure Z) (p : L) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun n => hausdorffDist (Set.range (e n)) (L : Set Z)) atTop (𝓝 0) →
    Tendsto (fun n => (riemannianBallProbability (g n) (hg n) (o n) R
      (zero_lt_one.trans hR)).map (e n)) atTop (𝓝 ν) →
    Tendsto (fun n => e n ⟨o n, by
      change riemannianEDistOf (g n) (o n) (o n) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 (p : Z)) →
    let μ : FiniteMeasure Z := (ν (closedBall (p : Z) 1))⁻¹ • ν.toFiniteMeasure
    Tendsto (fun n =>
      (riemannianVolumeMeasure I (M n) (g n) (riemannianBallOf (g n) (o n) R) /
        riemannianVolumeMeasure I (M n) (g n) (riemannianBallOf (g n) (o n) 1)).toNNReal •
          ((riemannianBallProbability (g n) (hg n) (o n) R (zero_lt_one.trans hR)).map
            (e n)).toFiniteMeasure) atTop (𝓝 μ) ∧
      (μ : Measure Z).support = (L : Set Z) ∧
      μ (ball (p : Z) 1) = 1 ∧ μ (ball (p : Z) R) = μ.mass ∧
      ∀ z ∈ (L : Set Z), ∀ r : ℝ, 0 < r → dist z (p : Z) + r < R →
        (μ : Measure Z) (sphere z r) = 0 := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hL hν hp
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hsupp := support_eq_of_riemannianBall_realization M g hg o hq hRpos hRic e he L ν hL hν
  have hinterior := measure_openBall_riemannian_measured_limit_eq_one M g hg o hq hRpos
    hRic e he ν (p : Z) hν hp
  let oi (n : ℕ) : riemannianClosedBallOf (g n) (o n) R := ⟨o n, by
    change riemannianEDistOf (g n) (o n) (o n) ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]; exact bot_le⟩
  let νs := fun n =>
    ((riemannianBallProbability (g n) (hg n) (o n) R hRpos).map (e n)).toFiniteMeasure
  have hsphere : (ν : Measure Z) (sphere p 1) = 0 :=
    measured_riemannian_limit_sphere_null (fun n => M n) (fun n => g n)
      (fun n => hg n) (fun n => o n) hq hRpos (fun n => hRic n) e he oi
      ν p p zero_lt_one (by simpa only [dist_self, zero_add] using hR) hν hp hp
  have hballpos : 0 < (ν : Measure Z) (ball p 1) :=
    (Measure.mem_support_iff_forall (p : Z)).mp (hsupp.symm ▸ p.property) _
      (ball_mem_nhds _ zero_lt_one)
  have hpos : ν (closedBall p 1) ≠ 0 := by
    apply ENNReal.coe_ne_zero.mp
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact (hballpos.trans_le (measure_mono ball_subset_closedBall)).ne'
  have heq : ν (closedBall p 1) = ν (ball p 1) := by
    apply ENNReal.coe_injective
    simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    rw [← closedBall_sdiff_sphere, measure_sdiff_null hsphere]
  have hνfinite : Tendsto νs atTop (𝓝 ν.toFiniteMeasure) :=
    ProbabilityMeasure.toFiniteMeasure_continuous.tendsto ν |>.comp hν
  have hmass := FiniteMeasure.tendsto_closedBall_of_sphere_null
    hνfinite hp (rs := fun _ => 1) tendsto_const_nhds hsphere
  let c : ℝ≥0 := (ν (closedBall p 1))⁻¹
  let μ : FiniteMeasure Z := c • ν.toFiniteMeasure
  have hc : c ≠ 0 := inv_ne_zero hpos
  have hweight (n : ℕ) : (νs n (closedBall (e n (oi n)) 1))⁻¹ =
      (riemannianVolumeMeasure I (M n) (g n)
        (riemannianBallOf (g n) (o n) R) /
       riemannianVolumeMeasure I (M n) (g n)
        (riemannianBallOf (g n) (o n) 1)).toNNReal := by
    have hsub : riemannianClosedBallOf (g n) (o n) 1 ⊆
        riemannianBallOf (g n) (o n) R := by
      intro y hy
      exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hRpos).mpr hR)
    have hm := map_riemannianBallProbability_closedBall_of_subset
      (g n) (hg n) (o n) hRpos zero_lt_one (e n) (he n) (oi n) hsub
    have hm' := congrArg ENNReal.toNNReal hm
    change νs n (closedBall (e n (oi n)) 1) = _ at hm'
    rw [hm', ENNReal.toNNReal_mul, ENNReal.toNNReal_inv, mul_inv_rev, inv_inv,
      ENNReal.toNNReal_div, div_eq_mul_inv, mul_comm]
  have hconv := (hmass.inv₀ hpos).smul hνfinite
  have hsuppμ : (μ : Measure Z).support = (L : Set Z) := by
    rw [← hsupp]
    ext z
    simp only [Measure.mem_support_iff_forall, μ, FiniteMeasure.toMeasure_smul,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
      Measure.smul_apply, smul_eq_mul, ENNReal.smul_def, pos_iff_ne_zero,
      mul_ne_zero_iff, ENNReal.coe_ne_zero]
    constructor
    · intro h U hU
      exact (h U hU).2
    · intro h U hU
      exact ⟨hc, h U hU⟩
  have hunit : μ (ball p 1) = 1 := by
    simp only [μ, FiniteMeasure.smul_apply, smul_eq_mul,
      ProbabilityMeasure.toFiniteMeasure_apply_eq_apply]
    rw [← heq]
    exact inv_mul_cancel₀ hpos
  have hfull : μ (ball p R) = μ.mass := by
    have hh : ν (ball p R) = 1 := by
      apply ENNReal.coe_injective
      simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_one]
        using hinterior
    simp only [μ, FiniteMeasure.smul_apply, ProbabilityMeasure.toFiniteMeasure_apply_eq_apply,
      hh, smul_eq_mul, mul_one, FiniteMeasure.mass, ProbabilityMeasure.coeFn_univ]
  have hnull (z : Z) (hz : z ∈ (L : Set Z)) (r : ℝ) (hr : 0 < r)
      (hm : dist z p + r < R) : (μ : Measure Z) (sphere z r) = 0 := by
    obtain ⟨x, hx, _⟩ := exists_centers_tendsto_riemannianBall_volume
      (fun n => M n) (fun n => g n) (fun n => hg n) (fun n => o n)
      hq hRpos (fun n => hRic n) e he L hL ν p z hz hν hp
    have hs := measured_riemannian_limit_sphere_null
      (fun n => M n) (fun n => g n) (fun n => hg n) (fun n => o n)
      hq hRpos (fun n => hRic n) e he x ν p z hr hm hν hp hx
    simp only [μ, FiniteMeasure.toMeasure_smul,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, Measure.smul_apply,
      hs, smul_zero]
  refine ⟨?_, hsuppμ, hunit, hfull, hnull⟩
  exact hconv.congr' (Eventually.of_forall fun n => by rw [hweight n])

/-- Fixed reference balls admit actual weak limits with one unit-ball normalization. -/
theorem exists_unit_normalized_riemannianBall_subseq
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q R : ℝ} (hq : 0 ≤ q) (hR : 1 < R)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z),
        let : MeasurableSpace Z := borel Z
        let : BorelSpace Z := ⟨rfl⟩
        ∃ (e : ∀ n, riemannianClosedBallOf (g (φ n)) (o (φ n)) R → Z),
          (∀ n x y, edist (e n x) (e n y) =
            riemannianEDistOf (g (φ n)) (x : M (φ n)) (y : M (φ n))) ∧
          ∃ (L : TopologicalSpace.NonemptyCompacts Z) (μ : FiniteMeasure Z) (p : Z),
            Tendsto (fun n => hausdorffDist (range (e n)) (L : Set Z)) atTop (𝓝 0) ∧
            Tendsto (fun n =>
              (riemannianVolumeMeasure I (M (φ n)) (g (φ n))
                (riemannianBallOf (g (φ n)) (o (φ n)) R) /
               riemannianVolumeMeasure I (M (φ n)) (g (φ n))
                (riemannianBallOf (g (φ n)) (o (φ n)) 1)).toNNReal •
                  ((riemannianBallProbability (g (φ n)) (hg (φ n)) (o (φ n)) R
                    (zero_lt_one.trans hR)).map (e n)).toFiniteMeasure)
              atTop (𝓝 μ) ∧
            (μ : Measure Z).support = (L : Set Z) ∧ p ∈ (L : Set Z) ∧
            (L : Set Z) ⊆ closedBall p R ∧
            Tendsto (fun n => e n ⟨o (φ n), by
              change riemannianEDistOf (g (φ n)) (o (φ n)) (o (φ n)) ≤ ENNReal.ofReal R
              rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) ∧
            μ (ball p 1) = 1 ∧ μ (ball p R) = μ.mass ∧
            ∀ z ∈ (L : Set Z), ∀ r : ℝ, 0 < r → dist z p + r < R →
              (μ : Measure Z) (sphere z r) = 0 := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  have hRpos : 0 < R := zero_lt_one.trans hR
  obtain ⟨φ, hφ, Z, mZ, cZ, h⟩ :=
    exists_pointed_measured_riemannianBall_subseq_with_interior_mass M g hg o hq hRpos hRic
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  obtain ⟨e, he, L, ν, p, hL, hν, _, _, hpL, hLball, hp, _⟩ := h
  obtain ⟨hconv, hsupp, hunit, hfull, hnull⟩ :=
    unit_normalized_limit_of_riemannianBall_realization
      (fun n => M (φ n)) (fun n => g (φ n)) (fun n => hg (φ n)) (fun n => o (φ n))
      hq hR (fun n => hRic (φ n)) e he L ν ⟨p, hpL⟩ hL hν hp
  exact ⟨φ, hφ, Z, mZ, cZ, e, he, L, _, p, hL, hconv, hsupp, hpL, hLball, hp,
    hunit, hfull, hnull⟩
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
