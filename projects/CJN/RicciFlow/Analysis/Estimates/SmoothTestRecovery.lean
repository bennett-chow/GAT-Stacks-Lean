/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.MetricTestRecovery
import Mathlib.Analysis.SpecificLimits.Basic
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Analysis.Calculus.Manifold.LipschitzApproximation
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! Compact smooth recovery of bounded Lipschitz tests on varying complete
manifolds through the original additive distance maps. The scalar error,
support and actual Riemannian gradient bounds are explicit. This does not
identify an optimal singular Dirichlet-energy recovery sequence. -/

noncomputable section
open Set Metric
open scoped NNReal

open Bundle Manifold
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A bounded Lipschitz limit test is recovered by an actual compact smooth
function on a complete source manifold. Scalar error, support and the genuine
Riemannian gradient bound are all controlled explicitly by the same distance map. -/
theorem exists_smooth_test_of_distance_error
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {Y : Type*} [PseudoMetricSpace Y] (o : M) (z : Y)
    {r a b R δ ε : ℝ} (hb : 0 < b) (hR : 0 < R) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hra : r + δ ≤ a) (hab : a < b) (hbR : b < R)
    (F : riemannianClosedBallOf g o R → Y)
    (hbase : F ⟨o, by
      change riemannianEDistOf g o o ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩ = z)
    (hF : ∀ x y : riemannianClosedBallOf g o R,
      |dist (F x) (F y) - (riemannianEDistOf g (x : M) y).toReal| ≤ δ)
    {φ : Y → ℝ} {L C : ℝ≥0} (hφ : LipschitzWith L φ) (hC : ∀ y, |φ y| ≤ C)
    (hsupp : tsupport φ ⊆ Metric.closedBall z r) :
    ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧ HasCompactSupport u ∧
      tsupport u ⊆ riemannianBallOf g o R ∧
      (∀ x, |u x| ≤ C + ε) ∧
      (∀ x : riemannianClosedBallOf g o R, |u x - φ (F x)| ≤ ε + (L : ℝ) * δ) ∧
      (∀ x, normGradSqFun g u x ≤ ((C : ℝ) / (b - a) + L + ε) ^ 2) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : MetricSpace M := Geometry.Riemannian.HopfRinow.riemMetricSpace (I := I) (M := M)
  have he (x y : M) : edist x y = riemannianEDistOf g x y :=
    IsRiemannianManifold.out (I := I) x y
  have hball : riemannianBallOf g o R = Metric.ball o R := by
    ext x
    change riemannianEDistOf g o x < ENNReal.ofReal R ↔ dist x o < R
    rw [← he, edist_dist, dist_comm o x, ENNReal.ofReal_lt_ofReal_iff hR]
  have hclosed (t : ℝ) (ht : 0 ≤ t) :
      riemannianClosedBallOf g o t = Metric.closedBall o t := by
    ext x
    change riemannianEDistOf g o x ≤ ENNReal.ofReal t ↔ dist x o ≤ t
    rw [← he, edist_dist, dist_comm o x, ENNReal.ofReal_le_ofReal_iff ht]
  let F' : Metric.closedBall o R → Y :=
    fun x => F ⟨x, (by simpa only [hclosed R hR.le] using x.property)⟩
  have hbase' : F' ⟨o, Metric.mem_closedBall_self hR.le⟩ = z := hbase
  have hF' (x y : Metric.closedBall o R) :
      |dist (F' x) (F' y) - dist (x : M) y| ≤ δ := by
    have hh := hF ⟨x, (by simpa only [hclosed R hR.le] using x.property)⟩
      ⟨y, (by simpa only [hclosed R hR.le] using y.property)⟩
    simpa only [← he, edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hh
  have hcompact : IsCompact (Metric.closedBall o b) := by
    rw [← hclosed b hb.le]
    exact hg.closedEBall_isCompact o b
  obtain ⟨v, hv, hvc, hvsupp, hvbound, hverr⟩ :=
    exists_compact_lipschitz_test_of_distance_error o z hR hδ hra hab hbR hcompact F'
      hbase' hF' hφ hC hsupp
  let K := C * Real.toNNReal (1 / (b - a)) + L
  have hK : (K : ℝ) = (C : ℝ) / (b - a) + L := by
    dsimp only [K]
    rw [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    ring
  have hvintrinsic : ∀ x y, edist (v x) (v y) ≤ (K : ℝ≥0∞) * riemannianEDistOf g x y := by
    intro x y
    rw [← he]
    exact hv x y
  obtain ⟨u, hu, huc, husupp, huerr, hud⟩ :=
    Geometry.exists_contMDiff_approximation_of_lipschitz_hasCompactSupport g
      hvintrinsic hvc (U₀ := riemannianBallOf g o R)
      (by rw [hball]; exact Metric.isOpen_ball) (by rwa [hball]) hε
  refine ⟨u, hu, huc, husupp, ?_, ?_, ?_⟩
  · intro x
    have ht := abs_sub_le (u x) (v x) 0
    simp only [sub_zero] at ht
    linarith only [ht, (huerr x).le, hvbound x]
  · intro x
    have hvx := hverr ⟨x, (by simpa only [hclosed R hR.le] using x.property)⟩
    have ht := abs_sub_le (u x) (v x) (φ (F x))
    exact ht.trans (add_le_add (huerr x).le hvx)
  · intro x
    have hd := hud x (gradFun g u x)
    rw [← inner_gradFun g u x (gradFun g u x)] at hd
    have hq := metric_inner_self_nonneg g x (gradFun g u x)
    rw [abs_of_nonneg hq] at hd
    have hsq := Real.sq_sqrt hq
    have hsqrt := Real.sqrt_nonneg (g.inner x (gradFun g u x) (gradFun g u x))
    have hnorm : Real.sqrt (g.inner x (gradFun g u x) (gradFun g u x)) ≤ (K : ℝ) + ε := by
      nlinarith [K.coe_nonneg]
    change g.inner x (gradFun g u x) (gradFun g u x) ≤ _
    rw [← hK]
    nlinarith [K.coe_nonneg]

/-- Through a fixed buffered family of actual distance approximations, a bounded
Lipschitz limit test has compact smooth source representatives with a common
gradient bound and scalar errors vanishing uniformly on the varying source balls. -/
theorem exists_smooth_test_family_of_distance_error
    (N : ℕ → Type*) [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)]
    [∀ i, T2Space (TangentBundle I (N i))] [∀ i, SigmaCompactSpace (N i)]
    [∀ i, ConnectedSpace (N i)]
    (g : ∀ i, SmoothRiemannianMetric I (N i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    {Y : Type*} [PseudoMetricSpace Y] (o : ∀ i, N i) (z : Y)
    {r a b R : ℝ} (hb : 0 < b) (hR : 0 < R) (hab : a < b) (hbR : b < R)
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i) (hδlim : Filter.Tendsto δ Filter.atTop (𝓝 0))
    (hra : ∀ i, r + δ i ≤ a)
    (F : ∀ i, riemannianClosedBallOf (g i) (o i) R → Y)
    (hbase : ∀ i, F i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩ = z)
    (hF : ∀ i (x y : riemannianClosedBallOf (g i) (o i) R),
      |dist (F i x) (F i y) - (riemannianEDistOf (g i) (x : N i) y).toReal| ≤ δ i)
    {φ : Y → ℝ} {L C : ℝ≥0} (hφ : LipschitzWith L φ) (hC : ∀ y, |φ y| ≤ C)
    (hsupp : tsupport φ ⊆ Metric.closedBall z r) :
    ∃ u : ∀ i, N i → ℝ,
      (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u i)) ∧ (∀ i, HasCompactSupport (u i)) ∧
      (∀ i, tsupport (u i) ⊆ riemannianBallOf (g i) (o i) R) ∧
      (∀ i x, |u i x| ≤ C + 1) ∧
      (∀ i x, normGradSqFun (g i) (u i) x ≤ ((C : ℝ) / (b - a) + L + 1) ^ 2) ∧
      (∀ τ : ℝ, 0 < τ → ∀ᶠ i in Filter.atTop,
        ∀ x : riemannianClosedBallOf (g i) (o i) R, |u i x - φ (F i x)| < τ) := by
  let ε := fun i : ℕ => 1 / ((i : ℝ) + 1)
  have hε (i : ℕ) : 0 < ε i := by dsimp only [ε]; positivity
  have hεle (i : ℕ) : ε i ≤ 1 := by
    dsimp only [ε]
    apply (div_le_one (by positivity)).mpr
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  have hεlim : Filter.Tendsto ε Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose u hu huc husupp hubound huerr hugrad using fun i =>
    exists_smooth_test_of_distance_error (g i) (hg i) (o i) z hb hR (hδ i) (hε i)
      (hra i) hab hbR (F i) (hbase i) (hF i) hφ hC hsupp
  refine ⟨u, hu, huc, husupp, ?_, ?_, ?_⟩
  · intro i x
    exact (hubound i x).trans (add_le_add le_rfl (hεle i))
  · intro i x
    have hgap : 0 < b - a := sub_pos.mpr hab
    have hK0 : 0 ≤ (C : ℝ) / (b - a) + L := by positivity
    have hi := hugrad i x
    nlinarith only [hi, hε i, hεle i, hK0]
  · have hlim : Filter.Tendsto (fun i => ε i + (L : ℝ) * δ i) Filter.atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using hεlim.add (hδlim.const_mul (L : ℝ))
    intro τ hτ
    filter_upwards [hlim.eventually (Iio_mem_nhds hτ)] with i hi
    intro x
    exact (huerr i x).trans_lt hi

/-- Vanishing distortion alone eventually supplies the support collar. The
recovery family retains the original approximation maps and all original indices;
before the collar holds the smooth representative is chosen to be zero. -/
theorem exists_smooth_test_family_of_tendsto_distance_error
    (N : ℕ → Type*) [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)]
    [∀ i, T2Space (TangentBundle I (N i))] [∀ i, SigmaCompactSpace (N i)]
    [∀ i, ConnectedSpace (N i)]
    (g : ∀ i, SmoothRiemannianMetric I (N i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    {Y : Type*} [PseudoMetricSpace Y] (o : ∀ i, N i) (z : Y)
    {r a b R : ℝ} (hb : 0 < b) (hR : 0 < R) (hab : a < b) (hbR : b < R)
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i) (hδlim : Filter.Tendsto δ Filter.atTop (𝓝 0))
    (hra : r < a)
    (F : ∀ i, riemannianClosedBallOf (g i) (o i) R → Y)
    (hbase : ∀ i, F i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩ = z)
    (hF : ∀ i (x y : riemannianClosedBallOf (g i) (o i) R),
      |dist (F i x) (F i y) - (riemannianEDistOf (g i) (x : N i) y).toReal| ≤ δ i)
    {φ : Y → ℝ} {L C : ℝ≥0} (hφ : LipschitzWith L φ) (hC : ∀ y, |φ y| ≤ C)
    (hsupp : tsupport φ ⊆ Metric.closedBall z r) :
    ∃ u : ∀ i, N i → ℝ,
      (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u i)) ∧ (∀ i, HasCompactSupport (u i)) ∧
      (∀ i, tsupport (u i) ⊆ riemannianBallOf (g i) (o i) R) ∧
      (∀ i x, |u i x| ≤ C + 1) ∧
      (∀ i x, normGradSqFun (g i) (u i) x ≤ ((C : ℝ) / (b - a) + L + 1) ^ 2) ∧
      (∀ τ : ℝ, 0 < τ → ∀ᶠ i in Filter.atTop,
        ∀ x : riemannianClosedBallOf (g i) (o i) R, |u i x - φ (F i x)| < τ) := by
  let ε := fun i : ℕ => 1 / ((i : ℝ) + 1)
  have hε (i : ℕ) : 0 < ε i := by dsimp only [ε]; positivity
  have hεle (i : ℕ) : ε i ≤ 1 := by
    dsimp only [ε]
    apply (div_le_one (by positivity)).mpr
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  have hεlim : Filter.Tendsto ε Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hgap : 0 < b - a := sub_pos.mpr hab
  have hK0 : 0 ≤ (C : ℝ) / (b - a) + L := by positivity
  have hdata (i : ℕ) : ∃ u : N i → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧ HasCompactSupport u ∧
      tsupport u ⊆ riemannianBallOf (g i) (o i) R ∧
      (∀ x, |u x| ≤ C + 1) ∧
      (∀ x, normGradSqFun (g i) u x ≤ ((C : ℝ) / (b - a) + L + 1) ^ 2) ∧
      (r + δ i ≤ a → ∀ x : riemannianClosedBallOf (g i) (o i) R,
        |u x - φ (F i x)| ≤ ε i + (L : ℝ) * δ i) := by
    by_cases hi : r + δ i ≤ a
    · obtain ⟨u, hu, huc, husupp, hubound, huerr, hugrad⟩ :=
        exists_smooth_test_of_distance_error (g i) (hg i) (o i) z hb hR (hδ i) (hε i)
          hi hab hbR (F i) (hbase i) (hF i) hφ hC hsupp
      refine ⟨u, hu, huc, husupp, ?_, ?_, fun _ => huerr⟩
      · intro x
        exact (hubound x).trans (add_le_add le_rfl (hεle i))
      · intro x
        have hx := hugrad x
        nlinarith only [hx, hε i, hεle i, hK0]
    · refine ⟨fun _ => 0, contMDiff_const, HasCompactSupport.zero, ?_, ?_, ?_, ?_⟩
      · simp [tsupport]
      · intro x
        change |(0 : ℝ)| ≤ C + 1
        rw [abs_zero]
        positivity
      · intro x
        have hz : normGradSqFun (g i) (fun _ : N i => (0 : ℝ)) x = 0 :=
          normGradSqFun_eq_zero_iff.mpr (by simp)
        rw [hz]
        exact sq_nonneg _
      · exact fun hh => (hi hh).elim
  choose u hu huc husupp hubound hugrad huerr using hdata
  refine ⟨u, hu, huc, husupp, hubound, hugrad, ?_⟩
  have hsmall : ∀ᶠ i in Filter.atTop, r + δ i ≤ a := by
    have hm := hδlim.eventually (Iio_mem_nhds (sub_pos.mpr hra))
    filter_upwards [hm] with i hi
    linarith only [hi]
  have hlim : Filter.Tendsto (fun i => ε i + (L : ℝ) * δ i) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hεlim.add (hδlim.const_mul (L : ℝ))
  intro τ hτ
  filter_upwards [hsmall, hlim.eventually (Iio_mem_nhds hτ)] with i hi he
  intro x
  exact (huerr i hi x).trans_lt he

end RicciFlow.Analysis.Estimates
