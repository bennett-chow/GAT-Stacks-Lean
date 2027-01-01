/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.SmoothTestRecovery
import DifferentialGeometry.Geometry.Metric.Distance.CompactMinimizer

/-! Sharp compact scalar test recovery through actual distance maps.
Soft thresholding supplies a zero collar. Minimizing paths justify extension
by zero with unchanged Lipschitz constant before smooth approximation. -/

noncomputable section
open Set Metric Filter Bundle Manifold
open scoped NNReal ENNReal Manifold ContDiff Topology
namespace RicciFlow.Analysis.Estimates

private theorem softThreshold_properties {ε : ℝ} (hε : 0 ≤ ε) :
    let T := fun t : ℝ => max (t - ε) (min 0 (t + ε))
    LipschitzWith 1 T ∧ (∀ t, |T t - t| ≤ ε) ∧
      (∀ t, |T t| ≤ |t|) ∧ (∀ t, |t| ≤ ε → T t = 0) := by
  let T := fun t : ℝ => max (t - ε) (min 0 (t + ε))
  have hminus : LipschitzWith 1 (fun t : ℝ => t - ε) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, sub_sub_sub_cancel_right, NNReal.coe_one, one_mul, le_refl]
  have hplus : LipschitzWith 1 (fun t : ℝ => t + ε) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, add_sub_add_right_eq_sub, NNReal.coe_one, one_mul, le_refl]
  have hT : LipschitzWith 1 T := by
    simpa only [max_self] using hminus.max (hplus.const_min 0)
  have hparts (t : ℝ) : |T t - t| ≤ ε ∧ |T t| ≤ |t| ∧ (|t| ≤ ε → T t = 0) := by
    by_cases hp : ε ≤ t
    · have heq : T t = t - ε := by
        dsimp only [T]
        rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      rw [heq, abs_of_nonneg (sub_nonneg.mpr hp), abs_of_nonneg (hε.trans hp)]
      constructor
      · simp only [sub_sub_cancel_left, abs_neg, abs_of_nonneg hε, le_refl]
      constructor
      · linarith
      · intro h; linarith
    · by_cases hn : t ≤ -ε
      · have heq : T t = t + ε := by
          dsimp only [T]
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        rw [heq, abs_of_nonpos (by linarith : t + ε ≤ 0),
          abs_of_nonpos (by linarith : t ≤ 0)]
        constructor
        · simp only [add_sub_cancel_left, abs_of_nonneg hε, le_refl]
        constructor
        · linarith
        · intro h; linarith
      · have heq : T t = 0 := by
          dsimp only [T]
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        rw [heq]
        simp only [zero_sub, abs_neg, abs_zero]
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_nonneg t, fun _ => trivial⟩
  exact ⟨hT, fun t => (hparts t).1, fun t => (hparts t).2.1, fun t => (hparts t).2.2⟩

private theorem lipschitzWith_zero_pasting_of_sphere_crossing
    {X : Type*} [PseudoMetricSpace X] (o : X) (b : ℝ) {f : X → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hz : ∀ x, dist x o = b → f x = 0)
    (hcross : ∀ x y, dist x o ≤ b → b < dist y o →
      ∃ z, dist z o = b ∧ dist x z ≤ dist x y) :
    LipschitzWith L (fun x => if dist x o ≤ b then f x else 0) := by
  have hbound (x y : X) (hx : dist x o ≤ b) (hy : b < dist y o) :
      |f x| ≤ (L : ℝ) * dist x y := by
    obtain ⟨z, hzdist, hzx⟩ := hcross x y hx hy
    have h := hf.dist_le_mul x z
    rw [hz z hzdist, Real.dist_eq, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hzx L.coe_nonneg)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hx : dist x o ≤ b
  · by_cases hy : dist y o ≤ b
    · simpa only [ite_eq_left hx, ite_eq_left hy] using hf.dist_le_mul x y
    · simpa only [ite_eq_left hx, ite_eq_right hy, Real.dist_eq, sub_zero] using
        hbound x y hx (lt_of_not_ge hy)
  · by_cases hy : dist y o ≤ b
    · simpa only [ite_eq_right hx, ite_eq_left hy, Real.dist_eq, zero_sub,
        abs_neg, dist_comm y x] using
        hbound y x hy (lt_of_not_ge hx)
    · simp only [ite_eq_right hx, ite_eq_right hy, dist_self]
      positivity

open DifferentialGeometry Geometry.Operator Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Actual compact Lipschitz recovery preserves the target Lipschitz constant.
A distortion-sized soft threshold vanishes on a collar; minimizing source
paths then justify extension by zero without a support-gradient penalty. -/
theorem exists_compact_intrinsic_lipschitz_test_of_distance_error
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {Y : Type*} [PseudoMetricSpace Y] (o : M) (z : Y)
    {r a b R δ : ℝ} (hb : 0 < b) (hR : 0 < R) (hδ : 0 ≤ δ)
    (hra : r + δ ≤ a) (hab : a < b) (hbR : b < R)
    (F : riemannianClosedBallOf g o R → Y)
    (hbase : F ⟨o, by
      change riemannianEDistOf g o o ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩ = z)
    (hF : ∀ x y : riemannianClosedBallOf g o R,
      |dist (F x) (F y) - (riemannianEDistOf g (x : M) y).toReal| ≤ δ)
    {φ : Y → ℝ} {L C : ℝ≥0} (hφ : LipschitzWith L φ) (hC : ∀ y, |φ y| ≤ C)
    (hsupp : tsupport φ ⊆ Metric.closedBall z r) :
    ∃ u : M → ℝ,
      (∀ x y, edist (u x) (u y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y) ∧
      HasCompactSupport u ∧ tsupport u ⊆ riemannianBallOf g o R ∧
      (∀ x, |u x| ≤ C) ∧
      (∀ x : riemannianClosedBallOf g o R, |u x - φ (F x)| ≤ 2 * (L : ℝ) * δ) := by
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
  have hzero (x : Metric.closedBall o R) (hx : a < dist (x : M) o) : φ (F' x) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hn
    have hp := hsupp hn
    have hd := (abs_le.mp (hF' x ⟨o, Metric.mem_closedBall_self hR.le⟩)).1
    rw [hbase'] at hd
    change dist (F' x) z ≤ r at hp
    change -δ ≤ dist (F' x) z - dist (x : M) o at hd
    linarith only [hp, hd, hx, hra]
  obtain ⟨v, hv, hvbound, hverr⟩ := exists_bounded_lipschitz_test_of_distance_error
    (Metric.nonempty_closedBall.mpr hR.le) F' hδ
    (fun x y => by have hh := (abs_le.mp (hF' x y)).2; linarith only [hh]) hφ hC
  let e := (L : ℝ) * δ
  let T := fun t : ℝ => max (t - e) (min 0 (t + e))
  obtain ⟨hT, hTerr, hTbound, hTzero⟩ := softThreshold_properties (mul_nonneg L.coe_nonneg hδ)
  have hTv : LipschitzWith L (fun x => T (v x)) := by
    simpa only [one_mul, Function.comp_def] using hT.comp hv
  have hTvzero (x : M) (hx : dist x o = b) : T (v x) = 0 := by
    apply hTzero
    have hm : x ∈ Metric.closedBall o R := hx.le.trans hbR.le
    have hz := hzero ⟨x, hm⟩ (by rw [hx]; exact hab)
    simpa only [hz, sub_zero] using hverr ⟨x, hm⟩
  have hcross (x y : M) (hx : dist x o ≤ b) (hy : b < dist y o) :
      ∃ w, dist w o = b ∧ dist x w ≤ dist x y := by
    have hdR : riemannianEDistOf g x y < ENNReal.ofReal (dist x y + 1) := by
      rw [← he, edist_dist]
      exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
    obtain ⟨γ, hγ0, hγd, hγcont, hγdist⟩ :=
      Geometry.Riemannian.exists_distance_parametrized_minimizer_of_isCompact_riemannianClosedBall
        g x y hdR (hg.closedEBall_isCompact x (dist x y + 1))
    have hd : (riemannianEDistOf g x y).toReal = dist x y := by
      rw [← he, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
    rw [hd] at hγd hγcont hγdist
    have hc : ContinuousOn (fun t => dist (γ t) o) (Icc 0 (dist x y)) :=
      continuous_dist.comp_continuousOn (hγcont.continuousOn.prodMk continuousOn_const)
    obtain ⟨t, ht, htb⟩ := intermediate_value_Icc dist_nonneg hc
      (show b ∈ Icc (dist (γ 0) o) (dist (γ (dist x y)) o) by
        rw [hγ0, hγd]; exact ⟨hx, hy.le⟩)
    refine ⟨γ t, htb, ?_⟩
    have heq := congrArg ENNReal.toReal (hγdist 0 ⟨le_rfl, dist_nonneg⟩ t ht)
    rw [hγ0, ← he, edist_dist, ENNReal.toReal_ofReal dist_nonneg,
      ENNReal.toReal_ofReal (abs_nonneg _), zero_sub, abs_neg, abs_of_nonneg ht.1] at heq
    exact heq.trans_le ht.2
  let u := fun x => if dist x o ≤ b then T (v x) else 0
  have hu : LipschitzWith L u :=
    lipschitzWith_zero_pasting_of_sphere_crossing o b hTv hTvzero hcross
  have husupp : tsupport u ⊆ Metric.closedBall o b := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hn
    exact hx (ite_eq_right hn)
  have hc : IsCompact (Metric.closedBall o b) := by
    rw [← hclosed b hb.le]
    exact hg.closedEBall_isCompact o b
  refine ⟨u, ?_, hc.of_isClosed_subset (isClosed_tsupport u) husupp, ?_, ?_, ?_⟩
  · intro x y
    rw [← he]
    exact hu x y
  · rw [hball]
    exact husupp.trans (Metric.closedBall_subset_ball hbR)
  · intro x
    dsimp only [u]
    split_ifs
    · exact (hTbound _).trans (hvbound x)
    · simpa only [abs_zero] using C.coe_nonneg
  · intro x
    let x' : Metric.closedBall o R := ⟨x, by simpa only [hclosed R hR.le] using x.property⟩
    by_cases hx : dist (x : M) o ≤ b
    · change |(if dist (x : M) o ≤ b then T (v x) else 0) - φ (F x)| ≤ _
      rw [ite_eq_left hx]
      have ht := abs_sub_le (T (v x)) (v x) (φ (F x))
      have herr := hverr x'
      have hte := hTerr (v x)
      dsimp only [e] at hte
      linarith only [ht, herr, hte]
    · change |(if dist (x : M) o ≤ b then T (v x) else 0) - φ (F x)| ≤ _
      have hz := hzero x' (hab.trans (lt_of_not_ge hx))
      change φ (F x) = 0 at hz
      rw [ite_eq_right hx, hz, sub_self, abs_zero]
      positivity

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Smooth recovery retains the target Lipschitz bound up to an arbitrarily
small smoothing error, without a fixed support-buffer gradient loss. -/
theorem exists_smooth_test_of_distance_error_sharp_gradient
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
      (∀ x : riemannianClosedBallOf g o R, |u x - φ (F x)| ≤ ε + 2 * (L : ℝ) * δ) ∧
      (∀ x, normGradSqFun g u x ≤ ((L : ℝ) + ε) ^ 2) := by
  obtain ⟨v, hv, hvc, hvsupp, hvbound, hverr⟩ :=
    exists_compact_intrinsic_lipschitz_test_of_distance_error g hg o z hb hR hδ hra hab hbR
      F hbase hF hφ hC hsupp
  obtain ⟨u, hu, huc, husupp, huerr, hud⟩ :=
    Geometry.exists_contMDiff_approximation_of_lipschitz_hasCompactSupport g
      hv hvc (U₀ := riemannianBallOf g o R)
      (isOpen_lt (continuous_riemannianEDist g o) continuous_const) hvsupp hε
  refine ⟨u, hu, huc, husupp, ?_, ?_, ?_⟩
  · intro x
    have ht := abs_sub_le (u x) (v x) 0
    simp only [sub_zero] at ht
    linarith only [ht, (huerr x).le, hvbound x]
  · intro x
    exact (abs_sub_le (u x) (v x) (φ (F x))).trans
      (add_le_add (huerr x).le (hverr x))
  · intro x
    have hd := hud x (gradFun g u x)
    rw [← inner_gradFun g u x (gradFun g u x)] at hd
    have hq := metric_inner_self_nonneg g x (gradFun g u x)
    rw [abs_of_nonneg hq] at hd
    have hsq := Real.sq_sqrt hq
    have hsqrt := Real.sqrt_nonneg (g.inner x (gradFun g u x) (gradFun g u x))
    have hnorm : Real.sqrt (g.inner x (gradFun g u x) (gradFun g u x)) ≤
        (L : ℝ) + ε := by
      nlinarith [L.coe_nonneg]
    change g.inner x (gradFun g u x) (gradFun g u x) ≤ _
    nlinarith [L.coe_nonneg]

/-- Vanishing distortion admits compact smooth recovery with pointwise gradient
bound tending to the original target Lipschitz constant. The original maps and
indices are retained, including the finite prefix before the collar holds. -/
theorem exists_smooth_test_family_of_tendsto_distance_error_sharp_gradient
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
      (∀ i x, normGradSqFun (g i) (u i) x ≤ ((L : ℝ) + 1 / ((i : ℝ) + 1)) ^ 2) ∧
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
  have hdata (i : ℕ) : ∃ u : N i → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧ HasCompactSupport u ∧
      tsupport u ⊆ riemannianBallOf (g i) (o i) R ∧
      (∀ x, |u x| ≤ C + 1) ∧
      (∀ x, normGradSqFun (g i) u x ≤ ((L : ℝ) + 1 / ((i : ℝ) + 1)) ^ 2) ∧
      (r + δ i ≤ a → ∀ x : riemannianClosedBallOf (g i) (o i) R,
        |u x - φ (F i x)| ≤ ε i + 2 * (L : ℝ) * δ i) := by
    by_cases hi : r + δ i ≤ a
    · obtain ⟨u, hu, huc, husupp, hubound, huerr, hugrad⟩ :=
        exists_smooth_test_of_distance_error_sharp_gradient (g i) (hg i) (o i) z hb hR (hδ i) (hε i)
          hi hab hbR (F i) (hbase i) (hF i) hφ hC hsupp
      refine ⟨u, hu, huc, husupp, ?_, ?_, fun _ => huerr⟩
      · intro x
        exact (hubound x).trans (add_le_add le_rfl (hεle i))
      · exact hugrad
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
  have hlim : Filter.Tendsto (fun i => ε i + 2 * (L : ℝ) * δ i) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hεlim.add (hδlim.const_mul (2 * (L : ℝ)))
  intro τ hτ
  filter_upwards [hsmall, hlim.eventually (Iio_mem_nhds hτ)] with i hi he
  intro x
  exact (huerr i hi x).trans_lt he

end RicciFlow.Analysis.Estimates
