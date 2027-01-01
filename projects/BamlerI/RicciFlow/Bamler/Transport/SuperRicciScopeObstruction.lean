/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.IntervalNeighborhood
import RicciFlow.Geometry.Metric.DiracMoment
import DifferentialGeometry.Geometry.Metric.AddCircle
import DifferentialGeometry.Geometry.Metric.Distance.CompactImage
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric

/-!
# Expanding-circle obstructions to two super-Ricci scope claims

These actual canonical-kernel examples concern the inherited super-Ricci scope
of Bamler arXiv:2008.07093v3, Corollary 9.6(b) and Lem_subsolution(c).
They do not concern Proposition 9.5 or Corollary 9.6(a). The fixed source Ricci
cap is 2. No explicit quotient-distance or heat-kernel formula is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Metric.Family
open scoped Topology ContDiff

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace RicciFlow.Bamler.Transport

private abbrev Circle := AddCircle (1 : ℝ)
private abbrev model := 𝓘(ℝ, ℝ)
private local instance : MeasurableSpace Circle := borel Circle
private local instance : BorelSpace Circle := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private def expandingCircle (c k t : ℝ) : SmoothRiemannianMetric model Circle :=
  conformalMetric AddCircle.flatMetric (ContMDiffMap.const (c + k * (t + 1)))

private theorem expandingCircle_smooth (c k : ℝ) :
    LocallySmoothOn (expandingCircle c k) (Icc (-1) 0) := by
  intro p _
  refine ⟨univ, univ_mem, (fun q => (expandingCircle c k q.1).inner q.2), ?_, ?_⟩
  · have hc : ContMDiff (𝓘(ℝ, ℝ).prod model) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × Circle => Real.exp (2 * (c + k * (q.1 + 1)))) :=
      Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul
        (contMDiff_const.add (contMDiff_const.mul (contMDiff_fst.add contMDiff_const))))
    exact (hc.smul_bundle (AddCircle.flatMetric.contMDiff.comp contMDiff_snd)).contMDiffOn
  · intro q _ _
    rfl

private theorem circle_ricci_zero (g : SmoothRiemannianMetric model Circle)
    (x : Circle) (v w : TangentSpace model x) : ricciTensor g x v w = 0 := by
  have he : ricciEndo g x v w = 0 := by
    apply LinearMap.ext
    intro z
    exact riemannOp_eq_zero_of_finrank_le_one (LeviCivita g) (by simp) x z v w
  rw [ricciTensor_apply, he, map_zero]

private theorem circle_metricRicci_zero (g : SmoothRiemannianMetric model Circle)
    (x : Circle) : metricRicciAt g x = 0 := by
  ext v
  have hv : v = vec2 (I := model) (v 0) (v 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hv, metricRicciAt_apply_eq_ricciTensor, circle_ricci_zero]
  rfl

private theorem circle_ricci_cap (g : SmoothRiemannianMetric model Circle) (x : Circle) :
    Real.sqrt (normSq0S g x 2 (metricRicciAt g x)) ≤ 2 := by
  rw [circle_metricRicci_zero]
  have hzero : normSq0S g x 2 0 = 0 :=
    ((tensor0SMetricData g x 2).inner_self_eq_zero_iff 0).2 rfl
  rw [hzero, Real.sqrt_zero]
  norm_num

private theorem expandingCircle_super_ricci (c k : ℝ) (hk : 0 ≤ k)
    (t : ℝ) (x : Circle) (v : TangentSpace model x) :
    -2 * ricciTensor (expandingCircle c k t) x v v ≤
      deriv (fun s => (expandingCircle c k s).inner x v v) t := by
  rw [circle_ricci_zero, mul_zero]
  have hd : HasDerivAt (fun s => (expandingCircle c k s).inner x v v)
      (Real.exp (2 * (c + k * (t + 1))) * (2 * k) *
        AddCircle.flatMetric.inner x v v) t := by
    change HasDerivAt (fun s => Real.exp (2 * (c + k * (s + 1))) *
      AddCircle.flatMetric.inner x v v) _ t
    simpa only [one_mul, mul_one, id_eq] using
      (((((hasDerivAt_id t).add_const 1).const_mul k).const_add c).const_mul 2).exp.mul_const
        (AddCircle.flatMetric.inner x v v)
  rw [hd.deriv]
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) hk))
    (metric_inner_self_nonneg AddCircle.flatMetric x v)

private theorem expandingCircle_distance (c k t : ℝ) (x y : Circle) :
    (riemannianEDistOf (expandingCircle c k t) x y).toReal =
      Real.exp (c + k * (t + 1)) * (riemannianEDistOf AddCircle.flatMetric x y).toReal := by
  have he : expandingCircle c k t = scaleMetric
      ((Real.exp (c + k * (t + 1))) ^ 2) (sq_pos_of_pos (Real.exp_pos _))
        AddCircle.flatMetric := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    change Real.exp (2 * (c + k * (t + 1))) * _ = _
    rw [scaleMetric_inner, two_mul, Real.exp_add, pow_two]
    rfl
  rw [he, edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sqrt_sq (Real.exp_pos _).le]

private theorem circle_separation_and_bound :
    ∃ B D : ℝ, 1 ≤ B ∧ 0 < D ∧ D ≤ B ∧
      (riemannianEDistOf AddCircle.flatMetric 0 ((1 / 2 : ℝ) : Circle)).toReal = D ∧
      ∀ x y : Circle, (riemannianEDistOf AddCircle.flatMetric x y).toReal ≤ B := by
  obtain ⟨R, hR, hb⟩ := exists_uniform_riemannianEDistOf_bound_of_compact_preconnected
    AddCircle.flatMetric (ContinuousMap.id Circle) 0
  let B := 2 * R + 1
  have hbound (x y : Circle) :
      (riemannianEDistOf AddCircle.flatMetric x y).toReal ≤ B := by
    have hx := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb x)
    have hy := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb y)
    simp only [ContinuousMap.id_apply, ENNReal.toReal_ofReal hR] at hx hy
    have htri := riemannianEDistOf_toReal_triangle AddCircle.flatMetric x 0 y
      (riemannianEDistOf_ne_top _ _ _) (riemannianEDistOf_ne_top _ _ _)
    rw [riemannianEDistOf_comm AddCircle.flatMetric 0 y] at htri
    dsimp [B]
    linarith
  have hne : (0 : Circle) ≠ ((1 / 2 : ℝ) : Circle) := by
    intro h
    have hh := (AddCircle.coe_eq_zero_iff_of_mem_Ico
      (show (1 / 2 : ℝ) ∈ Ico 0 1 by norm_num)).mp h.symm
    norm_num at hh
  have hd : 0 < (riemannianEDistOf AddCircle.flatMetric 0 ((1 / 2 : ℝ) : Circle)).toReal := by
    let : PseudoMetricSpace Circle := AddCircle.flatMetric.toPseudoMetricSpace
    let : MetricSpace Circle := MetricSpace.ofT0PseudoMetricSpace Circle
    exact dist_pos.mpr hne
  exact ⟨B, _, by dsimp [B]; linarith, hd, hbound _ _, rfl, hbound⟩

private theorem exists_expanding_circle {η L : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hL : 1 ≤ L) :
    ∃ g : ℝ → SmoothRiemannianMetric model Circle,
      LocallySmoothOn g (Icc (-1) 0) ∧
      (∀ t x (v : TangentSpace model x), -2 * ricciTensor (g t) x v v ≤
        deriv (fun s => (g s).inner x v v) t) ∧
      (∀ t x, metricRicciAt (g t) x = 0) ∧
      (∀ t x, Real.sqrt (normSq0S (g t) x 2 (metricRicciAt (g t) x)) ≤ 2) ∧
      (∀ x y, (riemannianEDistOf (g (-1)) x y).toReal ≤ η / 2) ∧
      (riemannianEDistOf (g 0) 0 ((1 / 2 : ℝ) : Circle)).toReal = 2 * L := by
  obtain ⟨B, D, hB, hD, hDB, hdist, hbound⟩ := circle_separation_and_bound
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let a := η / (2 * B)
  let b := 2 * L / D
  have ha : 0 < a := div_pos hη (mul_pos (by norm_num) hB0)
  have hb : 0 < b := div_pos (by linarith) hD
  have hab : a < b := by
    dsimp [a, b]
    apply (div_lt_div_iff₀ (mul_pos (by norm_num) hB0) hD).2
    have hηD : η * D ≤ B := (mul_le_mul_of_nonneg_right hη1 hD.le).trans (by simpa using hDB)
    nlinarith
  have hratio : 1 < b / a := (one_lt_div ha).2 hab
  have hk : 0 ≤ Real.log (b / a) := (Real.log_pos hratio).le
  refine ⟨expandingCircle (Real.log a) (Real.log (b / a)), expandingCircle_smooth _ _,
    expandingCircle_super_ricci _ _ hk, (fun t x => circle_metricRicci_zero _ x),
    (fun t x => circle_ricci_cap _ x), ?_, ?_⟩
  · intro x y
    rw [expandingCircle_distance]
    simp only [neg_add_cancel, mul_zero, add_zero, Real.exp_log ha]
    calc
      a * (riemannianEDistOf AddCircle.flatMetric x y).toReal ≤ a * B :=
        mul_le_mul_of_nonneg_left (hbound x y) ha.le
      _ = η / 2 := by dsimp [a]; field_simp
  · rw [expandingCircle_distance]
    simp only [zero_add, mul_one, Real.exp_add, Real.exp_log ha,
      Real.exp_log (div_pos hb ha), hdist]
    dsimp [b]
    field_simp

private theorem wasserstein_to_dirac_le {g : SmoothRiemannianMetric model Circle}
    (μ : ProbabilityMeasure Circle) (y : Circle) {R : ℝ}
    (hR : ∀ x, (riemannianEDistOf g y x).toReal ≤ R) :
    (riemannianWassersteinOne g μ (Measure.dirac y).toProbabilityMeasure).toReal ≤ R := by
  have hc : riemannianWassersteinOne g μ (Measure.dirac y).toProbabilityMeasure =
      riemannianWassersteinOne g (Measure.dirac y).toProbabilityMeasure μ := by
    let : PseudoMetricSpace Circle := g.toPseudoMetricSpace
    exact ProbabilityMeasure.wassersteinOne_comm _ _
  rw [hc, riemannianWassersteinOne_dirac_toReal_eq_integral]
  calc
    _ ≤ ∫ _ : Circle, R ∂(μ : Measure Circle) :=
      integral_mono ((continuous_riemannianEDistOf_toReal g y).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const R) hR
    _ = R := by simp

/-- No finite parameter-only threshold gives Corollary 9.6(b) in the inherited
super-Ricci scope. All source parameters other than the proposed threshold are
fixed: n=1, alpha=A=r=1, K=2, past duration=1 and future duration=0. -/
theorem exists_superRicci_reverse_comparison_counterexample (Q : ℝ) :
    ∃ A' : ℝ, 1 < A' ∧ Q < A' ∧
      ∃ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
        (hg : LocallySmoothOn g (Icc (-1) 0)),
        (∀ t x (v : TangentSpace 𝓘(ℝ, ℝ) x), -2 * ricciTensor (g t) x v v ≤
          deriv (fun s => (g s).inner x v v) t) ∧
        (∀ t x, metricRicciAt (g t) x = 0) ∧
        (∀ t x, Real.sqrt (normSq0S (g t) x 2 (metricRicciAt (g t) x)) ≤ 2) ∧
        let K := intervalHeatKernel g ordConnected_Icc hg
        let hK := isEvolvingHeatKernelOn_intervalHeatKernel g ordConnected_Icc hg
        let p : TimePoint (AddCircle (1 : ℝ)) (Icc (-1 : ℝ) 0) := ⟨0, 0, by norm_num⟩
        let z : TimePoint (AddCircle (1 : ℝ)) (Icc (-1 : ℝ) 0) :=
          ⟨((1 / 2 : ℝ) : AddCircle (1 : ℝ)), -1, by norm_num⟩
        z ∈ transportNeighborhoodOn g K hK ordConnected_Icc p 1 1 0 ∧
          z ∉ ordinaryNeighborhoodOn g p A' 1 0 := by
  let A' := max 1 Q + 1
  have hA : 1 < A' := by dsimp [A']; linarith [le_max_left (1 : ℝ) Q]
  have hQ : Q < A' := by dsimp [A']; linarith [le_max_right (1 : ℝ) Q]
  obtain ⟨g, hg, hSR, hRic, hcap, hsmall, hlarge⟩ :=
    exists_expanding_circle (η := 1) (by norm_num) le_rfl hA.le
  let K := intervalHeatKernel g ordConnected_Icc hg
  let hK := isEvolvingHeatKernelOn_intervalHeatKernel g ordConnected_Icc hg
  let p : TimePoint Circle (Icc (-1 : ℝ) 0) := ⟨0, 0, by norm_num⟩
  let z : TimePoint Circle (Icc (-1 : ℝ) 0) := ⟨((1 / 2 : ℝ) : Circle), -1, by norm_num⟩
  refine ⟨A', hA, hQ, g, hg, hSR, hRic, hcap, ?_⟩
  change z ∈ transportNeighborhoodOn g K hK ordConnected_Icc p 1 1 0 ∧
    z ∉ ordinaryNeighborhoodOn g p A' 1 0
  constructor
  · refine ⟨by norm_num [p], by norm_num [p], by norm_num [p, z],
      by norm_num [p, z], ?_⟩
    simp only [distanceAtOn, p, z, zero_sub,
      conjugateKernelProbabilityOn_self]
    exact (wasserstein_to_dirac_le _ _ (hsmall _)).trans_lt (by norm_num)
  · intro h
    have hh := h.2.2
    change (riemannianEDistOf (g 0) 0 ((1 / 2 : ℝ) : Circle)).toReal < A' at hh
    rw [hlarge] at hh
    linarith

/-- No positive universal moving-ball radius satisfies Lem_subsolution(c) in
the inherited super-Ricci scope, already with alpha=r=1 and the global cap K=2. -/
theorem exists_superRicci_moving_ball_counterexample {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))),
      LocallySmoothOn g (Icc (-1) 0) ∧
      (∀ t x (v : TangentSpace 𝓘(ℝ, ℝ) x), -2 * ricciTensor (g t) x v v ≤
        deriv (fun s => (g s).inner x v v) t) ∧
      (∀ t x, metricRicciAt (g t) x = 0) ∧
      (∀ t x, Real.sqrt (normSq0S (g t) x 2 (metricRicciAt (g t) x)) ≤ 2) ∧
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∈ riemannianBallOf (g (-1)) 0 c₀ ∧
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∉ riemannianBallOf (g 0) 0 1 := by
  obtain ⟨g, hg, hSR, hRic, hcap, hsmall, hlarge⟩ :=
    exists_expanding_circle (η := min c₀ 1) (lt_min hc₀ zero_lt_one)
      (min_le_right _ _) (L := 1) le_rfl
  refine ⟨g, hg, hSR, hRic, hcap, ?_, ?_⟩
  · change riemannianEDistOf (g (-1)) 0 _ < ENNReal.ofReal c₀
    apply (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).2
    have hh := hsmall 0 ((1 / 2 : ℝ) : Circle)
    linarith [min_le_left c₀ 1]
  · intro h
    have hh := ENNReal.toReal_lt_of_lt_ofReal h
    rw [hlarge] at hh
    norm_num at hh

end RicciFlow.Bamler.Transport
