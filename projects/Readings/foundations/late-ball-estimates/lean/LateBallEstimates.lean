/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessBallVolume
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.SectionalFromCurvatureBound
import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovLocal
import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Count
import DifferentialGeometry.Geometry.Curvature.Naturality.OpenRestriction
import DifferentialGeometry.Geometry.Metric.Completeness.ConnectedComponent
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtypeBall
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyCurvatureBound

/-! # The expanding Einstein defect and its directional evaluations -/

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.LateBall

open Geometry.Curvature Geometry.Connection Geometry.Riemannian Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

/-- The Hilbert–Schmidt norm of the tensor 2t Ric + g. -/
def einsteinDefectNorm (g : SmoothRiemannianMetric I M) (t : ℝ) (x : M) : ℝ :=
  Real.sqrt (normSq0S g x 2 ((2 * t) • metricRicciAt g x + metricTensorField g x))

/-- Hilbert–Schmidt control bounds the value on every diagonal, with the
square of the actual length of the tangent vector. -/
theorem abs_einstein_defect_diagonal_le (g : SmoothRiemannianMetric I M) (t : ℝ)
    (x : M) (v : TangentSpace I x) :
    |2 * t * metricRicciAt g x (vec2 v v) + g.inner x v v| ≤
      einsteinDefectNorm g t x * g.inner x v v := by
  obtain ⟨e, he⟩ := exists_orthonormal_basis g x
  have hp := abs_apply_le_sqrt_normSq0S g x 2 e he
    ((2 * t) • metricRicciAt g x + metricTensorField g x) (vec2 v v)
  have hv : vec2 v v = fun _ : Fin 2 => v := by funext j; fin_cases j <;> rfl
  change |2 * t * metricRicciAt g x (vec2 v v) + metricTensorField g x (vec2 v v)| ≤
    einsteinDefectNorm g t x * _ at hp
  rw [metricTensorField_apply, hv] at hp
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Real.sq_sqrt (metric_inner_self_nonneg g x v)] at hp
  simpa only [hv] using hp

variable [T2Space M] [I.Boundaryless]

/-- A three-frame converts the same tensor defect into a quantitative
sectional-curvature estimate on its first two directions. -/
theorem sectional_curvature_of_einstein_defect
    (g : SmoothRiemannianMetric I M) (x : M) (t : ℝ)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    |4 * t * sectionalCurvature g x (e 0) (e 1) + 1| ≤ 3 * einsteinDefectNorm g t x := by
  have hdim : Module.finrank ℝ (TangentSpace I x) = 3 := by
    simpa using Module.finrank_eq_card_basis e
  have hsc := metricScalarAt_eq_orthonormal_trace g x e he
  rw [Fin.sum_univ_three] at hsc
  have hR : metricRm04StandardAt g x (e 0) (e 1) (e 1) (e 0) =
      ricciTensor g x (e 1) (e 1) + ricciTensor g x (e 0) (e 0) - metricScalarAt g x / 2 := by
    rw [metricRm04StdAt_eq_ricci3 g x hdim]
    simp [he, metricRicciAt_apply_eq_ricciTensor, sub_eq_add_neg]
  have hsect : sectionalCurvature g x (e 0) (e 1) =
      metricRm04StandardAt g x (e 0) (e 1) (e 1) (e 0) := by
    rw [sectionalCurvature_eq_metricRm04StandardAt_div]
    simp [he]
  have heval (i : Fin 3) :
      |2 * t * ricciTensor g x (e i) (e i) + 1| ≤ einsteinDefectNorm g t x := by
    simpa only [metricRicciAt_apply_eq_ricciTensor, he, ite_true, mul_one]
      using abs_einstein_defect_diagonal_le g t x (e i)
  rw [hsect, hR, hsc]
  obtain ⟨h₀, h₀'⟩ := abs_le.mp (heval 0)
  obtain ⟨h₁, h₁'⟩ := abs_le.mp (heval 1)
  obtain ⟨h₂, h₂'⟩ := abs_le.mp (heval 2)
  rw [abs_le]
  constructor <;> linarith

end DifferentialGeometry.PDE.RicciFlow.LateBall

end

/-! # A ball at the first positive scalar-curvature level

In Kleiner–Lott 88.1(b), the exact scalar level Q = q/t fixes the scale of
a second test ball. This file uses the actual scalar curvature, sectional
curvatures, distance and volume of a closed three-manifold. The existence of
canonical neighborhoods at high scalar curvature is the separate input 84.1(b).
-/

noncomputable section

open Set MeasureTheory Filter Bundle Manifold
open scoped Manifold ENNReal ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.LateBall

open Geometry.Curvature Geometry.Connection Geometry.Riemannian Integral.Measure Tensor0SBundle
open Surgery.Topology Perelman.CanonicalNeighborhood Perelman.CanonicalNeighborhood.FiniteHorn

universe u

/-- The volume and sectional-curvature hypotheses at a specified late-time ball.
All balls are ambient balls of the specified metric. -/
def hasLowerCurvatureAndVolume {P : OrientedThreeStage.{u}}
    (g : P.Metric) (p : P.Carrier) (r w : ℝ) : Prop :=
  0 < r ∧ (∀ y ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g y (-(r ^ 2)⁻¹)) ∧
    ENNReal.ofReal (w * r ^ 3) ≤ riemannianVolumeMeasure I3 P.Carrier g (riemannianBallOf g p r)

/-- An almost expanding Einstein point has negative scalar curvature. -/
theorem scalar_neg_of_einstein_defect_lt_one {P : OrientedThreeStage.{u}}
    (g : P.Metric) (x : P.Carrier) {t : ℝ} (ht : 0 < t) (hD : einsteinDefectNorm g t x < 1) :
    metricScalarAt g x < 0 := by
  obtain ⟨e, he⟩ := exists_orthonormalBasisAt g x (by
    change Module.finrank ℝ ThreeSpace = 3
    simp [ThreeSpace])
  have he' : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0 := he
  have hneg (i : Fin 3) : ricciTensor g x (e i) (e i) < 0 := by
    have hp := abs_einstein_defect_diagonal_le g t x (e i)
    simp [he', metricRicciAt_apply_eq_ricciTensor] at hp
    have hn := (le_abs_self _).trans_lt (hp.trans_lt hD)
    by_contra! h
    linarith [mul_nonneg (show 0 ≤ 2 * t by linarith) h]
  rw [metricScalarAt_eq_orthonormal_trace g x e he', Fin.sum_univ_three]
  linarith [hneg 0, hneg 1, hneg 2]

private theorem canonical_ball_of_radius {ε C₁ C₂ κ : ℝ} {P : OrientedThreeStage.{u}}
    {g : P.Metric} {x : P.Carrier} (W : SpatialCanonicalWitness g ε C₁ C₂ x)
    (hvol : ∀ r : ℝ, 0 < r → r ^ 4 * normSq0S g x 4 (metricRm04At g x) ≤ 1 →
      ENNReal.ofReal (κ * r ^ 3) ≤ riemannianVolumeMeasure I3 P.Carrier g (riemannianBallOf g x r))
    {b : ℝ} (hb : 0 < b) (hbQ : b ^ 2 * metricScalarAt g x ≤ 1)
    (hbC : b ^ 2 * (C₂ * metricScalarAt g x) ≤ 1) :
    hasLowerCurvatureAndVolume g x b κ := by
  have hQ := W.Q_pos
  have hbs : b * Real.sqrt (metricScalarAt g x) ≤ 1 := by
    have hsquare : (b * Real.sqrt (metricScalarAt g x)) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt hQ.le]
      exact hbQ
    nlinarith [sq_nonneg (b * Real.sqrt (metricScalarAt g x) - 1)]
  have hrad : b ≤ W.radius := by
    apply le_trans _ W.radius_lower
    rw [← one_div, le_div_iff₀ (Real.sqrt_pos.mpr hQ)]
    exact hbs
  have hnorm {y} (hy : y ∈ W.domain.carrier) :
      normSq0S g y 4 (metricRm04At g y) ≤ ((b ^ 2)⁻¹) ^ 2 := by
    apply (Real.sqrt_le_iff.mp ?_).2
    refine (W.rm_bound y hy).trans ?_
    rw [← one_div, le_div_iff₀ (sq_pos_of_pos hb)]
    linarith
  refine ⟨hb, ?_, hvol b hb ?_⟩
  · intro y hy
    have h := sectionalBoundedBelowAt_neg_sqrt_of_normSq0S_le g y
      (hnorm (W.ball_inside (riemannianBallOf_mono g x hrad hy)))
    rwa [Real.sqrt_sq (by positivity)] at h
  · have hn := hnorm (interior_subset W.center_inside)
    calc
      _ ≤ b ^ 4 * ((b ^ 2)⁻¹) ^ 2 := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = 1 := by field_simp

/-- A distant point of large scalar curvature forces a second noncollapsed ball
at a fixed multiple of √t, with positive scalar curvature exactly q/t at its center.
The constants work over all stages, metrics, times, marks, and outer radii. -/
theorem exists_positive_scalar_test_ball (ε C₁ C₂ q : ℝ) (hC₂ : 0 < C₂) (hq : 0 < q) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧
      ∀ {P : OrientedThreeStage.{u}} (g : P.Metric) (p : P.Carrier) {t L : ℝ},
        0 < t → 0 < L → metricScalarAt g p < 0 →
        (∀ x ∈ riemannianBallOf g p L, metricScalarAt g x = q / t →
          ∃ W : SpatialCanonicalWitness g ε C₁ C₂ x, W.capTubeHasNeckChart ε) →
        (∃ y ∈ riemannianBallOf g p L, q / t ≤ metricScalarAt g y) →
        ∃ x ∈ riemannianBallOf g p L, metricScalarAt g x = q / t ∧
          hasLowerCurvatureAndVolume g x (c * √t) κ := by
  obtain ⟨κ, hκ, hvol⟩ := exists_ball_volume_of_spatialCanonicalWitness.{u} ε C₁ C₂
  let A := max 1 C₂
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  let c := (Real.sqrt (A * q))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hA hq))
  refine ⟨c, κ, hc, hκ, ?_⟩
  intro P g p t L ht hL hp hcanon hlarge
  obtain ⟨y, hy, hyQ⟩ := hlarge
  have hpre := (isPathConnected_riemannianBallOf g p hL).isConnected.isPreconnected
  have hpB : p ∈ riemannianBallOf g p L := by
    change riemannianEDistOf g p p < ENNReal.ofReal L
    simpa only [riemannianEDistOf_self, ENNReal.ofReal_pos] using hL
  have hscalar : Continuous (metricScalarAt g) := (metricScalar_smooth g).continuous
  obtain ⟨x, hx, hxQ⟩ := hpre.intermediate_value hpB hy hscalar.continuousOn
    ⟨hp.le.trans (div_pos hq ht).le, hyQ⟩
  obtain ⟨W, hchart⟩ := hcanon x hx hxQ
  have hreq : W.alternative.requiresVolume := by
    cases heq : W.alternative with
    | neck data => trivial
    | cap data deep => trivial
    | positive whole data sec => trivial
    | round whole data =>
      have hpU : p ∈ W.domain.carrier := whole ▸ hpre.subset_connectedComponent hx hpB
      exact False.elim ((mul_pos (inv_pos.mpr hC₂) W.Q_pos).not_ge
        ((W.scalar_bounds p hpU).1.trans hp.le))
  let b := c * √t
  have hb : 0 < b := mul_pos hc (Real.sqrt_pos.mpr ht)
  have hidentity : b ^ 2 * (A * metricScalarAt g x) = 1 := by
    dsimp [b, c]
    rw [mul_pow, inv_pow, Real.sq_sqrt (mul_pos hA hq).le, Real.sq_sqrt ht.le, hxQ]
    field_simp
  have hQ := W.Q_pos
  have hQA : metricScalarAt g x ≤ A * metricScalarAt g x := by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ A by exact le_max_left _ _) hQ.le
  have hCA : C₂ * metricScalarAt g x ≤ A * metricScalarAt g x :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hQ.le
  exact ⟨x, hx, hxQ, canonical_ball_of_radius W (hvol W hchart hreq) hb
    ((mul_le_mul_of_nonneg_left hQA (sq_nonneg b)).trans_eq hidentity)
    ((mul_le_mul_of_nonneg_left hCA (sq_nonneg b)).trans_eq hidentity)⟩

/-- The central estimate is needed only at points having a lower-curvature and
volume ball. It rules out all scalar values above the prescribed level on the
larger ball, once the high-curvature canonical-neighborhood theorem applies. -/
theorem eventually_scalar_lt_on_larger_ball {ι : Type*} {F : Filter ι}
    (P : ι → OrientedThreeStage.{u}) (g : (i : ι) → (P i).Metric)
    (p : (i : ι) → (P i).Carrier) (t : ι → ℝ) {ε C₁ C₂ q a w L : ℝ}
    (hC₂ : 0 < C₂) (hq : 0 < q) (ha : 0 < a) (hw : 0 < w) (hL : 0 < L)
    (ht : ∀ᶠ i in F, 0 < t i)
    (hseed : ∀ᶠ i in F, hasLowerCurvatureAndVolume (g i) (p i) (a * √(t i)) w)
    (hcenter : ∀ c > 0, ∀ κ > 0, ∀ᶠ i in F, ∀ x,
      hasLowerCurvatureAndVolume (g i) x (c * √(t i)) κ → metricScalarAt (g i) x < 0)
    (hcanon : ∀ᶠ i in F, ∀ x ∈ riemannianBallOf (g i) (p i) (L * √(t i)),
      metricScalarAt (g i) x = q / t i →
      ∃ W : SpatialCanonicalWitness (g i) ε C₁ C₂ x, W.capTubeHasNeckChart ε) :
    ∀ᶠ i in F, ∀ y ∈ riemannianBallOf (g i) (p i) (L * √(t i)),
      metricScalarAt (g i) y < q / t i := by
  obtain ⟨c, κ, hc, hκ, hsecond⟩ := exists_positive_scalar_test_ball.{u} ε C₁ C₂ q hC₂ hq
  filter_upwards [ht, hseed, hcenter a ha w hw, hcenter c hc κ hκ, hcanon] with
    i ht0 hgood hneg hneg' hcan
  intro y hy
  by_contra! hbad
  obtain ⟨x, _, hxQ, hxgood⟩ := hsecond (g i) (p i) ht0 (mul_pos hL (Real.sqrt_pos.mpr ht0))
    (hneg _ hgood) hcan ⟨y, hy, hbad⟩
  have hcontr := hneg' _ hxgood
  rw [hxQ] at hcontr
  exact (div_pos hq ht0).not_gt hcontr

/-- On an actual surgery stage a scalar bound q/t gives |Rm| ≤ C(q)/t.
Pinching is propagated from the initial compact metric through every cutoff
record. The constant is independent of the history, positive time and point. -/
theorem rm_bound_of_scalar_bound_on_observed_history
    (H : ObservedHistory.{u}) {parameters : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    (j : Fin (H.eventCount + 1)) {t q : ℝ} (ht : 0 < t) (hq : 0 ≤ q)
    (hst : t ∈ H.stageDomain j) (x : (H.stage j).Carrier)
    (hR : metricScalarAt (H.stageMetric j t) x ≤ q / t) :
    Real.sqrt (normSq0S (H.stageMetric j t) x 4 (metricRm04At (H.stageMetric j t) x)) ≤
      2 * Real.sqrt 3 * (q / 2 + max q (Real.exp 4)) / t := by
  obtain ⟨a, ha, hin, hlower⟩ :=
    exists_pos_inFixedHamiltonIveyRegion_and_scalar_lower_bound (H.initialMetric 0)
  have hpin := ((H.fixedHamiltonIveyRegion_and_scalar_lower records ha hin hlower).1 j t hst x).1
  have hnorm := sqrt_normSq0S_le_of_fixedHamiltonIveyRegion _ x ht
    (show t ≤ a + t by linarith) hpin hR
  rw [max_eq_left (div_nonneg hq ht.le), max_div_div_right ht.le] at hnorm
  convert hnorm using 1
  ring

section RelativeVolume

open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A two-sided curvature estimate on a larger ball supplies volume at every
interior center, by *local* Bishop–Gromov. Only its sectional lower bound is used.
The constants are expressed in the current metric, for instance the rescaled slice. -/
theorem seed_volume_le_ball_volume_at_nearby_center
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p y : M) {a L s K : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 0 < s) (hsR : s ≤ L + a)
    (hd : riemannianEDistOf g p y ≤ ENNReal.ofReal L) (hK : K ≤ 0)
    (hsectional : ∀ z ∈ riemannianBallOf g p (2 * L + a), SectionalBoundedBelowAt g z K) :
    riemannianVolumeMeasure I M g (riemannianBallOf g p a) *
        ENNReal.ofReal (modelVolume K (Module.finrank ℝ E) s) ≤
      ENNReal.ofReal (modelVolume K (Module.finrank ℝ E) (L + a)) *
        riemannianVolumeMeasure I M g (riemannianBallOf g y s) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hseed : riemannianBallOf g p a ⊆ riemannianBallOf g y (L + a) := by
    intro z hz
    change riemannianEDistOf g y z < ENNReal.ofReal (L + a)
    rw [ENNReal.ofReal_add hL ha.le]
    have hdy : riemannianEDistOf g y p ≤ ENNReal.ofReal L := by
      rw [riemannianEDistOf_comm]; exact hd
    exact (riemannianEDistOf_triangle g y p z).trans_lt
      (ENNReal.add_lt_add_of_le_of_lt (hdy.trans_lt ENNReal.ofReal_lt_top).ne hdy hz)
  have houter : riemannianBallOf g y (L + a) ⊆ riemannianBallOf g p (2 * L + a) := by
    intro z hz
    change riemannianEDistOf g p z < ENNReal.ofReal (2 * L + a)
    rw [show 2 * L + a = L + (L + a) by ring, ENNReal.ofReal_add hL (by linarith)]
    exact (riemannianEDistOf_triangle g p y z).trans_lt
      (ENNReal.add_lt_add_of_le_of_lt (hd.trans_lt ENNReal.ofReal_lt_top).ne hd hz)
  have hRic : ricciBoundedBelowOn g (riemannianBallOf g y (L + a))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K) :=
    fun z hz => ricci_lower_of_sectionalBoundedBelowAt g z (hsectional z (houter hz))
  calc
    _ ≤ riemannianVolumeMeasure I M g (riemannianBallOf g y (L + a)) *
        ENNReal.ofReal (modelVolume K (Module.finrank ℝ E) s) :=
      mul_le_mul' (measure_mono hseed) le_rfl
    _ ≤ _ := modelVolume_cross_endpoint_of_ricciBoundedBelowOn g hEnorm y hs hsR
      (fun hpos => (hK.not_gt hpos).elim) hRic

private theorem euclidean_model_le_nonpositive {K s : ℝ} (n : ℕ)
    (hK : K ≤ 0) (hs : 0 < s) :
    modelVolume 0 n s ≤ modelVolume K n s := by
  rw [modelVolume_eq_hypRadVol_of_nonpos 0 n s le_rfl,
    modelVolume_eq_hypRadVol_of_nonpos K n s hK]
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (Nat.cast_nonneg _) (euclideanUnitBallVolume_pos n).le)
  apply intervalIntegral.integral_mono_on hs.le
    ((hyperbolicDen_continuous _ _).intervalIntegrable _ _)
    ((hyperbolicDen_continuous _ _).intervalIntegrable _ _)
  intro r hr
  simp only [neg_zero, Real.sqrt_zero, hyperbolicDensity]
  rw [show hyperbolicSn 0 r = r by simp [hyperbolicSn]]
  exact pow_le_pow_left₀ hr.1 (hyperbolicSn_ge_self (Real.sqrt_nonneg _) hr.1) _

/-- A single positive constant works at every nearby center and every smaller
scale in the normalized slice. Its value is explicit in the original volume
and in the volume of one model ball. -/
theorem volume_lower_at_all_smaller_scales_and_nearby_centers
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p y : M) {a L s K v : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 0 < s) (hsR : s ≤ L + a)
    (hd : riemannianEDistOf g p y ≤ ENNReal.ofReal L) (hK : K ≤ 0) (hv : 0 < v)
    (hseed : ENNReal.ofReal v ≤ riemannianVolumeMeasure I M g (riemannianBallOf g p a))
    (hsectional : ∀ z ∈ riemannianBallOf g p (2 * L + a), SectionalBoundedBelowAt g z K) :
    let n := Module.finrank ℝ E
    ENNReal.ofReal (v * euclideanUnitBallVolume n / modelVolume K n (L + a) * s ^ n) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g y s) := by
  let n := Module.finrank ℝ E
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hV : 0 < modelVolume K n (L + a) :=
    modelVolume_pos hn (add_pos_of_nonneg_of_pos hL ha)
      ⟨(add_pos_of_nonneg_of_pos hL ha).le, fun h => (hK.not_gt h).elim⟩
  have hcross := seed_volume_le_ball_volume_at_nearby_center g hg p y ha hL hs hsR hd hK hsectional
  have hsmall := euclidean_model_le_nonpositive n hK hs
  rw [modelVolume_zero n s hn] at hsmall
  change ENNReal.ofReal (v * euclideanUnitBallVolume n / modelVolume K n (L + a) * s ^ n) ≤ _
  rw [show v * euclideanUnitBallVolume n / modelVolume K n (L + a) * s ^ n =
      v * (euclideanUnitBallVolume n * s ^ n) / modelVolume K n (L + a) by ring,
    ENNReal.ofReal_div_of_pos hV, ENNReal.ofReal_mul hv.le]
  apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hV).ne' ENNReal.ofReal_ne_top).mpr
  exact (mul_le_mul' hseed (ENNReal.ofReal_le_ofReal hsmall)).trans (hcross.trans_eq (mul_comm _ _))

end RelativeVolume

open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

/-- A closed surgery slice may have several components. Bounds on one large
ball and the volume of one smaller ball supply a test ball at every requested
center of the marked component. The same percentage works for all t and s. -/
theorem test_ball_at_each_center_of_curvature_bound {P : OrientedThreeStage.{u}}
    (g : P.Metric) (p y : P.Carrier) {t a L s w C : ℝ}
    (ht : 0 < t) (ha : 0 < a) (hL : 0 ≤ L) (hs : 0 < s) (hsR : s ≤ L + a)
    (hw : 0 < w) (hC : 0 < C) (hsC : s ^ 2 * C ≤ 1)
    (hy : y ∈ riemannianBallOf g p (L * √t))
    (hseed : ENNReal.ofReal (w * (a * √t) ^ 3) ≤
      riemannianVolumeMeasure I3 P.Carrier g (riemannianBallOf g p (a * √t)))
    (hRm : ∀ z ∈ riemannianBallOf g p ((2 * L + a) * √t),
      Real.sqrt (normSq0S g z 4 (metricRm04At g z)) ≤ C / t) :
    hasLowerCurvatureAndVolume g y (s * √t)
      (w * a ^ 3 * euclideanUnitBallVolume 3 / modelVolume (-C) 3 (L + a)) := by
  let U := connectedComponentOpen (I := I3) p
  let gU : SmoothRiemannianMetric I3 U := g.restrictOpen U
  let pu : U := ⟨p, mem_connectedComponent⟩
  let yu : U := ⟨y, Geometry.Metric.edistOf_ball_subset_connCompOpen g p _ hy⟩
  let : ConnectedSpace U := connectedComponentOpen_connectedSpace (I := I3) p
  let : SigmaCompactSpace U := Geometry.sigmaCompactSpace_connectedComponent_of_riemannianMetric g p
  let : IsManifold I3 1 U := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold I3 1 P.Carrier := IsManifold.of_le (n := ∞) (by decide)
  let : CompactSpace U := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  have hc : RiemannianMetricComplete gU := ⟨inferInstance⟩
  have he (z z' : U) : riemannianEDistOf gU z z' = riemannianEDistOf g z.val z'.val :=
    riemannianEDistOf_restrictOpen_of_isClosed g U isClosed_connectedComponent z z'
  have hv (z : U) (b : ℝ) :
      riemannianVolumeMeasure I3 U gU (riemannianBallOf gU z b) =
        riemannianVolumeMeasure I3 P.Carrier g (riemannianBallOf g z.val b) :=
    riemannianVolumeMeasure_ball_restrictOpen_of_isClosed g U isClosed_connectedComponent z b
  have hτ : 0 < √t := Real.sqrt_pos.mpr ht
  have hct := div_pos hC ht
  have hquad (z : P.Carrier) (hz : z ∈ riemannianBallOf g p ((2 * L + a) * √t))
      {D : ℝ} (hD : 0 ≤ D) (hCD : C / t ≤ D) : SectionalBoundedBelowAt g z (-D) := by
    have hn := (Real.sqrt_le_iff.mp ((hRm z hz).trans hCD)).2
    simpa only [Real.sqrt_sq hD] using sectionalBoundedBelowAt_neg_sqrt_of_normSq0S_le g z hn
  have heqneg : -((Real.sqrt C / Real.sqrt t) ^ 2) = -(C / t) := by
    rw [div_pow, Real.sq_sqrt hC.le, Real.sq_sqrt ht.le]
  have hVscale : modelVolume (-(C / t)) 3 (L * √t + a * √t) =
      √t ^ 3 * modelVolume (-C) 3 (L + a) := by
    rw [← heqneg, show L * √t + a * √t = √t * (L + a) by ring,
      modelVolume_neg_sq_scale _ _ _ _ (Real.sqrt_nonneg _) hτ (by norm_num), Real.sq_sqrt hC.le]
  have hsec (z : U) (hz : z ∈ riemannianBallOf gU pu (2 * (L * √t) + a * √t)) :
      SectionalBoundedBelowAt gU z (-(C / t)) := by
    change riemannianEDistOf gU pu z < _ at hz
    rw [he, show 2 * (L * √t) + a * √t = (2 * L + a) * √t by ring] at hz
    intro v v'
    unfold gU
    simp only [metricRm04StandardAt_restrictOpen, DifferentialGeometry.mfderiv_subtype_val,
      SmoothRiemannianMetric.restrictOpen_inner]
    exact hquad z.val hz hct.le le_rfl v v'
  have hV := volume_lower_at_all_smaller_scales_and_nearby_centers gU
    hc pu yu (mul_pos ha hτ) (mul_nonneg hL hτ.le)
    (mul_pos hs hτ) (show s * √t ≤ L * √t + a * √t by
      nlinarith [mul_le_mul_of_nonneg_right hsR hτ.le])
    (show riemannianEDistOf gU pu yu ≤ ENNReal.ofReal (L * √t) by rw [he]; exact hy.le)
    (neg_nonpos.mpr hct.le) (mul_pos hw (pow_pos (mul_pos ha hτ) _))
    ((hv pu _).symm ▸ hseed) hsec
  dsimp only at hV
  rw [show Module.finrank ℝ ThreeSpace = 3 by simp [ThreeSpace], hv, hVscale] at hV
  constructor
  · exact mul_pos hs hτ
  constructor
  · intro z hz
    have hradd : L * √t + s * √t ≤ (2 * L + a) * √t := by
      nlinarith [mul_le_mul_of_nonneg_right hsR hτ.le]
    have hout : z ∈ riemannianBallOf g p ((2 * L + a) * √t) := by
      change riemannianEDistOf g p z < _
      apply (riemannianEDistOf_triangle g p y z).trans_lt
      refine lt_of_lt_of_le ?_ (ENNReal.ofReal_le_ofReal hradd)
      rw [ENNReal.ofReal_add (mul_nonneg hL hτ.le) (mul_pos hs hτ).le]
      exact ENNReal.add_lt_add_of_le_of_lt (hy.trans ENNReal.ofReal_lt_top).ne hy.le hz
    apply hquad z hout (by positivity)
    rw [mul_pow, Real.sq_sqrt ht.le, div_le_iff₀ ht]
    convert (le_div_iff₀ (sq_pos_of_pos hs)).mpr (by simpa only [mul_comm] using hsC) using 1
    field_simp
  · convert hV using 2
    change w * a ^ 3 * _ / _ * _ = w * (a * √t) ^ 3 * _ / _ * _
    rw [mul_pow a, mul_div_mul_comm]
    field_simp

/-- The spatial extension in Kleiner–Lott 88.1(b). The two analytic inputs
are the central estimate from 88.1(a) and the canonical-neighborhood theorem
at a fixed positive scalar level on a buffered ball from 84.1(b). Both are
uniform in the marking. Histories can have different stages and worldlines. -/
theorem eventually_einstein_defect_on_each_fixed_ball {ι : Type*} {F : Filter ι}
    (H : ι → ObservedHistory.{u}) (j : (i : ι) → Fin ((H i).eventCount + 1))
    (p : (i : ι) → ((H i).stage (j i)).Carrier) (t : ι → ℝ)
    (parameters : ι → CutoffParameters)
    (records : ∀ (i : ι) (k : Fin (H i).eventCount), GeometricCutoffRecord (H i) k (parameters i))
    {ε C₁ C₂ q a w L : ℝ} (hC₂ : 0 < C₂) (hq : 0 < q)
    (ha : 0 < a) (hw : 0 < w) (hL : 0 < L)
    (ht : ∀ᶠ i in F, 0 < t i ∧ t i ∈ (H i).stageDomain (j i))
    (seed : ∀ᶠ i in F, hasLowerCurvatureAndVolume ((H i).stageMetric (j i) (t i))
      (p i) (a * √(t i)) w)
    (central : ∀ s > 0, ∀ v > 0, ∀ ξ > 0, ∀ᶠ i in F, ∀ x,
      hasLowerCurvatureAndVolume ((H i).stageMetric (j i) (t i)) x (s * √(t i)) v →
        einsteinDefectNorm ((H i).stageMetric (j i) (t i)) (t i) x < ξ)
    (canonical : ∀ᶠ i in F, ∀ x ∈ riemannianBallOf ((H i).stageMetric (j i) (t i)) (p i)
      ((2 * L + a) * √(t i)), metricScalarAt ((H i).stageMetric (j i) (t i)) x = q / t i →
      ∃ W : SpatialCanonicalWitness ((H i).stageMetric (j i) (t i)) ε C₁ C₂ x,
        W.capTubeHasNeckChart ε) :
    ∀ ξ > 0, ∀ᶠ i in F, ∀ y ∈ riemannianBallOf ((H i).stageMetric (j i) (t i))
      (p i) (L * √(t i)), einsteinDefectNorm ((H i).stageMetric (j i) (t i)) (t i) y < ξ := by
  let g := fun i => (H i).stageMetric (j i) (t i)
  have ht' := ht.mono fun _ hi => hi.1
  have hscalar := eventually_scalar_lt_on_larger_ball
    (fun i => (H i).stage (j i)) g p t hC₂ hq ha hw (by positivity : 0 < 2 * L + a)
    ht' seed (fun s hs v hv => ?_) canonical
  · let C := 2 * Real.sqrt 3 * (q / 2 + max q (Real.exp 4))
    have hC : 0 < C := by
      dsimp [C]
      positivity
    let s := min (L + a) (Real.sqrt C)⁻¹
    have hs : 0 < s := lt_min (add_pos hL ha) (inv_pos.mpr (Real.sqrt_pos.mpr hC))
    have hsC : s ^ 2 * C ≤ 1 := by
      apply le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hs.le (min_le_right _ _) 2) hC.le)
      rw [inv_pow, Real.sq_sqrt hC.le, inv_mul_cancel₀ hC.ne']
    let v := w * a ^ 3 * euclideanUnitBallVolume 3 / modelVolume (-C) 3 (L + a)
    have hv : 0 < v := div_pos
      (mul_pos (mul_pos hw (pow_pos ha _)) (euclideanUnitBallVolume_pos 3))
      (modelVolume_pos (by decide) (add_pos hL ha)
        ⟨(add_pos hL ha).le, fun h => (neg_nonpos.mpr hC.le).not_gt h |>.elim⟩)
    intro ξ hξ
    filter_upwards [ht, hscalar, seed, central s hs v hv ξ hξ] with i hi hbound hseed hcenter
    intro y hy
    apply hcenter
    apply test_ball_at_each_center_of_curvature_bound (g i) (p i) y hi.1 ha hL.le hs
      (min_le_left _ _) hw hC hsC hy hseed.2.2
    intro z hz
    exact rm_bound_of_scalar_bound_on_observed_history (H i) (records i) (j i)
      hi.1 hq.le hi.2 z (hbound z hz).le
  · filter_upwards [ht', central s hs v hv 1 zero_lt_one] with i hi hcent
    intro x hx
    exact scalar_neg_of_einstein_defect_lt_one (g i) x hi (hcent x hx)

end DifferentialGeometry.PDE.RicciFlow.LateBall

end
