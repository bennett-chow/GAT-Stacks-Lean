import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.MicroGlueSliceTransfer
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.InverseSqrtScalarDistance
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Curvature.RicciRestriction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyPinching
import DifferentialGeometry.Geometry.Curvature.OperatorScaling
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.RicciLowerBound
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Convergence
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.CurvatureOperator
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence
import Mathlib.Topology.Algebra.Order.Field
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessProjection
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.LocalPropagation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RmNormFromEigenvalues
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
import DifferentialGeometry.Geometry.Metric.LocalMetricBallContainment
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.ParabolicTerminalBall

/-!
# Point selection for a backward curvature interval

This is the selection step in the smooth canonical-neighborhood theorem.
The predicate may describe any proposed neighborhood model. No closedness of
the set on which the model fails or maximum on that set is required.
-/

open Set

namespace RicciFlow

/-- Starting from a point where the model fails and the curvature is positive,
select another such point. Throughout the preceding time interval of length
`H / Q`, every point with curvature at least `2 * Q` satisfies the model.
Only an upper bound on curvature during the original time slab is needed. -/
theorem exists_backward_point_of_failure {X : Type*}
    (curvature : X → ℝ → ℝ) (model : X → ℝ → Prop)
    {x₀ : X} {t₀ H : ℝ} (hH : 0 ≤ H)
    (hpos : 0 < curvature x₀ t₀) (hfail : ¬model x₀ t₀)
    (hbound : ∃ C : ℝ, ∀ x t, t ∈ Icc (t₀ - 2 * H / curvature x₀ t₀) t₀ →
      curvature x t ≤ C) :
    ∃ x t, ¬model x t ∧ curvature x₀ t₀ ≤ curvature x t ∧ t ≤ t₀ ∧
      t₀ - 2 * H / curvature x₀ t₀ ≤ t - 2 * H / curvature x t ∧
      ∀ y s, s ∈ Icc (t - H / curvature x t) t →
        2 * curvature x t ≤ curvature y s → model y s := by
  let a := t₀ - 2 * H / curvature x₀ t₀
  let values : Set ℝ := {q | ∃ x t, q = curvature x t ∧ ¬model x t ∧
    curvature x₀ t₀ ≤ q ∧ t ≤ t₀ ∧ a ≤ t - 2 * H / q}
  have hstart : curvature x₀ t₀ ∈ values := ⟨x₀, t₀, rfl, hfail, le_rfl, le_rfl, le_rfl⟩
  obtain ⟨C, hC⟩ := hbound
  have hbounded : BddAbove values := by
    refine ⟨C, ?_⟩
    rintro q ⟨x, t, rfl, _, hq, ht, ha⟩
    have hreserve := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hH) (hpos.le.trans hq)
    exact hC x t ⟨ha.trans (sub_le_self _ hreserve), ht⟩
  have hsup : 0 < sSup values := hpos.trans_le (le_csSup hbounded hstart)
  obtain ⟨q, ⟨x, t, rfl, hx, hq, ht, ha⟩, hhalf⟩ :=
    exists_lt_of_lt_csSup ⟨_, hstart⟩ (show sSup values / 2 < sSup values by linarith)
  refine ⟨x, t, hx, hq, ht, ha, ?_⟩
  intro y s hs hdouble
  by_contra hbad
  have hqpos := hpos.trans_le hq
  have hypos : 0 < curvature y s := by linarith
  have hreserve : 2 * H / curvature y s ≤ H / curvature x t := by
    apply (div_le_div_iff₀ hypos hqpos).2
    nlinarith [mul_nonneg hH (sub_nonneg.mpr hdouble)]
  have hmem : curvature y s ∈ values := by
    refine ⟨y, s, rfl, hbad, by linarith, hs.2.trans ht, ?_⟩
    have htwo : 2 * H / curvature x t = 2 * (H / curvature x t) := by
      rw [mul_div_assoc]
    linarith [hs.1]
  linarith [le_csSup hbounded hmem]

end RicciFlow

/-!
# The truncated scalar-curvature radius on a canonical slice
A scalar gradient estimate is only available above a positive threshold q.
Capping the curvature radius at its threshold value gives a globally Lipschitz
function on each component, with the sharp chain-rule constant C/2.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Book.CanonicalRadius

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

/-- The scalar-curvature radius stopped at the threshold height q. -/
def scalarRadius (q R : ℝ) : ℝ := (Real.sqrt (max q R))⁻¹

/-- Only the scalar differential above q enters this spatial estimate. -/
def gradientAbove (g : SmoothRiemannianMetric ThreeModel M) (q C : ℝ) : Prop :=
  ∀ z, q < metricScalarAt g z → ∀ v : TangentSpace ThreeModel z,
    |(show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt g) z v)| ≤
      C * metricScalarAt g z * Real.sqrt (metricScalarAt g z) * Real.sqrt (g.inner z v v)

private theorem radius_one_side (g : SmoothRiemannianMetric ThreeModel M) {q C l r : ℝ}
    (hq : 0 < q) (hC : 0 ≤ C) (hgrad : gradientAbove g q C) (hl : q < l)
    {x y : M} (hr : 0 ≤ r) (hxy : y ∈ riemannianClosedBallOf g x r) :
    scalarRadius l (metricScalarAt g y) - scalarRadius l (metricScalarAt g x) ≤ C / 2 * r := by
  let m := max l (metricScalarAt g y)
  have hm : 0 < m := (hq.trans hl).trans_le (le_max_left _ _)
  by_cases hx : m ≤ metricScalarAt g x
  · have hx' : l ≤ metricScalarAt g x := (le_max_left _ _).trans hx
    unfold scalarRadius
    rw [max_eq_right hx']
    -- The path-length lemma uses only one metric in its metric-family bundle.
    let family : SolutionOn (I := ThreeModel) (M := M) (RealTimeInterval.univ 0) := ⟨⟨fun _ => g⟩⟩
    exact inv_sqrt_sub_inv_sqrt_scalar_le_of_threshold_gradient_bound family (s := 0)
      hC (hl.trans_le (le_max_left _ _)) hgrad hx (le_max_right _ _) hr hxy
  · have hmax : max l (metricScalarAt g x) ≤ m :=
      max_le (le_max_left _ _) (le_of_not_ge hx)
    have hpos : 0 < max l (metricScalarAt g x) := (hq.trans hl).trans_le (le_max_left _ _)
    have hcomp := inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt hmax)
    dsimp only [scalarRadius]
    exact (sub_nonpos.mpr hcomp).trans (mul_nonneg (by positivity) hr)

/-- The exact threshold is allowed, including points at which R = q.
The gradient bound is needed only on the open set where R exceeds q. -/
theorem truncated_radius_lipschitz (g : SmoothRiemannianMetric ThreeModel M) {q C r : ℝ}
    (hq : 0 < q) (hC : 0 ≤ C) (hgrad : gradientAbove g q C)
    {x y : M} (hr : 0 ≤ r) (hxy : y ∈ riemannianClosedBallOf g x r) :
    |scalarRadius q (metricScalarAt g y) - scalarRadius q (metricScalarAt g x)| ≤ C / 2 * r := by
  have hyx : x ∈ riemannianClosedBallOf g y r := by
    change riemannianEDistOf g y x ≤ ENNReal.ofReal r
    rw [riemannianEDistOf_comm]
    exact hxy
  have hcontinuity (R : ℝ) : ContinuousAt (fun l => scalarRadius l R) q := by
    apply ContinuousAt.inv₀
    · exact (continuousAt_id.max continuousAt_const).sqrt
    · exact (Real.sqrt_pos.mpr (hq.trans_le (le_max_left _ _))).ne'
  have hlim := ((hcontinuity (metricScalarAt g y)).sub (hcontinuity (metricScalarAt g x))).abs
  apply le_of_tendsto (hlim.tendsto.mono_left (show 𝓝[>] q ≤ 𝓝 q from nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin] with l hl
  change |scalarRadius l (metricScalarAt g y) - scalarRadius l (metricScalarAt g x)| ≤ C / 2 * r
  exact abs_le.mpr ⟨by linarith [radius_one_side g hq hC hgrad hl hr hyx],
    radius_one_side g hq hC hgrad hl hr hxy⟩


private theorem compare_heights {A B k K : ℝ} (hA : 0 < A) (hB : 0 < B) (hk : 0 < k)
    (hK : 0 < K) (hlower : k / Real.sqrt A ≤ 1 / Real.sqrt B)
    (hupper : 1 / Real.sqrt B ≤ K / Real.sqrt A) : A / K ^ 2 ≤ B ∧ B ≤ A / k ^ 2 := by
  have ha := Real.sqrt_pos.mpr hA
  have hb := Real.sqrt_pos.mpr hB
  have hs := (div_le_div_iff₀ ha hb).mp hlower
  have hl := (div_le_div_iff₀ hb ha).mp hupper
  rw [one_mul] at hs hl
  have hsmall := pow_le_pow_left₀ (mul_nonneg hk.le hb.le) hs 2
  have hlarge := pow_le_pow_left₀ ha.le hl 2
  rw [mul_pow, Real.sq_sqrt hB.le, Real.sq_sqrt hA.le] at hsmall
  rw [mul_pow, Real.sq_sqrt hB.le, Real.sq_sqrt hA.le] at hlarge
  constructor
  · exact (div_le_iff₀ (sq_pos_of_pos hK)).mpr (by linarith)
  · exact (le_div_iff₀ (sq_pos_of_pos hk)).mpr (by linarith)

/-- A known fraction of the scalar radius buys two-sided control of the
curvature height. All scalar curvatures in the conclusion are truncated at q;
thus the statement also holds when the untruncated scalar changes sign. -/
theorem height_comparison_on_ball (g : SmoothRiemannianMetric ThreeModel M) {q C r η : ℝ}
    (hq : 0 < q) (hC : 0 ≤ C) (hgrad : gradientAbove g q C)
    {x y : M} (hr : 0 ≤ r) (hxy : y ∈ riemannianClosedBallOf g x r)
    (hη : 0 ≤ η) (hη1 : η < 1) (hbudget : C / 2 * r ≤ η * scalarRadius q (metricScalarAt g x)) :
    max q (metricScalarAt g x) / (1 + η)^2 ≤ max q (metricScalarAt g y) ∧
      max q (metricScalarAt g y) ≤ max q (metricScalarAt g x) / (1 - η)^2 := by
  let A := max q (metricScalarAt g x)
  let B := max q (metricScalarAt g y)
  have hA : 0 < A := hq.trans_le (le_max_left _ _)
  have hB : 0 < B := hq.trans_le (le_max_left _ _)
  have h := abs_le.mp (truncated_radius_lipschitz g hq hC hgrad hr hxy)
  change C / 2 * r ≤ η * (Real.sqrt A)⁻¹ at hbudget
  change -(C / 2 * r) ≤ (Real.sqrt B)⁻¹ - (Real.sqrt A)⁻¹ ∧
    (Real.sqrt B)⁻¹ - (Real.sqrt A)⁻¹ ≤ C / 2 * r at h
  apply compare_heights hA hB (by linarith : 0 < 1 - η) (by linarith : 0 < 1 + η)
  · rw [div_eq_mul_inv, one_div]
    nlinarith [h.1]
  · rw [one_div, div_eq_mul_inv]
    nlinarith [h.2]

/-- A point with scalar Q > 9q/4 has a genuine high-curvature core:
within distance 1/(C √Q), the untruncated scalar lies between 4Q/9 and 4Q. -/
theorem high_curvature_core (g : SmoothRiemannianMetric ThreeModel M) {q C : ℝ}
    (hq : 0 < q) (hC : 0 < C) (hgrad : gradientAbove g q C)
    {x y : M} (hhigh : 9 * q / 4 < metricScalarAt g x)
    (hxy : y ∈ riemannianClosedBallOf g x (1 / (C * Real.sqrt (metricScalarAt g x)))) :
    4 * metricScalarAt g x / 9 ≤ metricScalarAt g y ∧
      metricScalarAt g y ≤ 4 * metricScalarAt g x := by
  let Q := metricScalarAt g x
  have hQ : 0 < Q := by dsimp only [Q]; linarith
  have hxmax : max q Q = Q := max_eq_right (by dsimp only [Q]; linarith)
  have hsQ := Real.sqrt_pos.mpr hQ
  have hr : 0 ≤ 1 / (C * Real.sqrt Q) := by positivity
  have hbudget : C / 2 * (1 / (C * Real.sqrt Q)) ≤ (1 / 2) * scalarRadius q Q := by
    rw [scalarRadius, hxmax]
    apply le_of_eq
    field_simp [hC.ne', hsQ.ne']
  have h := height_comparison_on_ball g hq hC.le hgrad hr hxy
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num) hbudget
  change max q Q / (1 + 1 / 2)^2 ≤ max q (metricScalarAt g y) ∧
    max q (metricScalarAt g y) ≤ max q Q / (1 - 1 / 2)^2 at h
  rw [hxmax] at h
  have hl : 4 * Q / 9 ≤ max q (metricScalarAt g y) := by
    convert h.1 using 1
    ring
  have hu : max q (metricScalarAt g y) ≤ 4 * Q := by
    convert h.2 using 1
    ring
  have hlow : q < 4 * Q / 9 := by dsimp only [Q]; linarith
  have hy : q < metricScalarAt g y := (lt_max_iff.mp (hlow.trans_le hl)).resolve_left (lt_irrefl _)
  rw [max_eq_right hy.le] at hl hu
  exact ⟨hl,hu⟩


variable [SigmaCompactSpace M]

private theorem local_gradient_of_canonical (g : SmoothRiemannianMetric ThreeModel M)
    (U : TopologicalSpace.Opens M) {q eps C₁ C₂ : ℝ}
    (hgood : ∀ z ∈ U, q < metricScalarAt g z →
      Nonempty (FiniteHorn.SpatialCanonicalWitness g eps C₁ C₂ z)) :
    gradientAbove (g.restrictOpen U) q C₂ := by
  let : IsManifold ThreeModel 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold ThreeModel 1 U := IsManifold.of_le (n := ∞) (by decide)
  have hf : metricScalarAt (g.restrictOpen U) = (metricScalarAt g) ∘ (Subtype.val : U → M) := by
    funext z
    exact metricScalarAt_restrictOpen g U z
  intro z hz v
  rw [metricScalarAt_restrictOpen] at hz
  obtain ⟨W⟩ := hgood z z.property hz
  have hd := mfderiv_comp z ((metricScalar_smooth g).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := ThreeModel) (U := U) (n := ∞)).mdifferentiableAt (by simp))
  have h := W.gradient (mfderiv ThreeModel ThreeModel (Subtype.val : U → M) z v)
  rw [hf, hd, ContinuousLinearMap.comp_apply, Function.comp_apply,
    SmoothRiemannianMetric.restrictOpen_inner, mfderiv_subtype_val_apply] at ⊢
  simpa only [mfderiv_subtype_val_apply] using h

/-- At a selected point of scalar Q, canonical geometry is needed only above
4Q and only inside this one open ball. It forces the actual scalar to stay
below 16Q throughout the ball of radius 1/(2 C₂ √Q). -/
theorem seed_ball_of_local_canonical (g : SmoothRiemannianMetric ThreeModel M)
    (x : M) {eps C₁ C₂ : ℝ} (hC : 0 < C₂) (hQ : 0 < metricScalarAt g x)
    (hgood : ∀ y ∈ riemannianBallOf g x (1 / (2 * C₂ * Real.sqrt (metricScalarAt g x))),
      4 * metricScalarAt g x < metricScalarAt g y →
        Nonempty (FiniteHorn.SpatialCanonicalWitness g eps C₁ C₂ y)) :
    ∀ y ∈ riemannianBallOf g x (1 / (2 * C₂ * Real.sqrt (metricScalarAt g x))),
      metricScalarAt g y ≤ 16 * metricScalarAt g x := by
  let Q := metricScalarAt g x
  let r := 1 / (2 * C₂ * Real.sqrt Q)
  have hr : 0 < r := by dsimp only [r,Q]; positivity
  let U : TopologicalSpace.Opens M := ⟨riemannianBallOf g x r,
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g x) continuous_const⟩
  have hx : x ∈ U := by
    change riemannianEDistOf g x x < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  let p : U := ⟨x,hx⟩
  have hp : metricScalarAt (g.restrictOpen U) p = Q := metricScalarAt_restrictOpen g U p
  have hmax : max (4 * Q) Q = 4 * Q := max_eq_left (by dsimp [Q]; linarith)
  have hscale : Real.sqrt (4 * Q) = 2 * Real.sqrt Q := by
    rw [Real.sqrt_mul (show 0 ≤ (4 : ℝ) by norm_num)]
    norm_num
  have hbudget : C₂ / 2 * r ≤
      (1 / 2) * scalarRadius (4 * Q) (metricScalarAt (g.restrictOpen U) p) := by
    rw [hp,scalarRadius,hmax,hscale]
    dsimp only [r]
    apply le_of_eq
    field_simp [hC.ne',(Real.sqrt_pos.mpr hQ).ne']
  have grad := local_gradient_of_canonical g U hgood
  intro y hy
  let z : U := ⟨y,hy⟩
  have hdist := Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset
    g U p z (r := r) (Subset.rfl) hy
  have hc := height_comparison_on_ball (g.restrictOpen U) (show 0 < 4 * Q by dsimp [Q]; positivity)
    hC.le grad hr.le (show z ∈ riemannianClosedBallOf (g.restrictOpen U) p r from hdist.le)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num) hbudget
  have hu := hc.2
  rw [hp,hmax,metricScalarAt_restrictOpen] at hu
  exact (le_max_right (4 * Q) (metricScalarAt g y)).trans (hu.trans_eq (by ring))

end RicciFlow.Book.CanonicalRadius

/-!
# Backward scalar comparison above a curvature threshold
A Ricci-flow worldline carries a quadratic time-derivative estimate at high
scalar curvature. The following first-return argument does not need a derivative
bound at lower curvature. It also records the sharp comparison envelope.
-/

set_option autoImplicit false

open Set

namespace RicciFlow.Book.ScalarBarrier

/-- Until the first return to the terminal upper level, the inverse scalar is
C-Lipschitz in the relevant direction. Values below that level need no derivative estimate. -/
theorem inverse_drop_to_terminal_level {f : ℝ → ℝ} {a b s M C : ℝ}
    (hM : 0 < M) (hC : 0 ≤ C) (hs : s ∈ Icc a b) (hstart : M < f s)
    (hcont : ContinuousOn f (Icc a b)) (hterminal : f b ≤ M)
    (hhigh : ∀ t ∈ Ioo a b, M < f t →
      DifferentiableAt ℝ f t ∧ |deriv f t| ≤ C * (f t) ^ 2) :
    M⁻¹ - (f s)⁻¹ ≤ C * (b - s) := by
  have hsb : Icc s b ⊆ Icc a b := Icc_subset_Icc hs.1 le_rfl
  let low := Icc s b ∩ f ⁻¹' Iic M
  have hcompact : IsCompact low :=
    (hcont.mono hsb).lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc M
  obtain ⟨u, hu⟩ := hcompact.exists_isLeast
    (show low.Nonempty from ⟨b, ⟨⟨hs.2, le_rfl⟩, hterminal⟩⟩)
  have hub : u ∈ Icc s b := hu.1.1
  have hsu : s < u := lt_of_le_of_ne hub.1 (by
    intro heq
    exact (not_le.mpr hstart) (heq ▸ hu.1.2))
  have hbefore : ∀ t ∈ Ico s u, M < f t := by
    intro t ht
    by_contra! hlow
    exact (not_le.mpr ht.2) (hu.2 (show t ∈ low from ⟨⟨ht.1, ht.2.le.trans hub.2⟩, hlow⟩))
  have hsub : Icc s u ⊆ Icc a b := Icc_subset_Icc hs.1 hub.2
  have hlevel : f u = M := by
    obtain ⟨v, hv, hev⟩ := intermediate_value_Icc' hsu.le (hcont.mono hsub)
      (show M ∈ Icc (f u) (f s) from ⟨hu.1.2, hstart.le⟩)
    have huv := hu.2 (show v ∈ low from ⟨⟨hv.1, hv.2.trans hub.2⟩, hev.le⟩)
    simpa [le_antisymm hv.2 huv] using hev
  have hpos : ∀ t ∈ Icc s u, 0 < f t := by
    intro t ht
    rcases ht.2.eq_or_lt with he | hlt
    · simpa [he, hlevel] using hM
    · exact hM.trans (hbefore t ⟨ht.1, hlt⟩)
  have hder (t : ℝ) (ht : t ∈ Ioo s u) := hhigh t
    (show t ∈ Ioo a b from ⟨hs.1.trans_lt ht.1, ht.2.trans_le hub.2⟩)
    (hbefore t ⟨ht.1.le, ht.2⟩)
  obtain ⟨z, hz, heq⟩ := exists_hasDerivAt_eq_slope (fun t => (f t)⁻¹)
    (fun t => -deriv f t / (f t)^2) hsu
    ((hcont.mono hsub).inv₀ (fun t ht => (hpos t ht).ne'))
    (fun t ht => (hder t ht).1.hasDerivAt.inv (hpos t ⟨ht.1.le, ht.2.le⟩).ne')
  have hCz : -deriv f z / (f z)^2 ≤ C := by
    rw [div_le_iff₀ (sq_pos_of_pos (hpos z ⟨hz.1.le, hz.2.le⟩))]
    exact (neg_le_abs _).trans (hder z hz).2
  rw [heq, hlevel, div_le_iff₀ (sub_pos.mpr hsu)] at hCz
  exact hCz.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hub.2 _) hC)

/-- If the terminal scalar is at most M, the earlier scalar lies below the
quadratic comparison solution. This applies across arbitrarily many returns
below M within a smooth time slab. -/
theorem backward_envelope {f : ℝ → ℝ} {a b s M C : ℝ}
    (hM : 0 < M) (hC : 0 ≤ C) (hs : s ∈ Icc a b)
    (hcont : ContinuousOn f (Icc a b)) (hterminal : f b ≤ M)
    (hhigh : ∀ t ∈ Ioo a b, M < f t →
      DifferentiableAt ℝ f t ∧ |deriv f t| ≤ C * (f t) ^ 2)
    (hwindow : 0 < 1 - C * M * (b - s)) :
    f s ≤ M / (1 - C * M * (b - s)) := by
  rw [le_div_iff₀ hwindow]
  have htime : 0 ≤ C*M*(b-s) := mul_nonneg (mul_nonneg hC hM.le) (sub_nonneg.mpr hs.2)
  by_cases hlow : f s ≤ M
  · exact (mul_le_mul_of_nonneg_right hlow hwindow.le).trans (by nlinarith [mul_nonneg hM.le htime])
  have hhighStart := lt_of_not_ge hlow
  have hfs := hM.trans hhighStart
  have hinv := inverse_drop_to_terminal_level hM hC hs hhighStart hcont hterminal hhigh
  have hmul := mul_le_mul_of_nonneg_right hinv (mul_nonneg hM.le hfs.le)
  have he : (M⁻¹ - (f s)⁻¹) * (M*f s) = f s - M := by field_simp
  rw [he] at hmul
  nlinarith

/-- In particular, a backward time with C M Δt ≤ 1/2 at most doubles the bound.
This formulation also includes C = 0. -/
theorem backward_doubling {f : ℝ → ℝ} {a b s M C : ℝ}
    (hM : 0 < M) (hC : 0 ≤ C) (hs : s ∈ Icc a b)
    (hcont : ContinuousOn f (Icc a b)) (hterminal : f b ≤ M)
    (hhigh : ∀ t ∈ Ioo a b, M < f t →
      DifferentiableAt ℝ f t ∧ |deriv f t| ≤ C * (f t) ^ 2)
    (hwindow : C * M * (b - s) ≤ 1 / 2) : f s ≤ 2 * M := by
  have hpos : 0 < 1-C*M*(b-s) := by linarith
  refine (backward_envelope hM hC hs hcont hterminal hhigh hpos).trans ?_
  rw [div_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_right hwindow hM.le]

end RicciFlow.Book.ScalarBarrier

/-!
# Hamilton–Ivey pinching below the square-root-time scale
The logarithmic Hamilton–Ivey inequality gives an explicit threshold on the
rescaled age of a three-dimensional Ricci flow. Its negative curvature then
has an arbitrarily small lower bound in curvature units wherever the rescaled
scalar curvature is bounded above.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace RicciFlow.Book.LatePinching

universe u

/-- A sufficient age, in the units of the rescaled metric, for the negative
part of the doubled least eigenvalue to be smaller than ε. -/
def ageThreshold (B ε : ℝ) : ℝ := Real.exp (4+B/ε)/ε

/-- The quantitative logarithmic argument concerns the actual fixed
Hamilton–Ivey region, with the convention that ν is twice the least curvature
operator eigenvalue. Once its rescaled age is large, -ν < ε. -/
theorem negative_eigenvalue_below_of_age {a R ν B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε) (hold : ageThreshold B ε ≤ a)
    (hpin : (R, ν) ∈ fixedHamiltonIveyRegion a) (hscalar : R ≤ B) :
    -ν < ε := by
  by_contra! hneg
  have harg := (div_le_iff₀ hε).mp hold
  have ha : 0 < a := (div_pos (Real.exp_pos _) hε).trans_le hold
  have hpos : 0 < -ν := hε.trans_le hneg
  have hlog : 4+B/ε ≤ Real.log (a*(-ν)) :=
    (Real.le_log_iff_exp_le (mul_pos ha hpos)).mpr
      (harg.trans (mul_le_mul_of_nonneg_left hneg ha.le))
  have hbar : (-ν)*(Real.log (a*(-ν))-3) ≤ R := by
    rcases hpin with hn | hbar
    · linarith
    · exact hbar
  have hprod : ε*(1+B/ε) ≤ (-ν)*(Real.log (a*(-ν))-3) :=
    mul_le_mul hneg (by linarith) (by positivity) hpos.le
  have hid : ε*(1+B/ε) = ε+B := by field_simp
  linarith

/-- Metric scaling multiplies the age in the fixed Hamilton–Ivey region by the
same factor and divides both the scalar and the doubled eigenvalue by it. -/
theorem fixed_region_scaled {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] (g : SmoothRiemannianMetric ThreeModel M)
    (x : M) (a Q : ℝ) (hQ : 0 < Q) (h : InFixedHamiltonIveyRegion g a x) :
    InFixedHamiltonIveyRegion (scaleMetric Q hQ g) (Q * a) x := by
  rw [inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion] at h ⊢
  rw [metricScalarAt_scaleMetric,
    DifferentialGeometry.Geometry.Curvature.leastCurvatureOperatorEigenvalueAt_scaleMetric]
  rw [← mul_div_assoc]
  simpa only [div_eq_mul_inv, mul_comm Q⁻¹] using
    (mem_fixedHamiltonIveyRegion_scale_iff hQ a _ _).mpr h

/-- An explicit lower bound on every two-plane, and on the whole curvature
operator, in the normalized metric. The scalar upper bound is measured in that
same metric. This applies to a metric ball point by point with uniform B. -/
theorem scaled_operator_and_sectional_lower {M : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] (g : SmoothRiemannianMetric ThreeModel M)
    (x : M) {a Q B ε : ℝ} (hQ : 0 < Q) (hB : 0 ≤ B) (hε : 0 < ε)
    (hold : ageThreshold B ε ≤ Q * a) (hpin : InFixedHamiltonIveyRegion g a x)
    (hR : metricScalarAt (scaleMetric Q hQ g) x ≤ B) :
    let G := scaleMetric Q hQ g
    curvatureOperatorLowerBoundAt G x (metricAlgebraicCurvatureTensorAt G x) (ε/2) ∧
      SectionalBoundedBelowAt G x (-(ε/2)) := by
  intro G
  have pin := fixed_region_scaled g x a Q hQ hpin
  have hp := (inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion G (Q * a) x).mp pin
  have hneg := negative_eigenvalue_below_of_age hB hε hold hp hR
  obtain ⟨basis,horth⟩ := exists_orthonormalBasisAt G x
    (show Module.finrank ℝ ThreeSpace = 3 by simp)
  have hop : curvatureOperatorLowerBoundAt G x (metricAlgebraicCurvatureTensorAt G x) (ε/2) :=
    (curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le basis horth).mpr
      (by linarith only [hneg])
  exact ⟨hop, sectionalBoundedBelowAt_of_curvatureOperatorLowerBoundAt G x hop⟩

end RicciFlow.Book.LatePinching

/-!
# A material backward window at a selected point of a smooth three-dimensional flow

The selected failure is a failure of the geometric spacetime canonical witness.
At points of at least twice its scalar curvature, that same witness gives the
spatial gradient and time derivative. No derivative bound below the recognition
threshold, or on the initial failure, enters the argument.
-/

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open RicciFlow.Book.CanonicalRadius RicciFlow.Book.ScalarBarrier
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Book.SmoothWindow

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval} {S : SolutionOn (I := ThreeModel) (M := M) D}

/-- On a compact smooth flow the scalar cap follows from joint continuity
on a closed observation interval lying inside the regular time-set. -/
theorem scalar_cap_on_slab (hS : IsSolutionOn S) {a b : ℝ} (hab : Icc a b ⊆ D.regular) :
    ∃ K : ℝ, ∀ x : M, ∀ s ∈ Icc a b, S.scalar s x ≤ K := by
  have hc : ContinuousOn (fun z : ℝ × M => S.scalar z.1 z.2) (Icc a b ×ˢ univ) :=
    hS.scalarCont.mono (prod_mono (hab.trans D.regular_subset) Subset.rfl)
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image hc
  exact ⟨K,fun x t ht => hK ⟨(t,x),⟨ht,mem_univ x⟩,rfl⟩⟩

/-- Each point of the terminal curvature-scale ball keeps scalar curvature
at most 32Q for a backward time 1/(32CQ). The high points carry genuine
spacetime canonical witnesses. Their spatial and temporal estimates are
used on different paths. -/
theorem material_window_of_recognition (hS : IsSolutionOn S) {eps C₁ C Q t : ℝ} {x : M}
    (hC : 1 ≤ C) (hQ : 0 < Q) (hx : S.scalar t x = Q)
    (hregular : Icc (t - 1 / Q) t ⊆ D.regular)
    (hgood : ∀ y ∈ riemannianBallOf (S.base.metric t) x (1 / (2 * C * Real.sqrt Q)),
      ∀ s ∈ Icc (t - 1 / Q) t, 2 * Q ≤ S.scalar s y →
      Nonempty (CanonicalWitness S eps C₁ C y s)) :
    ∀ y ∈ riemannianBallOf (S.base.metric t) x (1 / (2 * C * Real.sqrt Q)),
      ∀ s ∈ Icc (t - 1 / (32 * C * Q)) t, S.scalar s y ≤ 32 * Q := by
  have hCp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hlen : 1 / (32 * C * Q) ≤ 1 / Q := by
    apply (div_le_div_iff₀ (by positivity) hQ).2
    nlinarith [mul_le_mul_of_nonneg_right hC hQ.le]
  have inside : Icc (t - 1 / (32 * C * Q)) t ⊆ Icc (t - 1 / Q) t :=
    Icc_subset_Icc (by linarith) le_rfl
  have ht : t ∈ Icc (t - 1 / Q) t := ⟨sub_le_self _ (by positivity),le_rfl⟩
  have hxg : metricScalarAt (S.base.metric t) x = Q := hx
  have hpos : 0 < metricScalarAt (S.base.metric t) x := by rw [hxg]; exact hQ
  have spatial := seed_ball_of_local_canonical (S.base.metric t) x (eps := eps) (C₁ := C₁) hCp
    (show 0 < metricScalarAt (S.base.metric t) x from hpos)
    (fun y hy hheight => by
      rw [hxg] at hy
      obtain ⟨W⟩ := hgood y hy t ht (by
        change 4 * metricScalarAt (S.base.metric t) x < S.scalar t y at hheight
        change S.scalar t x = Q at hx
        rw [← hx]; change 2 * metricScalarAt (S.base.metric t) x ≤ _
        linarith [show 0 < metricScalarAt (S.base.metric t) x from hpos])
      exact ⟨W.toSpatial⟩)
  change ∀ y ∈ riemannianBallOf (S.base.metric t) x (1 / (2 * C * Real.sqrt (S.scalar t x))),
    S.scalar t y ≤ 16 * S.scalar t x at spatial
  rw [hx] at spatial
  intro y hy s hs
  have hd (v : ℝ) (hv : v ∈ Icc (t - 1 / (32 * C * Q)) t) :=
    differentiableAt_scalar_time hS (hregular (inside hv)) y
  have htime : C * (16 * Q) * (t - s) ≤ 1 / 2 := by
    have step : t - s ≤ 1 / (32 * C * Q) := by linarith only [hs.1]
    have h := (le_div_iff₀ (show 0 < 32 * C * Q by positivity)).mp step
    linarith only [h]
  have bound := backward_doubling (f := fun v => S.scalar v y)
    (show 0 < 16 * Q by positivity) hCp.le hs
    (fun v hv => (hd v hv).continuousAt.continuousWithinAt) (spatial y hy)
    (fun v hv hh => by
      have hv' : v ∈ Icc (t - 1 / (32 * C * Q)) t := ⟨hv.1.le,hv.2.le⟩
      obtain ⟨W⟩ := hgood y hy v (inside hv') (by linarith)
      refine ⟨hd v hv', ?_⟩
      have der := W.time_derivative
      rwa [(hd v hv').derivWithin (uniqueDiffWithinAt_Iic v)] at der)
    htime
  linarith only [bound]

/-- Starting from one actual failure and a regular interval of length 2/Q₀,
select a failure with Q ≥ Q₀ and a material backward cylinder on which R ≤ 32Q. -/
theorem select_material_window (hS : IsSolutionOn S) {eps C₁ C t₀ : ℝ} (x₀ : M)
    (hC : 1 ≤ C) (hQ₀ : 0 < S.scalar t₀ x₀)
    (hreg : Icc (t₀ - 2 / S.scalar t₀ x₀) t₀ ⊆ D.regular)
    (hfail : ¬Nonempty (CanonicalWitness S eps C₁ C x₀ t₀)) :
    ∃ (x : M) (t : ℝ), let Q := S.scalar t x
      ¬Nonempty (CanonicalWitness S eps C₁ C x t) ∧ S.scalar t₀ x₀ ≤ Q ∧ t ≤ t₀ ∧
      t₀ - 2 / S.scalar t₀ x₀ ≤ t - 2 / Q ∧
      (∀ y : M, ∀ s ∈ Icc (t - 1 / Q) t, 2 * Q ≤ S.scalar s y →
        Nonempty (CanonicalWitness S eps C₁ C y s)) ∧
      ∀ y ∈ riemannianBallOf (S.base.metric t) x (1 / (2 * C * Real.sqrt Q)),
        ∀ s ∈ Icc (t - 1 / (32 * C * Q)) t, S.scalar s y ≤ 32 * Q := by
  obtain ⟨K, hK⟩ := scalar_cap_on_slab hS hreg
  have pick := _root_.RicciFlow.exists_backward_point_of_failure
    (fun y s => S.scalar s y) (fun y s => Nonempty (CanonicalWitness S eps C₁ C y s))
    (H := 1) zero_le_one hQ₀ hfail (by simpa using (show
      ∃ A : ℝ, ∀ y s, s ∈ Icc (t₀ - 2 / S.scalar t₀ x₀) t₀ → S.scalar s y ≤ A from ⟨K, hK⟩))
  simp only [mul_one] at pick
  obtain ⟨x, t, hbad, hQ, ht, hstart, hgood⟩ := pick
  have hQp := hQ₀.trans_le hQ
  have hs : Icc (t - 1 / S.scalar t x) t ⊆ D.regular := by
    apply Subset.trans ?_ hreg
    apply Icc_subset_Icc _ ht
    exact hstart.trans (sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) hQp.le) t)
  exact ⟨x, t, hbad, hQ, ht, hstart, hgood,
    material_window_of_recognition hS hC hQp rfl hs (fun y _ => hgood y)⟩

end RicciFlow.Book.SmoothWindow

/-!
# Earlier metric balls around a prescribed neighbor of a selected point

The scalar bound on a material set leaves open whether a short path at an earlier
time can exit that set. Hamilton–Ivey pinching first bounds the full tensor.
Metric evolution and a first-exit comparison then capture an earlier ball.
-/

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Tensor0SBundle RicciFlow.Book.LatePinching
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Book.SmoothWindow

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval} {S : SolutionOn (I := ThreeModel) (M := M) D}

omit [CompactSpace M] in
/-- In physical units, the pinching age and R ≤ 32Q give |Rm| ≤ 34√3 Q. -/
theorem curvature_bound_at_material_point (g : SmoothRiemannianMetric ThreeModel M)
    (x : M) {a Q : ℝ} (hQ : 0 < Q) (hold : ageThreshold 32 1 ≤ Q * a)
    (hpin : InFixedHamiltonIveyRegion g a x) (hR : metricScalarAt g x ≤ 32 * Q) :
    Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤ 34 * Real.sqrt 3 * Q := by
  have hnormalized : metricScalarAt (scaleMetric Q hQ g) x ≤ 32 := by
    rw [metricScalarAt_scaleMetric]
    simpa only [div_eq_inv_mul] using (div_le_iff₀ hQ).mpr hR
  have pin := (scaled_operator_and_sectional_lower g x hQ (by norm_num) zero_lt_one
    hold hpin hnormalized).1
  have op := (curvatureOperatorLowerBoundAt_scaleMetric_iff g Q hQ x (1/2)).mp pin
  let constFlow : SolutionOn (I := ThreeModel) (M := M) (RealTimeInterval.univ 0) :=
    ⟨⟨fun _ => g⟩⟩
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt g x
    (show Module.finrank ℝ ThreeSpace = 3 by simp)
  let A := metricAlgebraicCurvatureTensorAt g x
  let k := orderedSectionalCurvaturesAt x basis A
  have hmin : -(k 2) ≤ Q * (1/2) :=
    (curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le g basis horth).mp op
  have hanti : Antitone k := orderedSectionalCurvaturesAt_antitone x basis A
  have hlo (i : Fin 3) : -(Q/2) ≤ k i := by
    have hi : i ≤ (2 : Fin 3) := by fin_cases i <;> decide
    linarith only [hmin,hanti hi]
  have hsum := scalar_eq_two_mul_sum_orderedSectionalCurvaturesAt constFlow
    (t := 0) basis horth
  change metricScalarAt g x = 2 * ∑ i : Fin 3, k i at hsum
  rw [Fin.sum_univ_three] at hsum
  have habs (i : Fin 3) : |k i| ≤ 17 * Q := by
    exact abs_le.mpr ⟨by linarith only [hlo i,hQ],
      by linarith only [hanti (Fin.zero_le i),hlo 1,hlo 2,hsum,hR]⟩
  exact (sqrt_normSq0S_le_of_abs_orderedSectionalCurvaturesAt_le
    g x basis horth A habs).trans_eq (by ring)

/-- On a short subinterval of the material estimate, the flow changes
squared lengths in the ball by at most exp(1). Hence an earlier ambient ball
around each y in the terminal half-ball stays inside the terminal material ball. -/
theorem earlier_ball_of_material_control (hS : IsSolutionOn S) {C Q r t : ℝ}
    (x : M) (hC : 1 ≤ C) (hQ : 0 < Q) (hr : 0 < r)
    (hreg : Icc (t - 1 / (4096 * C * Q)) t ⊆ D.regular)
    (hcurv : ∀ z ∈ riemannianBallOf (S.base.metric t) x r,
      ∀ v ∈ Icc (t - 1 / (4096 * C * Q)) t,
        Real.sqrt (normSq0S (S.base.metric v) z 4 (S.base.rm04 v z)) ≤
          34 * Real.sqrt 3 * Q) :
    (∀ z ∈ riemannianBallOf (S.base.metric t) x r,
      ∀ s ∈ Icc (t - 1 / (4096 * C * Q)) t, ∀ v ∈ Icc (t - 1 / (4096 * C * Q)) t,
        ∀ w : TangentSpace ThreeModel z, (S.base.metric v).inner z w w ≤
          Real.exp 1 * (S.base.metric s).inner z w w) ∧
    ∀ y ∈ riemannianBallOf (S.base.metric t) x (r / 2),
      ∀ s ∈ Icc (t - 1 / (4096 * C * Q)) t,
        riemannianBallOf (S.base.metric s) y (r / (2 * Real.sqrt (Real.exp 1))) ⊆
          riemannianBallOf (S.base.metric t) x r := by
  have hCp : 0 < C := zero_lt_one.trans_le hC
  let J := Icc (t - 1 / (4096 * C * Q)) t
  have htime : t ∈ J := ⟨sub_le_self _ (by positivity), le_rfl⟩
  have metric (z : M) (hz : z ∈ riemannianBallOf (S.base.metric t) x r)
      (s : ℝ) (hs : s ∈ J) (v : ℝ) (hv : v ∈ J) (w : TangentSpace ThreeModel z) :
      (S.base.metric v).inner z w w ≤ Real.exp 1 * (S.base.metric s).inner z w w := by
    have norm (u : ℝ) (hu : u ∈ J) :
        normSq0S (S.base.metric u) z 4 (S.base.rm04 u z) ≤ (68 * Q) ^ 2 := by
      have hl : Real.sqrt 3 ≤ 2 := by
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
      have hn := hcurv z hz u hu
      have hvv : Real.sqrt (normSq0S (S.base.metric u) z 4 (S.base.rm04 u z)) ≤ 68 * Q := by
        nlinarith [mul_le_mul_of_nonneg_right hl hQ.le]
      exact (Real.sqrt_le_iff.mp hvv).2
    have cmp := (metric_inner_exp_bounds_of_curvature_bound S hS
      (hreg.trans D.regular_subset) (Ioo_subset_Icc_self.trans hreg) z norm hv hs w).2
    rw [show Module.finrank ℝ ThreeSpace = 3 by simp, Real.sqrt_sq (by positivity)] at cmp
    have hdiff : |v-s| ≤ 1 / (4096 * C * Q) := by
      apply abs_le.mpr
      exact ⟨by linarith only [hv.1,hs.2], by linarith only [hv.2,hs.1]⟩
    have hratio : 1 / (4096 * C * Q) ≤ 1 / (4096 * Q) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hC hQ.le]
    have hsmall := (le_div_iff₀ (show 0 < 4096 * Q by positivity)).mp (hdiff.trans hratio)
    have hpow : 2 * (↑(3 : ℕ) : ℝ)^2 * (68*Q) * |v-s| ≤ 1 := by
      norm_num
      nlinarith only [hsmall,mul_nonneg (abs_nonneg (v-s)) hQ.le]
    exact cmp.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hpow)
      (metric_inner_self_nonneg (S.base.metric s) z w))
  refine ⟨metric, ?_⟩
  intro y hy s hs
  exact Geometry.Metric.riemannianEDistOf_ball_subset_of_local_quad
    (S.base.metric t) (S.base.metric s) x y hr (Real.exp_pos 1) hy
    (fun z hz w => metric z hz s hs t htime w)

/-- The spatial radius and shorter time used for comparison of metrics. -/
def windowRadius (C Q : ℝ) : ℝ := 1 / (2 * C * Real.sqrt Q)

/-- Physical duration of the smaller interval. -/
def comparisonTime (C Q : ℝ) : ℝ := 1 / (4096 * C * Q)

/-- Quantitative control on a material domain, together with capture of
actual ambient balls in the earlier metrics. The point y may be prescribed
anywhere in the terminal half-ball after the failure (x,t) has been selected. -/
structure BackwardWindow (S : SolutionOn (I := ThreeModel) (M := M) D)
    (x : M) (t C Q : ℝ) : Prop where
  scalar : ∀ z ∈ riemannianBallOf (S.base.metric t) x (windowRadius C Q),
    ∀ s ∈ Icc (t - 1 / (32 * C * Q)) t, S.scalar s z ≤ 32 * Q
  curvature : ∀ z ∈ riemannianBallOf (S.base.metric t) x (windowRadius C Q),
    ∀ s ∈ Icc (t - comparisonTime C Q) t,
      Real.sqrt (normSq0S (S.base.metric s) z 4 (S.base.rm04 s z)) ≤ 34 * Real.sqrt 3 * Q
  metric : ∀ z ∈ riemannianBallOf (S.base.metric t) x (windowRadius C Q),
    ∀ s ∈ Icc (t - comparisonTime C Q) t, ∀ v ∈ Icc (t - comparisonTime C Q) t,
      ∀ w : TangentSpace ThreeModel z, (S.base.metric v).inner z w w ≤
        Real.exp 1 * (S.base.metric s).inner z w w
  ambientBall : ∀ y ∈ riemannianBallOf (S.base.metric t) x (windowRadius C Q / 2),
    ∀ s ∈ Icc (t - comparisonTime C Q) t,
      riemannianBallOf (S.base.metric s) y (windowRadius C Q / (2 * Real.sqrt (Real.exp 1))) ⊆
        riemannianBallOf (S.base.metric t) x (windowRadius C Q)

/-- Select a genuine canonical failure with a protected backward cylinder and
capture a metric ball around each prescribed point of its terminal half-ball.
The only curvature condition on the original slab is Hamilton–Ivey pinching.
The lower bound on age is imposed once, at the initial failure. -/
theorem select_backward_window (hS : IsSolutionOn S) {eps C₁ C t₀ a : ℝ} (x₀ : M)
    (hC : 1 ≤ C) (hQ₀ : 0 < S.scalar t₀ x₀)
    (hreg : Icc (t₀ - 2 / S.scalar t₀ x₀) t₀ ⊆ D.regular)
    (hpin : ∀ s ∈ Icc (t₀ - 2 / S.scalar t₀ x₀) t₀, ∀ z : M,
      InFixedHamiltonIveyRegion (S.base.metric s) (a + s) z)
    (hage : ageThreshold 32 1 + 2 ≤ S.scalar t₀ x₀ * (a + t₀))
    (hfail : ¬Nonempty (CanonicalWitness S eps C₁ C x₀ t₀)) :
    ∃ (x : M) (t : ℝ), let Q := S.scalar t x
      ¬Nonempty (CanonicalWitness S eps C₁ C x t) ∧ S.scalar t₀ x₀ ≤ Q ∧ t ≤ t₀ ∧
      t₀ - 2 / S.scalar t₀ x₀ ≤ t - 2 / Q ∧ BackwardWindow S x t C Q := by
  obtain ⟨x,t,hbad,hQ,ht,hstart,_,hs⟩ := select_material_window hS x₀ hC hQ₀ hreg hfail
  let Q := S.scalar t x
  have hQp : 0 < Q := hQ₀.trans_le hQ
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hlarge : 1 / (32 * C * Q) ≤ 2 / Q := by
    apply (div_le_div_iff₀ (by positivity) hQp).2
    nlinarith [mul_le_mul_of_nonneg_right hC hQp.le]
  have hsmall : comparisonTime C Q ≤ 1 / (32 * C * Q) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_pos hCp hQp]
  have inSlab : Icc (t - comparisonTime C Q) t ⊆ Icc (t₀ - 2 / S.scalar t₀ x₀) t₀ :=
    Icc_subset_Icc (hstart.trans (sub_le_sub_left (hsmall.trans hlarge) t)) ht
  have ageAt (v : ℝ) (hv : v ∈ Icc (t - comparisonTime C Q) t) :
      ageThreshold 32 1 ≤ Q * (a + v) := by
    have ha := (inSlab hv).1
    have ho : (2 / S.scalar t₀ x₀) * S.scalar t₀ x₀ = 2 :=
      div_mul_cancel₀ _ hQ₀.ne'
    have hl : ageThreshold 32 1 ≤ S.scalar t₀ x₀ * (a + v) := by
      nlinarith only [hage, mul_le_mul_of_nonneg_right ha hQ₀.le, ho]
    have hp : 0 < ageThreshold 32 1 := by unfold ageThreshold; positivity
    have htpos : 0 < a + v := pos_of_mul_pos_right (hp.trans_le hl) hQ₀.le
    exact hl.trans (mul_le_mul_of_nonneg_right hQ htpos.le)
  have curvature (z : M) (hz : z ∈ riemannianBallOf (S.base.metric t) x (windowRadius C Q))
      (s : ℝ) (hv : s ∈ Icc (t - comparisonTime C Q) t) :
      Real.sqrt (normSq0S (S.base.metric s) z 4 (S.base.rm04 s z)) ≤ 34 * Real.sqrt 3 * Q := by
    exact curvature_bound_at_material_point (S.base.metric s) z hQp (ageAt s hv)
      (hpin s (inSlab hv) z) (hs z hz s ⟨(sub_le_sub_left hsmall t).trans hv.1,hv.2⟩)
  have hr : 0 < windowRadius C Q := by unfold windowRadius; positivity
  obtain ⟨metric, ball⟩ := earlier_ball_of_material_control hS x hC hQp hr
    (inSlab.trans hreg) curvature
  exact ⟨x,t,hbad,hQ,ht,hstart,⟨hs,curvature,metric,ball⟩⟩

end RicciFlow.Book.SmoothWindow

/-!
# All curvature derivatives on the last half of a selected smooth window

The terminal half-ball supplies a compact curvature-controlled ball at
every one of its material points. Parabolic scaling gives the same derivative
constant for every choice of the starting scalar curvature Q.
-/

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open RicciFlow.Book.LatePinching
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Book.SmoothWindow

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval} {S : SolutionOn (I := ThreeModel) (M := M) D}

/-- Backward duration in the Q-normalized time of the selected mark. -/
def normalizedDuration (C : ℝ) : ℝ := 1 / (4096 * C)

/-- Shi's bound on this normalized window depends on C and on derivative order. -/
def selectedShiConstant (C : ℝ) (m : ℕ) : ℝ :=
  let θ := normalizedDuration C
  let d := 1 / (4 * C)
  shiLocalUniformBound 3 m (68 * (θ / 4))
    ((d / (4 * Real.exp ((3 : ℝ) ^ 2 * 68 * θ))) * Real.sqrt 68 /
      (4 * Real.exp ((3 : ℝ) ^ 2 * 68 * (θ / 4)))) * 68 / Real.sqrt (θ / 4) ^ m

/-- Normalize by Q at the selected point and set its time to zero. On the
last half of the resulting smooth flow window, all curvature derivatives
are bounded on every material point of the terminal half-ball. -/
theorem shi_on_selected_window (hS : IsSolutionOn S) {x : M} {t C Q : ℝ}
    (hC : 1 ≤ C) (hQ : 0 < Q) (W : BackwardWindow S x t C Q)
    (hreg : Icc (t - comparisonTime C Q) t ⊆ D.regular) :
    let θ := normalizedDuration C
    let S₀ := S.parabolicClosedWindow t Q θ hQ (by
      dsimp [θ, normalizedDuration]; have := zero_lt_one.trans_le hC; positivity)
    IsSolutionOn S₀ ∧ ∀ (m : ℕ) (s : ℝ), s ∈ Icc (-(θ / 2)) 0 →
      ∀ y ∈ riemannianBallOf (S.base.metric t) x (windowRadius C Q / 2),
        curvDerivNorm m (S₀.base.metric s) y ≤ selectedShiConstant C m := by
  intro θ S₀
  let d := 1 / (4 * C)
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hθ : 0 < θ := by dsimp [θ, normalizedDuration]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hδ : θ / Q = comparisonTime C Q := by
    dsimp [θ, normalizedDuration, comparisonTime]
    ring
  have hhalf : d / Real.sqrt Q = windowRadius C Q / 2 := by
    dsimp [d, windowRadius]; ring
  have hr : 0 < windowRadius C Q := by unfold windowRadius; positivity
  have hcarrier : Icc (t - θ / Q) t ⊆ D.carrier := by
    rw [hδ]; exact hreg.trans D.regular_subset
  have hregular : Ioo (t - θ / Q) t ⊆ D.regular := by
    rw [hδ]; exact Ioo_subset_Icc_self.trans hreg
  have shi (y : M) (hy : y ∈ riemannianBallOf (S.base.metric t) x (windowRadius C Q / 2)) :=
    shi_curvDerivNorm_parabolicClosedWindow_on_terminal_ball S hS hQ hθ
      (show (0 : ℝ) < 68 by norm_num) hd hcarrier hregular y
      (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact
      (fun v hv z hz => by
        have hin : z ∈ riemannianBallOf (S.base.metric t) x (windowRadius C Q) := by
          rw [hhalf] at hz
          change riemannianEDistOf _ x y < ENNReal.ofReal _ at hy
          change riemannianEDistOf _ y z ≤ ENNReal.ofReal _ at hz
          change riemannianEDistOf _ x z < ENNReal.ofReal _
          calc riemannianEDistOf _ x z ≤ riemannianEDistOf _ x y + riemannianEDistOf _ y z :=
                  riemannianEDistOf_triangle _ x y z
            _ < ENNReal.ofReal (windowRadius C Q / 2) + ENNReal.ofReal (windowRadius C Q / 2) :=
                  ENNReal.add_lt_add_of_lt_of_le
                    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz) hy hz
            _ = ENNReal.ofReal (windowRadius C Q) := by
                  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
        rw [hδ] at hv
        have hbound := W.curvature z hin v hv
        have hsqrt : Real.sqrt 3 ≤ 2 := by
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
        have hupper : Real.sqrt (normSq0S (S.base.metric v) z 4 (S.base.rm04 v z)) ≤ 68 * Q := by
          nlinarith only [mul_le_mul_of_nonneg_right hsqrt hQ.le,hbound]
        have h0 : curvCovDeriv (I := ThreeModel) (S.base.metric v) 0 =
            metricRm04 (S.base.metric v) := rfl
        rw [curvDerivNormSq, h0, metricRm04_apply]
        exact (Real.sqrt_le_iff.mp hupper).2)
  have hcenter : x ∈ riemannianBallOf (S.base.metric t) x (windowRadius C Q / 2) := by
    change riemannianEDistOf _ x x < ENNReal.ofReal _
    rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr (by positivity)
  refine ⟨(shi x hcenter).1, ?_⟩
  intro m s hs y hy
  have hself : y ∈ riemannianClosedBallOf (S₀.base.metric 0) y (d / 4) := by
    change riemannianEDistOf _ y y ≤ ENNReal.ofReal _
    rw [riemannianEDistOf_self]; exact bot_le
  simpa only [selectedShiConstant, S₀, θ, d, show Module.finrank ℝ ThreeSpace = 3 by simp,
    Nat.cast_ofNat] using
    (shi y hy).2.2.2 m s hs y hself

/-- The selected material and ambient estimates, with the normalized Ricci
flow itself and Shi bounds through the final half of its time interval. -/
def RegularBackwardWindow (S : SolutionOn (I := ThreeModel) (M := M) D)
    (x : M) (t C Q : ℝ) : Prop :=
  BackwardWindow S x t C Q ∧ ∃ hQ : 0 < Q, ∃ hθ : 0 < normalizedDuration C,
    let θ := normalizedDuration C
    let S₀ := S.parabolicClosedWindow t Q θ hQ hθ.le
    IsSolutionOn S₀ ∧ ∀ (m : ℕ) (s : ℝ), s ∈ Icc (-(θ / 2)) 0 →
      ∀ y ∈ riemannianBallOf (S.base.metric t) x (windowRadius C Q / 2),
        curvDerivNorm m (S₀.base.metric s) y ≤ selectedShiConstant C m

/-- The compact-stage selection produces one normalized solution for all
derivative orders and all marked neighbors in its terminal half-ball. -/
theorem select_regular_backward_window (hS : IsSolutionOn S) {eps C₁ C t₀ a : ℝ} (x₀ : M)
    (hC : 1 ≤ C) (hQ₀ : 0 < S.scalar t₀ x₀)
    (hreg : Icc (t₀ - 2 / S.scalar t₀ x₀) t₀ ⊆ D.regular)
    (hpin : ∀ s ∈ Icc (t₀ - 2 / S.scalar t₀ x₀) t₀, ∀ z : M,
      InFixedHamiltonIveyRegion (S.base.metric s) (a + s) z)
    (hage : ageThreshold 32 1 + 2 ≤ S.scalar t₀ x₀ * (a + t₀))
    (hfail : ¬Nonempty (CanonicalWitness S eps C₁ C x₀ t₀)) :
    ∃ (x : M) (t : ℝ), let Q := S.scalar t x
      ¬Nonempty (CanonicalWitness S eps C₁ C x t) ∧ S.scalar t₀ x₀ ≤ Q ∧ t ≤ t₀ ∧
      t₀ - 2 / S.scalar t₀ x₀ ≤ t - 2 / Q ∧ RegularBackwardWindow S x t C Q := by
  obtain ⟨x,t,hbad,hQ,ht,hstart,W⟩ := select_backward_window hS x₀ hC hQ₀ hreg hpin hage hfail
  have hQp := hQ₀.trans_le hQ
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hδ : comparisonTime C (S.scalar t x) ≤ 2 / S.scalar t x := by
    unfold comparisonTime
    apply (div_le_div_iff₀ (by positivity) hQp).2
    nlinarith [mul_le_mul_of_nonneg_right hC hQp.le]
  have hr := (Icc_subset_Icc (hstart.trans (sub_le_sub_left hδ t)) ht).trans hreg
  have hθ : 0 < normalizedDuration C := by unfold normalizedDuration; positivity
  exact ⟨x,t,hbad,hQ,ht,hstart,W,hQp,hθ,shi_on_selected_window hS hC hQp W hr⟩

end RicciFlow.Book.SmoothWindow

namespace RicciFlow.Book.SmoothWindow

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open GC.LongTime RicciFlow.Book.LatePinching
open scoped Manifold Topology ContDiff ENNReal

universe u
variable {P : OrientedThreeStage.{u}} {g₀ : P.Metric}
  {F : GC.Interface.RawSurgery P g₀} {δ : ℝ → ℝ}

/-- On an actual incoming stage of a finite surgery history, the smooth-stage
pinching hypothesis is supplied by the geometric surgery profile. The time
test checks the original observation interval directly against the two cuts
enclosing this stage. -/
theorem select_on_incoming_stage (Hp : AnalyticSurgeryProfile F δ) (n : ℕ)
    (i : Fin (F.tower.history n).eventCount) {eps C₁ C t₀ : ℝ}
    (x₀ : ((F.tower.history n).stage i.castSucc).Carrier) (hC : 1 ≤ C)
    (hQ₀ : 0 < ((F.tower.history n).toHistory.event i).incoming.flow.scalar t₀ x₀)
    (hregular : Icc (t₀ - 2 / ((F.tower.history n).toHistory.event i).incoming.flow.scalar t₀ x₀) t₀ ⊆
      Ioo ((F.tower.history n).time i.castSucc) ((F.tower.history n).time i.succ))
    (hage : ageThreshold 32 1 + 2 ≤
      ((F.tower.history n).toHistory.event i).incoming.flow.scalar t₀ x₀ * (Hp.pinchingShift + t₀))
    (hfail : ¬Nonempty (CanonicalWitness ((F.tower.history n).toHistory.event i).incoming.flow
      eps C₁ C x₀ t₀)) :
    let S := ((F.tower.history n).toHistory.event i).incoming.flow
    ∃ (x : ((F.tower.history n).stage i.castSucc).Carrier) (t : ℝ), let Q := S.scalar t x
      ¬Nonempty (CanonicalWitness S eps C₁ C x t) ∧ S.scalar t₀ x₀ ≤ Q ∧ t ≤ t₀ ∧
      t₀ - 2 / S.scalar t₀ x₀ ≤ t - 2 / Q ∧ RegularBackwardWindow S x t C Q := by
  let H := (F.tower.history n).toHistory
  let G := (H.event i).incoming
  apply select_regular_backward_window G.equation x₀ hC hQ₀ hregular _ hage hfail
  intro v hv z
  have h := hregular hv
  have hv0 : 0 ≤ v := (H.time_nonneg i.castSucc).trans h.1.le
  have hvN : v ≤ (n : ℝ) := h.2.le.trans ((H.time_le_horizon_at i.succ).trans_eq
    (F.tower.horizon_eq n))
  have active : (F.observation.history n).activeStage
      ⟨v,hv0,by rw [F.observation.horizon_eq]; exact hvN⟩ = i.castSucc := by
    apply H.activeStage_eq_of_maximal _ _ h.1.le
    intro k hk
    by_contra! hn
    have hl : i.succ ≤ k := by
      change i.val + 1 ≤ k.val
      change i.val < k.val at hn
      omega
    exact (not_le_of_gt h.2) ((H.time_strictMono.monotone hl).trans hk)
  have pin := Ch12.history_region_O3 Hp n v hv0 hvN i.castSucc active z
  simpa only [ObservedHistory.stageMetric_castSucc_apply] using pin

/-- The same result on the final smooth stage of any observed history.
Its left end is the last surgery time (or the initial time in an uncut
history) and its right end is the observation horizon. -/
theorem select_on_final_stage (Hp : AnalyticSurgeryProfile F δ) (n : ℕ)
    (hlast : (F.tower.history n).time (Fin.last (F.tower.history n).eventCount) <
      (F.tower.history n).horizon) {eps C₁ C t₀ : ℝ}
    (x₀ : ((F.tower.history n).stage (Fin.last (F.tower.history n).eventCount)).Carrier) (hC : 1 ≤ C)
    (hQ₀ : 0 < ((F.tower.history n).finalSlab hlast).flow.scalar t₀ x₀)
    (hregular : Icc (t₀ - 2 / ((F.tower.history n).finalSlab hlast).flow.scalar t₀ x₀) t₀ ⊆
      Ioo ((F.tower.history n).time (Fin.last (F.tower.history n).eventCount))
        (F.tower.history n).horizon)
    (hage : ageThreshold 32 1 + 2 ≤ ((F.tower.history n).finalSlab hlast).flow.scalar t₀ x₀ *
      (Hp.pinchingShift + t₀))
    (hfail : ¬Nonempty (CanonicalWitness ((F.tower.history n).finalSlab hlast).flow
      eps C₁ C x₀ t₀)) :
    let S := ((F.tower.history n).finalSlab hlast).flow
    ∃ (x : ((F.tower.history n).stage (Fin.last (F.tower.history n).eventCount)).Carrier)
      (t : ℝ), let Q := S.scalar t x
      ¬Nonempty (CanonicalWitness S eps C₁ C x t) ∧ S.scalar t₀ x₀ ≤ Q ∧ t ≤ t₀ ∧
      t₀ - 2 / S.scalar t₀ x₀ ≤ t - 2 / Q ∧ RegularBackwardWindow S x t C Q := by
  let H := (F.tower.history n).toHistory
  let G := (F.tower.history n).finalSlab hlast
  apply select_regular_backward_window G.equation x₀ hC hQ₀ hregular _ hage hfail
  intro v hv z
  have h := hregular hv
  let j := Fin.last H.eventCount
  have hv0 : 0 ≤ v := (H.time_nonneg j).trans h.1.le
  have hvN : v ≤ (n : ℝ) := h.2.le.trans_eq (F.tower.horizon_eq n)
  have active : (F.observation.history n).activeStage
      ⟨v,hv0,by rw [F.observation.horizon_eq]; exact hvN⟩ = j :=
    H.activeStage_eq_of_maximal _ _ h.1.le (fun k _ => Fin.le_last k)
  have pin := Ch12.history_region_O3 Hp n v hv0 hvN j active z
  change InFixedHamiltonIveyRegion (H.stageMetric (Fin.last H.eventCount) v)
    (Hp.pinchingShift + v) z at pin
  rw [ObservedHistory.stageMetric_last_of_lt (H := H) (h := hlast)] at pin
  exact pin

end RicciFlow.Book.SmoothWindow
