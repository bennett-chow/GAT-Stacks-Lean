import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.MicroGlueSliceTransfer
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.EnhancedProfileDefsC11E
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SeedsKL84Sub86DoublingFinal_O16
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.InverseSqrtScalarDistance
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Curvature.RicciRestriction
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyPinching
import DifferentialGeometry.Geometry.Curvature.OperatorScaling
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.RicciLowerBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RmNormFromEigenvalues
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Background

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
# Local spacetime point selection
Weight the height of a failed point by the smaller of its squared distance
to the radial boundary and its available past time. Only failed heights need
an upper bound. The time-dependent distance coordinate can come from different
metric spaces at different times.
-/

set_option autoImplicit false
noncomputable section

open Set

namespace RicciFlow.Book.LocalPointSelection

/-- Both entries have units of time under parabolic rescaling. -/
def reserve (D d s a : ℝ) : ℝ := min ((D - d)^2) (s - a)

/-- Select a failure with simultaneous spatial and backward-time room.
The coordinates d and s are independent numerical data here. Their geometric
instantiation uses the actual metric of the post-surgery slice at each time. -/
theorem select_failure {X : Type*} (d time Q : X → ℝ) (good : X → Prop)
    {a b D : ℝ} (hd : ∀ x, 0 ≤ d x)
    {z : X} (hza : a < time z) (hzb : time z ≤ b) (hzd : d z < D)
    (hQz : 0 < Q z) (hbad : ¬ good z)
    (hbounded : ∃ K, ∀ x, a < time x → time x ≤ b → d x < D → ¬ good x → Q x ≤ K) :
    ∃ x, a < time x ∧ time x ≤ b ∧ d x < D ∧ Q z ≤ Q x ∧ ¬ good x ∧
      Q z * reserve D (d z) (time z) a / 2 < Q x * reserve D (d x) (time x) a ∧
      ∀ y, time x - reserve D (d x) (time x) a / 4 ≤ time y →
        time y ≤ time x → d y ≤ d x + (D-d x)/4 → 4 * Q x ≤ Q y → good y := by
  classical
  let A := {x | a < time x ∧ time x ≤ b ∧ d x < D ∧ Q z ≤ Q x ∧ ¬ good x}
  let score (x : X) := Q x * reserve D (d x) (time x) a
  have hzA : z ∈ A := ⟨hza,hzb,hzd,le_rfl,hbad⟩
  obtain ⟨K,hK⟩ := hbounded
  have hK0 : 0 < K := hQz.trans_le (hK z hza hzb hzd hbad)
  have hbdd : BddAbove (score '' A) := by
    refine ⟨K*D^2,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨ha,hb,hxD,hQ,hfail⟩ := hx
    have hr : 0 < reserve D (d x) (time x) a :=
      lt_min (sq_pos_of_pos (sub_pos.mpr hxD)) (sub_pos.mpr ha)
    have hroom : reserve D (d x) (time x) a ≤ D^2 :=
      (min_le_left _ _).trans (pow_le_pow_left₀ (sub_nonneg.mpr hxD.le) (by linarith [hd x]) 2)
    exact mul_le_mul (hK x ha hb hxD hfail) hroom hr.le hK0.le
  let B := sSup (score '' A)
  have hzB : score z ≤ B := le_csSup hbdd ⟨z,hzA,rfl⟩
  have hz0 : 0 < score z :=
    mul_pos hQz (lt_min (sq_pos_of_pos (sub_pos.mpr hzd)) (sub_pos.mpr hza))
  have hB : 0 < B := hz0.trans_le hzB
  obtain ⟨v,hv,hbig⟩ := exists_lt_of_lt_csSup (show (score '' A).Nonempty from ⟨_,z,hzA,rfl⟩)
    (show B / 2 < B by linarith)
  obtain ⟨x,hxA,rfl⟩ := hv
  obtain ⟨ha,hb,hxD,hQ,hfail⟩ := hxA
  have hnear : score z / 2 < score x := by linarith only [hzB,hbig]
  refine ⟨x,ha,hb,hxD,hQ,hfail,hnear,?_⟩
  intro y hpast hearly hrad hhigh
  by_contra hfailY
  let w := reserve D (d x) (time x) a
  have hw : 0 < w := lt_min (sq_pos_of_pos (sub_pos.mpr hxD)) (sub_pos.mpr ha)
  have hwS : w ≤ (D-d x)^2 := min_le_left _ _
  have hwT : w ≤ time x-a := min_le_right _ _
  have hyT : 3*w/4 ≤ time y-a := by change time x - w/4 ≤ time y at hpast; linarith
  have hyR : 3*(D-d x)/4 ≤ D-d y := by linarith
  have hyR2 : (3*(D-d x)/4)^2 ≤ (D-d y)^2 := pow_le_pow_left₀ (by linarith) hyR 2
  have hreserveY : 9*w/16 ≤ reserve D (d y) (time y) a := by
    apply le_min
    · nlinarith only [hwS,hyR2]
    · linarith only [hyT,hw.le]
  have hQx : 0 < Q x := hQz.trans_le hQ
  have hyA : y ∈ A :=
    ⟨by linarith, hearly.trans hb, by linarith, by linarith, hfailY⟩
  have hscoreY : 4 * Q x * (9*w/16) ≤ score y :=
    mul_le_mul hhigh hreserveY (by positivity) (by linarith)
  have hbound : score y ≤ B := le_csSup hbdd ⟨y,hyA,rfl⟩
  change B / 2 < Q x * w at hbig
  nlinarith only [hscoreY,hbig,hbound,mul_pos hQx hw]

/-- Once the selected score exceeds four, a curvature-scale ball fits inside
the available quarter of the radial margin. -/
theorem seed_radius_fits {Q C m w : ℝ} (hQ : 0 < Q) (hC : 1 ≤ C) (hm : 0 < m)
    (hscore : 4 < Q * w) (hw : w ≤ m ^ 2) : 1 / (2 * C * Real.sqrt Q) < m / 4 := by
  have hbudget := hscore.trans_le (mul_le_mul_of_nonneg_left hw hQ.le)
  have hs : 2 < Real.sqrt Q * m := by
    by_contra! hn
    have hnonneg := mul_nonneg (Real.sqrt_nonneg Q) hm.le
    have hsquare := pow_le_pow_left₀ hnonneg hn 2
    rw [mul_pow,Real.sq_sqrt hQ.le] at hsquare
    linarith
  have hCmul := mul_le_mul_of_nonneg_right hC (mul_nonneg (Real.sqrt_nonneg Q) hm.le)
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  rw [div_lt_iff₀ (mul_pos (mul_pos (by norm_num) hCpos) (Real.sqrt_pos.mpr hQ))]
  nlinarith

end RicciFlow.Book.LocalPointSelection

namespace RicciFlow.Book.CanonicalWindow

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.LongTime RicciFlow.Book.LocalPointSelection RicciFlow.Book.CanonicalRadius
open scoped Manifold ContDiff Topology ENNReal

universe u
variable {P : OrientedThreeStage.{u}} {g₀ : P.Metric}

/-- One point on an actual forward slice. Its distance is measured to that
slice's mark. The finite-distance condition selects the mark's component. -/
structure Site (O : ObservationTower P g₀) {a b : ℝ}
    (p : ∀ s : Icc a b, (postStage O s).Carrier) where
  time : Icc a b
  point : (postStage O time).Carrier
  finite : riemannianEDistOf (postMetric O time) (p time) point ≠ ⊤

variable {O : ObservationTower P g₀} {a b : ℝ}
variable {p : ∀ s : Icc a b, (postStage O s).Carrier}

/-- Ambient distance in the current forward metric to the mark of this slice. -/
def Site.distance (z : Site O p) : ℝ :=
  (riemannianEDistOf (postMetric O z.time) (p z.time) z.point).toReal

/-- Physical scalar curvature on the forward slice at the selected time. -/
def Site.height (z : Site O p) : ℝ := metricScalarAt (postMetric O z.time) z.point

variable {F : GC.Interface.RawSurgery P g₀} {δ : ℝ → ℝ}
variable {c : ∀ s : Icc a b, (postStage F.observation s).Carrier}

/-- The spatial canonical witness of the surgery profile, with its cap data. -/
def canonicalAt (Hp : AnalyticSurgeryProfile F δ) (z : Site F.observation c) : Prop :=
  ∃ W : SpatialCanonicalWitness (postMetric F.observation z.time) Hp.epsilon Hp.C1 Hp.C2 z.point,
    W.capTubeHasNeckChart Hp.epsilon

/-- Bad scalar curvatures are bounded even if no bound on the whole spacetime
slab is available: the nonincreasing canonical radius controls every failure. -/
theorem height_bound_of_failure (Hp : AnalyticSurgeryProfile F δ) (ha : 0 ≤ a)
    {z : Site F.observation c} (hbad : ¬canonicalAt Hp z) :
    z.height ≤ (Hp.parameters.neckRadius b ^ 2)⁻¹ := by
  have ht : 0 ≤ (z.time : ℝ) := ha.trans z.time.property.1
  have hr : 0 < Hp.parameters.neckRadius b :=
    Hp.parameters.neckRadius_pos b (ht.trans z.time.property.2)
  have hmono := Hp.radius_antitone ht (ht.trans z.time.property.2) z.time.property.2
  have hbound : z.height ≤ (Hp.parameters.neckRadius z.time ^ 2)⁻¹ :=
    le_of_not_gt (fun h => hbad (Hp.canonical z.time ht z.point h))
  exact hbound.trans (inv_anti₀ (sq_pos_of_pos hr) (pow_le_pow_left₀ hr.le hmono 2))

/-- Select a bad spatial canonical point in a genuine surgery observation
window. At all returned times use the then-current ambient distance to c. -/
theorem select_on_surgery_window (Hp : AnalyticSurgeryProfile F δ) (ha : 0 ≤ a)
    {D : ℝ} {z : Site F.observation c} (hztime : a < (z.time : ℝ)) (hzd : z.distance < D)
    (hQz : 0 < z.height) (hbad : ¬canonicalAt Hp z) :
    ∃ x : Site F.observation c, a < (x.time : ℝ) ∧ x.distance < D ∧ z.height ≤ x.height ∧
      ¬ canonicalAt Hp x ∧
      z.height * reserve D z.distance z.time a / 2 < x.height * reserve D x.distance x.time a ∧
      ∀ y : Site F.observation c, (x.time : ℝ) - reserve D x.distance x.time a / 4 ≤ y.time →
        y.time ≤ x.time → y.distance ≤ x.distance + (D-x.distance)/4 →
        4 * x.height ≤ y.height → canonicalAt Hp y := by
  obtain ⟨x,hx,_,hr,hQ,hxBad,hscore,hroom⟩ :=
    select_failure Site.distance (fun w : Site F.observation c => (w.time : ℝ)) Site.height
      (canonicalAt Hp) (a := a) (b := b) (D := D) (fun _ => ENNReal.toReal_nonneg)
      hztime z.time.property.2 hzd hQz hbad
      ⟨_, fun _ _ _ _ fail => height_bound_of_failure Hp ha fail⟩
  exact ⟨x,hx,hr,hQ,hxBad,hscore,hroom⟩

/-- With eight units of weighted height to start, the selected bad point
controls a physical ball of radius 1/(2 C₂ √Q), measured in its own stage.
This is the initial spatial estimate needed before extending to larger balls. -/
theorem select_with_scalar_ball (Hp : AnalyticSurgeryProfile F δ) (ha : 0 ≤ a)
    {D : ℝ} {z : Site F.observation c} (hztime : a < (z.time : ℝ)) (hzd : z.distance < D)
    (hQz : 0 < z.height) (hbad : ¬canonicalAt Hp z)
    (hstart : 8 ≤ z.height * reserve D z.distance z.time a) :
    ∃ x : Site F.observation c, a < (x.time : ℝ) ∧ x.distance < D ∧ z.height ≤ x.height ∧
      ¬ canonicalAt Hp x ∧
      z.height * reserve D z.distance z.time a / 2 < x.height * reserve D x.distance x.time a ∧
      (∀ y : Site F.observation c, (x.time : ℝ) - reserve D x.distance x.time a / 4 ≤ y.time →
        y.time ≤ x.time → y.distance ≤ x.distance + (D-x.distance)/4 →
        4 * x.height ≤ y.height → canonicalAt Hp y) ∧
      ∀ y ∈ riemannianBallOf (postMetric F.observation x.time) x.point
        (1/(2*Hp.C2*Real.sqrt x.height)),
        metricScalarAt (postMetric F.observation x.time) y ≤ 16*x.height := by
  obtain ⟨x,ht,hd,hQ,hfail,hscore,hgood⟩ := select_on_surgery_window Hp ha hztime hzd hQz hbad
  refine ⟨x,ht,hd,hQ,hfail,hscore,hgood,?_⟩
  let g := postMetric F.observation x.time
  let Q := x.height
  have hQpos : 0 < Q := hQz.trans_le hQ
  have hC : 0 < Hp.C2 := lt_of_lt_of_le zero_lt_one Hp.C2_ge_one
  let r := 1/(2*Hp.C2*Real.sqrt Q)
  have hr : 0 < r := one_div_pos.mpr (mul_pos (mul_pos (by norm_num) hC) (Real.sqrt_pos.mpr hQpos))
  have hw : 0 < reserve D x.distance x.time a :=
    lt_min (sq_pos_of_pos (sub_pos.mpr hd)) (sub_pos.mpr ht)
  have hscore' : 4 < Q * reserve D x.distance x.time a := by
    exact (show (4 : ℝ) ≤ z.height * reserve D z.distance z.time a / 2 by linarith only [hstart]).trans_lt hscore
  have hrfit : r < (D-x.distance)/4 :=
    seed_radius_fits hQpos Hp.C2_ge_one (sub_pos.mpr hd) hscore' (min_le_left _ _)
  apply seed_ball_of_local_canonical g x.point hC hQpos
  intro y hy hhigh
  have hxy : riemannianEDistOf g x.point y < ENNReal.ofReal r := hy
  have hyfin : riemannianEDistOf g x.point y ≠ ⊤ := ne_top_of_lt hxy
  have hyc : riemannianEDistOf g (c x.time) y ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨x.finite,hyfin⟩)
      (riemannianEDistOf_triangle g (c x.time) x.point y)
  let w : Site F.observation c := ⟨x.time,y,hyc⟩
  have hyn : (riemannianEDistOf g x.point y).toReal < r := by
    rw [← ENNReal.toReal_ofReal hr.le]
    exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hxy
  have hdist : w.distance ≤ x.distance + (D-x.distance)/4 := by
    have htri := riemannianEDistOf_toReal_triangle g (c x.time) x.point y x.finite hyfin
    exact htri.trans (add_le_add le_rfl (hyn.trans hrfit).le)
  have witness := hgood w (by change (x.time : ℝ) - _ / 4 ≤ x.time; linarith) le_rfl hdist hhigh.le
  obtain ⟨W,_⟩ := witness
  exact ⟨W⟩

end RicciFlow.Book.CanonicalWindow

/-!
# Backward scalar comparison above a curvature threshold
A Ricci-flow worldline carries a quadratic time-derivative estimate at high
scalar curvature. The following first-return argument does not need a derivative
bound at lower curvature. It also records the sharp comparison envelope.
This standalone download instantiates it on the incoming and final slabs of the
geometrization paper dependency, qinz1yang/differential-geometry at
bafefb7ce5ce7e40417641d67e6e95727b7bba1f (Lean 4.35.0-rc3).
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
      DifferentiableAt ℝ f t ∧ |deriv f t| ≤ C * (f t)^2) :
    M⁻¹ - (f s)⁻¹ ≤ C * (b - s) := by
  have hsb : Icc s b ⊆ Icc a b := Icc_subset_Icc hs.1 le_rfl
  let low := Icc s b ∩ f ⁻¹' Iic M
  have hcompact : IsCompact low :=
    (hcont.mono hsb).lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc M
  obtain ⟨u, hu⟩ := hcompact.exists_isLeast (show low.Nonempty from ⟨b, ⟨⟨hs.2, le_rfl⟩, hterminal⟩⟩)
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
      DifferentiableAt ℝ f t ∧ |deriv f t| ≤ C * (f t)^2)
    (hwindow : 0 < 1 - C*M*(b-s)) :
    f s ≤ M / (1 - C*M*(b-s)) := by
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
      DifferentiableAt ℝ f t ∧ |deriv f t| ≤ C * (f t)^2)
    (hwindow : C*M*(b-s) ≤ 1/2) : f s ≤ 2*M := by
  have hpos : 0 < 1-C*M*(b-s) := by linarith
  refine (backward_envelope hM hC hs hcont hterminal hhigh hpos).trans ?_
  rw [div_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_right hwindow hM.le]

end RicciFlow.Book.ScalarBarrier

namespace RicciFlow.Book.ScalarBarrier

open Set DifferentialGeometry DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.LongTime
open scoped NNReal

universe u

private theorem envelope_of_canonical_time_bound {f θ : ℝ → ℝ} {a b s M : ℝ} {C : ℝ≥0}
    (hM : 0 < M) (hs : s ∈ Icc a b)
    (hdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (hcut : ∀ t ∈ Ioo a b, θ t ≤ M)
    (hcanon : ∀ t ∈ Ioo a b, θ t < f t → |derivWithin f (Iic t) t| ≤ C * (f t)^2)
    (hterminal : f b ≤ M) (hwindow : 0 < 1-(C:ℝ)*M*(b-s)) :
    f s ≤ M/(1-(C:ℝ)*M*(b-s)) := by
  refine backward_envelope hM C.coe_nonneg hs
    (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt) hterminal ?_ hwindow
  intro t ht hhigh
  have hd := hdiff t ⟨ht.1.le, ht.2.le⟩
  have h := hcanon t ht ((hcut t ht).trans_lt hhigh)
  rw [hd.derivWithin (uniqueDiffWithinAt_Iic t)] at h
  exact ⟨hd, h⟩

/-- On the incoming smooth slab of an actual event, the enhanced flow supplies
the high-curvature bound. An upper bound for the canonical-neighborhood
threshold and the terminal scalar value suffice for the sharp backward envelope. -/
theorem incoming_worldline_envelope {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ} (E : Ch11.EnhancedSurgeryProfile_C11E F δ)
    (n : ℕ) (i : Fin (F.tower.history n).eventCount)
    (y : ((F.tower.history n).stage i.castSucc).Carrier)
    {a b s M : ℝ} (hM : 0 < M) (hs : s ∈ Icc a b)
    (hslab : Icc a b ⊆ Ioo ((F.tower.history n).time i.castSucc) ((F.tower.history n).time i.succ))
    (hcan : ∀ t ∈ Ioo a b, (E.toAnalyticSurgeryProfile.parameters.neckRadius t^2)⁻¹ ≤ M)
    (hterminal : ((F.tower.history n).toHistory.event i).incoming.flow.scalar b y ≤ M)
    (hwindow : 0 < 1-(E.Ctime:ℝ)*M*(b-s)) :
    ((F.tower.history n).toHistory.event i).incoming.flow.scalar s y ≤
      M/(1-(E.Ctime:ℝ)*M*(b-s)) := by
  let G := ((F.tower.history n).toHistory.event i).incoming
  exact envelope_of_canonical_time_bound (f := fun t => G.flow.scalar t y) hM hs
    (fun t ht => (G.hasDerivAt_scalar_scalarEvolutionRate (hslab ht) y).differentiableAt) hcan
    (fun t ht => E.time_derivative.1 n i y t (hslab ⟨ht.1.le, ht.2.le⟩)) hterminal hwindow

/-- The same conclusion on a final smooth slab of any retained finite history.
There is no assumption on the scalar derivative at or below M. -/
theorem final_worldline_envelope {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ} (E : Ch11.EnhancedSurgeryProfile_C11E F δ)
    (n : ℕ) (hlast : (F.tower.history n).time (Fin.last (F.tower.history n).eventCount) <
      (F.tower.history n).horizon)
    (y : ((F.tower.history n).stage (Fin.last (F.tower.history n).eventCount)).Carrier)
    {a b s M : ℝ} (hM : 0 < M) (hs : s ∈ Icc a b)
    (hslab : Icc a b ⊆ Ioo ((F.tower.history n).time (Fin.last (F.tower.history n).eventCount))
      (F.tower.history n).horizon)
    (hcan : ∀ t ∈ Ioo a b, (E.toAnalyticSurgeryProfile.parameters.neckRadius t^2)⁻¹ ≤ M)
    (hterminal : ((F.tower.history n).finalSlab hlast).flow.scalar b y ≤ M)
    (hwindow : 0 < 1-(E.Ctime:ℝ)*M*(b-s)) :
    ((F.tower.history n).finalSlab hlast).flow.scalar s y ≤
      M/(1-(E.Ctime:ℝ)*M*(b-s)) := by
  let G := (F.tower.history n).finalSlab hlast
  exact envelope_of_canonical_time_bound (f := fun t => G.flow.scalar t y) hM hs
    (fun t ht => DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.differentiableAt_scalar_time
      G.equation (hslab ht) y) hcan
    (fun t ht => E.time_derivative.2 n hlast y t (hslab ⟨ht.1.le, ht.2.le⟩)) hterminal hwindow

end RicciFlow.Book.ScalarBarrier

namespace RicciFlow.Book.CanonicalWindow

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.LongTime RicciFlow.Book.ScalarBarrier RicciFlow.Book.LocalPointSelection
open scoped Manifold Topology ContDiff ENNReal

universe u
variable {P : OrientedThreeStage.{u}} {g₀ : P.Metric} {F : GC.Interface.RawSurgery P g₀}
  {δ : ℝ → ℝ} {a b : ℝ} {c : ∀ s : Icc a b, (postStage F.observation s).Carrier}

/-- Keep the larger of the terminal seed bound and the canonical time-derivative threshold. -/
def materialCeiling (Hp : AnalyticSurgeryProfile F δ) (Q t : ℝ) : ℝ :=
  max (16 * Q) (Hp.parameters.neckRadius t ^ 2)⁻¹

private theorem threshold_le_ceiling (Hp : AnalyticSurgeryProfile F δ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (Q : ℝ) :
    (Hp.parameters.neckRadius s ^ 2)⁻¹ ≤ materialCeiling Hp Q t := by
  have ht := hs.trans hst
  have hmono := Hp.radius_antitone hs ht hst
  have hr := Hp.parameters.neckRadius_pos t ht
  exact (inv_anti₀ (sq_pos_of_pos hr) (pow_le_pow_left₀ hr.le hmono 2)).trans (le_max_right _ _)

/-- Transport the actual point, metric, and its scalar estimate as a single
statement between two presentations of the same surgery slice. -/
private theorem seed_in_presentation {P₁ P₂ : OrientedThreeStage.{u}} {g : P₁.Metric}
    {h : P₂.Metric} (stage : P₁ = P₂) (met : HEq g h) (x : P₁.Carrier) {r U : ℝ}
    (seed : ∀ y ∈ riemannianBallOf g x r, metricScalarAt g y ≤ U) :
    ∃ p : P₂.Carrier, HEq p x ∧ ∀ y ∈ riemannianBallOf h p r, metricScalarAt h y ≤ U := by
  cases stage
  cases met
  exact ⟨x,HEq.rfl,seed⟩

private theorem doubled_of_envelope {f M d : ℝ} (hM : 0 < M) (hd : d ≤ 1/2)
    (h : f ≤ M / (1-d)) : f ≤ 2*M := by
  refine h.trans ((div_le_iff₀ (by linarith : 0 < 1-d)).mpr ?_)
  nlinarith [mul_le_mul_of_nonneg_left hd hM.le]

/-- Earlier times of an incoming smooth stage use the same point and terminal
material ball. The condition on s includes the endpoint of the doubling
estimate and stops at the previous cut. -/
def IncomingMaterialBound (E : Ch11.EnhancedSurgeryProfile_C11E F δ) (z : Site F.observation c) :
    Prop :=
  ∀ (n : ℕ) (i : Fin (F.tower.history n).eventCount),
    (z.time : ℝ) ∈ Ioo ((F.tower.history n).time i.castSucc) ((F.tower.history n).time i.succ) →
    let G := ((F.tower.history n).toHistory.event i).incoming
    let M := materialCeiling E.toAnalyticSurgeryProfile z.height z.time
    ∃ p : ((F.tower.history n).stage i.castSucc).Carrier, HEq p z.point ∧
      ∀ y ∈ riemannianBallOf (G.flow.base.metric z.time) p (1/(2*E.toAnalyticSurgeryProfile.C2*Real.sqrt z.height)),
        ∀ s ∈ Ioc ((F.tower.history n).time i.castSucc) (z.time : ℝ),
          (E.Ctime : ℝ)*M*((z.time : ℝ)-s) ≤ 1/2 → G.flow.scalar s y ≤ 2*M

/-- The same material conclusion when the selected time lies in the interior
of the final stage of the observed history. -/
def FinalMaterialBound (E : Ch11.EnhancedSurgeryProfile_C11E F δ) (z : Site F.observation c) :
    Prop :=
  ∀ (n : ℕ) (hlast : (F.tower.history n).time (Fin.last (F.tower.history n).eventCount) <
      (F.tower.history n).horizon),
    (z.time : ℝ) ∈ Ioo ((F.tower.history n).time (Fin.last (F.tower.history n).eventCount))
      (F.tower.history n).horizon →
    let G := (F.tower.history n).finalSlab hlast
    let M := materialCeiling E.toAnalyticSurgeryProfile z.height z.time
    ∃ p : ((F.tower.history n).stage (Fin.last (F.tower.history n).eventCount)).Carrier,
      HEq p z.point ∧
      ∀ y ∈ riemannianBallOf (G.flow.base.metric z.time) p (1/(2*E.toAnalyticSurgeryProfile.C2*Real.sqrt z.height)),
        ∀ s ∈ Ioc ((F.tower.history n).time (Fin.last (F.tower.history n).eventCount)) (z.time : ℝ),
          (E.Ctime : ℝ)*M*((z.time : ℝ)-s) ≤ 1/2 → G.flow.scalar s y ≤ 2*M

/-- A scalar seed on the terminal ball extends backward in the actual
incoming presentation. Neither the terminal mark nor any of its material
neighbors is reselected. -/
theorem incoming_material_bound_for_site (E : Ch11.EnhancedSurgeryProfile_C11E F δ)
    (z : Site F.observation c) (hQ : 0 < z.height)
    (seed : ∀ y ∈ riemannianBallOf (postMetric F.observation z.time) z.point
      (1/(2*E.toAnalyticSurgeryProfile.C2*Real.sqrt z.height)), metricScalarAt (postMetric F.observation z.time) y ≤ 16*z.height) :
    IncomingMaterialBound E z := by
  intro n i ht
  let H := (F.tower.history n).toHistory
  let G := (H.event i).incoming
  let t : ℝ := z.time
  let M := materialCeiling E.toAnalyticSurgeryProfile z.height t
  have hM : 0 < M := (show 0 < 16*z.height by positivity).trans_le (le_max_left _ _)
  have ht0 : 0 ≤ t := (H.time_nonneg i.castSucc).trans ht.1.le
  have htN : t ≤ (n:ℝ) := ht.2.le.trans ((H.time_le_horizon_at i.succ).trans_eq
    (F.tower.horizon_eq n))
  have active : (F.observation.history n).activeStage
      ⟨t,ht0,by rw [F.observation.horizon_eq]; exact htN⟩ = i.castSucc := by
    apply H.activeStage_eq_of_maximal _ _ ht.1.le
    intro k hk
    by_contra! hn
    have hl : i.succ ≤ k := by
      change i.val + 1 ≤ k.val
      change i.val < k.val at hn
      omega
    exact (not_le_of_gt ht.2) ((H.time_strictMono.monotone hl).trans hk)
  obtain ⟨hstage,hmetric⟩ := Ch12.postData_eq_history_O3 F.observation n t ht0 htN i.castSucc active
  have hm : HEq (postMetric F.observation t) (G.flow.base.metric t) := by
    change HEq _ (H.stageMetric i.castSucc t) at hmetric
    rw [ObservedHistory.stageMetric_castSucc_apply] at hmetric
    exact hmetric
  obtain ⟨p,hp,hseed⟩ := seed_in_presentation hstage hm z.point seed
  refine ⟨p,hp,?_⟩
  intro y hy s hs htime
  have inside : Icc s t ⊆ Ioo (H.time i.castSucc) (H.time i.succ) := fun v hv =>
    ⟨hs.1.trans_le hv.1,hv.2.trans_lt ht.2⟩
  apply doubled_of_envelope hM htime
  exact incoming_worldline_envelope E n i y hM ⟨le_rfl,hs.2⟩ inside
    (fun v hv => threshold_le_ceiling E.toAnalyticSurgeryProfile
      ((H.time_nonneg i.castSucc).trans (hs.1.trans hv.1).le) hv.2.le z.height)
    ((hseed y hy).trans (le_max_left _ _)) (by linarith only [htime])

/-- A scalar seed on the terminal ball extends backward in the actual final
presentation, including an observed history with zero cuts. -/
theorem final_material_bound_for_site (E : Ch11.EnhancedSurgeryProfile_C11E F δ)
    (z : Site F.observation c) (hQ : 0 < z.height)
    (seed : ∀ y ∈ riemannianBallOf (postMetric F.observation z.time) z.point
      (1/(2*E.toAnalyticSurgeryProfile.C2*Real.sqrt z.height)), metricScalarAt (postMetric F.observation z.time) y ≤ 16*z.height) :
    FinalMaterialBound E z := by
  intro n hlast ht
  let H := (F.tower.history n).toHistory
  let j := Fin.last H.eventCount
  let G := (F.tower.history n).finalSlab hlast
  let t : ℝ := z.time
  let M := materialCeiling E.toAnalyticSurgeryProfile z.height t
  have hM : 0 < M := (show 0 < 16*z.height by positivity).trans_le (le_max_left _ _)
  have ht0 : 0 ≤ t := (H.time_nonneg j).trans ht.1.le
  have htN : t ≤ (n:ℝ) := ht.2.le.trans_eq (F.tower.horizon_eq n)
  have active : (F.observation.history n).activeStage
      ⟨t,ht0,by rw [F.observation.horizon_eq]; exact htN⟩ = j :=
    H.activeStage_eq_of_maximal _ _ ht.1.le (fun k _ => Fin.le_last k)
  obtain ⟨hstage,hmetric⟩ := Ch12.postData_eq_history_O3 F.observation n t ht0 htN j active
  have hm : HEq (postMetric F.observation t) (G.flow.base.metric t) := by
    change HEq _ (H.stageMetric (Fin.last H.eventCount) t) at hmetric
    rw [ObservedHistory.stageMetric_last_of_lt (H := H) (h := hlast)] at hmetric
    exact hmetric
  obtain ⟨p,hp,hseed⟩ := seed_in_presentation hstage hm z.point seed
  refine ⟨p,hp,?_⟩
  intro y hy s hs htime
  have inside : Icc s t ⊆ Ioo (H.time j) H.horizon := fun v hv =>
    ⟨hs.1.trans_le hv.1,hv.2.trans_lt ht.2⟩
  apply doubled_of_envelope hM htime
  exact final_worldline_envelope E n hlast y hM ⟨le_rfl,hs.2⟩ inside
    (fun v hv => threshold_le_ceiling E.toAnalyticSurgeryProfile
      ((H.time_nonneg j).trans (hs.1.trans hv.1).le) hv.2.le z.height)
    ((hseed y hy).trans (le_max_left _ _)) (by linarith only [htime])

/-- The same weighted, spatially selected failure as the first-ball theorem
has its backward material estimate on every smooth stage that presents it. -/
theorem weighted_selection_with_material_history (E : Ch11.EnhancedSurgeryProfile_C11E F δ)
    (ha : 0 ≤ a) {D : ℝ} {z : Site F.observation c}
    (hztime : a < (z.time : ℝ)) (hzd : z.distance < D)
    (hQz : 0 < z.height) (hbad : ¬canonicalAt E.toAnalyticSurgeryProfile z)
    (hstart : 8 ≤ z.height * reserve D z.distance z.time a) :
    ∃ x : Site F.observation c, a < (x.time : ℝ) ∧ x.distance < D ∧ z.height ≤ x.height ∧
      ¬canonicalAt E.toAnalyticSurgeryProfile x ∧
      z.height * reserve D z.distance z.time a / 2 < x.height * reserve D x.distance x.time a ∧
      (∀ y ∈ riemannianBallOf (postMetric F.observation x.time) x.point
        (1/(2*E.toAnalyticSurgeryProfile.C2*Real.sqrt x.height)), metricScalarAt (postMetric F.observation x.time) y ≤ 16*x.height) ∧
      IncomingMaterialBound E x ∧ FinalMaterialBound E x := by
  obtain ⟨x,ht,hd,hQ,hbad,hscore,_,hseed⟩ := select_with_scalar_ball E.toAnalyticSurgeryProfile
    ha hztime hzd hQz hbad hstart
  exact ⟨x,ht,hd,hQ,hbad,hscore,hseed,
    incoming_material_bound_for_site E x (hQz.trans_le hQ) hseed,
    final_material_bound_for_site E x (hQz.trans_le hQ) hseed⟩

end RicciFlow.Book.CanonicalWindow
