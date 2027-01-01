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
# Curvature on the first rescaled ball
In three dimensions, a lower curvature-operator bound and an upper scalar
bound control the full curvature tensor on the normalized slice.
-/

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace RicciFlow.Book.CanonicalRadius

/-- On the first normalized ball the scalar is at most 16 and every curvature
eigenvalue is at least −1/2. The largest is at most 9; consequently the norm of
the full four-tensor is at most 18√3 in these same units. -/
theorem norm_bound_on_normalized_seed {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] (g : SmoothRiemannianMetric ThreeModel M) (x : M)
    (hscalar : metricScalarAt g x ≤ 16)
    (hop : curvatureOperatorLowerBoundAt g x (metricAlgebraicCurvatureTensorAt g x) (1 / 2)) :
    Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤ 18 * Real.sqrt 3 := by
  let : IsManifold ThreeModel 1 M := IsManifold.of_le (n := ∞) (by decide)
  let S : SolutionOn (I := ThreeModel) (M := M) (RealTimeInterval.univ 0) := ⟨⟨fun _ => g⟩⟩
  obtain ⟨basis,horth⟩ := exists_orthonormalBasisAt g x
    (show Module.finrank ℝ ThreeSpace = 3 by simp)
  let A := metricAlgebraicCurvatureTensorAt g x
  let eigen := orderedSectionalCurvaturesAt x basis A
  have hmin : -(eigen 2) ≤ 1 / 2 :=
    (curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le g basis horth).mp hop
  have hanti : Antitone eigen := orderedSectionalCurvaturesAt_antitone x basis A
  have hlo (i : Fin 3) : -(1/2 : ℝ) ≤ eigen i := by
    have hle : i ≤ (2 : Fin 3) := by fin_cases i <;> decide
    linarith only [hmin, hanti hle]
  have hsum := scalar_eq_two_mul_sum_orderedSectionalCurvaturesAt S (t := 0) basis horth
  change metricScalarAt g x = 2 * ∑ i : Fin 3, eigen i at hsum
  rw [Fin.sum_univ_three] at hsum
  have hbounds (i : Fin 3) : |eigen i| ≤ 9 := by
    exact abs_le.mpr ⟨by linarith only [hlo i],
      by linarith only [hanti (Fin.zero_le i),hlo 1,hlo 2,hsum,hscalar]⟩
  have estimate := sqrt_normSq0S_le_of_abs_orderedSectionalCurvaturesAt_le
    g x basis horth A hbounds
  exact estimate.trans_eq (by ring)

end RicciFlow.Book.CanonicalRadius

namespace RicciFlow.Book.CanonicalWindow

open Set DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.LongTime RicciFlow.Book.LocalPointSelection RicciFlow.Book.CanonicalRadius
open RicciFlow.Book.LatePinching
open scoped Manifold ContDiff Topology ENNReal

universe u
variable {P : OrientedThreeStage.{u}} {g₀ : P.Metric}
variable {F : GC.Interface.RawSurgery P g₀} {δ : ℝ → ℝ} {a b : ℝ}
variable {c : ∀ s : Icc a b, (postStage F.observation s).Carrier}

/-- The selected point still fails its canonical test in the physical slice.
In the normalized metric the mark has scalar one and the full curvature tensor
is uniformly bounded on the explicit normalized ball. The starting weighted
height forces the pinching age needed for this estimate. -/
theorem select_with_normalized_curvature_ball (Hp : AnalyticSurgeryProfile F δ) (ha : 0 ≤ a)
    {D : ℝ} {z : Site F.observation c} (hztime : a < (z.time : ℝ)) (hzd : z.distance < D)
    (hQz : 0 < z.height) (hbad : ¬canonicalAt Hp z)
    (hstart : max 8 (2 * ageThreshold 16 1) ≤ z.height * reserve D z.distance z.time a) :
    ∃ (x : Site F.observation c) (hQ : 0 < x.height), z.height ≤ x.height ∧ ¬ canonicalAt Hp x ∧
      let G := scaleMetric x.height hQ (postMetric F.observation x.time)
      metricScalarAt G x.point = 1 ∧ ∀ y ∈ riemannianBallOf G x.point (1 / (2 * Hp.C2)),
        metricScalarAt G y ≤ 16 ∧ SectionalBoundedBelowAt G y (-(1/2)) ∧
          Real.sqrt (normSq0S G y 4 (metricRm04At G y)) ≤ 18 * Real.sqrt 3 := by
  obtain ⟨x,ht,_,hQ,hfail,hscore,_,hscalar⟩ := select_with_scalar_ball Hp ha hztime hzd hQz hbad
    ((le_max_left _ _).trans hstart)
  have hQpos : 0 < x.height := hQz.trans_le hQ
  have hsqrt := Real.sqrt_pos.mpr hQpos
  let g := postMetric F.observation x.time
  let G := scaleMetric x.height hQpos g
  refine ⟨x,hQpos,hQ,hfail,?_,?_⟩
  · rw [metricScalarAt_scaleMetric]
    exact inv_mul_cancel₀ hQpos.ne'
  · intro y hy
    have hC : 0 < Hp.C2 := zero_lt_one.trans_le Hp.C2_ge_one
    have hscale : 1 / (2 * Hp.C2) = Real.sqrt x.height * (1 / (2 * Hp.C2 * Real.sqrt x.height)) := by
      field_simp [hC.ne',hsqrt.ne']
    rw [hscale,riemannianBallOf_scaleMetric] at hy
    have hR : metricScalarAt G y ≤ 16 := by
      dsimp only [G]
      rw [metricScalarAt_scaleMetric]
      simpa only [div_eq_inv_mul] using (div_le_iff₀ hQpos).mpr (hscalar y hy)
    have hT : 0 ≤ (x.time : ℝ) := ha.trans ht.le
    have hstartAge := (le_max_right 8 (2 * ageThreshold 16 1)).trans hstart
    have hage : ageThreshold 16 1 ≤ x.height * (Hp.pinchingShift + x.time) := by
      have h1 : reserve D x.distance x.time a ≤ (x.time : ℝ) - a := min_le_right _ _
      have h2 : reserve D x.distance x.time a ≤ Hp.pinchingShift + x.time :=
        h1.trans (by linarith only [ha,Hp.pinchingShift_pos])
      have h3 := mul_le_mul_of_nonneg_left h2 hQpos.le
      linarith only [hstartAge,hscore,h3]
    obtain ⟨hop,hsec⟩ := scaled_operator_and_sectional_lower g y hQpos
      (show (0 : ℝ) ≤ 16 by norm_num) zero_lt_one hage (Hp.pinching x.time hT y) hR
    exact ⟨hR,hsec,norm_bound_on_normalized_seed G y hR hop⟩

end RicciFlow.Book.CanonicalWindow
