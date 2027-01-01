import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.InverseSqrtScalarDistance
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Curvature.RicciRestriction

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
