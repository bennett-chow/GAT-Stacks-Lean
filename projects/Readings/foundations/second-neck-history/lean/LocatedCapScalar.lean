import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.LocalInverseCapture
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scalar
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCap
/-
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SliceKernelInputs_S53
import DifferentialGeometry.Geometry.Curvature.RicciRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.InverseSqrtScalarDistance
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalBackwardFlow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapScalar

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
# Crossing every recent cutoff or finding the cap where a trace starts

The history may contain many surgeries in the test interval. The stage index
at its bottom is chosen from the actual finite record. A single material
spacetime patch represents the original terminal open set in the survivor case.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace RicciFlow.Book.NeckTrace

universe u
variable (H : ObservedHistory.{u}) (last : Fin (H.eventCount + 1)) {T : ℝ}
  (G : (H.stage last).IncomingSlab (H.time last) T) (L : G.TerminalLimitMetric)

/-- A time fraction shared by every terminal height of one trajectory estimate. -/
def theta (C : ℝ≥0) : ℝ := 1 / (8 * (1 + C))

/-- Choose the bottom stage so that a cutoff exactly at the bottom is
represented by its forward metric. Only strict later events must be crossed. -/
theorem stage_at_bottom {c : ℝ} (hc : 0 ≤ c) :
    ∃ first : Fin (H.eventCount + 1), first ≤ last ∧ H.time first ≤ c ∧
      ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → c < H.time j.succ := by
  by_cases hlast : H.time last ≤ c
  · refine ⟨last, le_rfl, hlast, ?_⟩
    intro j before after
    exact False.elim ((not_lt_of_ge after) (before.trans_lt j.castSucc_lt_succ))
  · have late := lt_of_not_ge hlast
    let t : Icc (0 : ℝ) H.horizon := ⟨c, hc, late.le.trans (H.time_le_horizon_at last)⟩
    refine ⟨H.activeStage t,
      H.time_strictMono.le_iff_le.mp ((H.activeStage_time_le t).trans late.le),
      H.activeStage_time_le t, ?_⟩
    intro j before _
    by_contra! earlier
    exact (not_lt_of_ge (H.le_activeStage t j.succ earlier)) (before.trans_lt j.castSucc_lt_succ)

/-- The time and reciprocal-curvature budgets at terminal scalar scale 3P. -/
theorem window_budget (C : ℝ≥0) {P : ℝ} (hP : 0 < P) :
    0 < theta C ∧ theta C ≤ 1 / 4 ∧ 6 * C * theta C ≤ 1 ∧
      6 * C * (T - (T - theta C / (3 * P))) * (3 * P) ≤ 1 := by
  have den : 0 < 8 * (1 + (C : ℝ)) := by positivity
  have pos : 0 < theta C := one_div_pos.mpr den
  have small : theta C ≤ 1 / 4 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [C.coe_nonneg])
  have used : 6 * C * theta C ≤ 1 := by
    rw [theta, ← mul_div_assoc, mul_one, div_le_iff₀ den, one_mul]
    linarith [C.coe_nonneg]
  refine ⟨pos, small, used, ?_⟩
  have eq : 6 * C * (T - (T - theta C / (3 * P))) * (3 * P) = 6 * C * theta C := by
    field_simp [hP.ne']
    ring
  rwa [eq]

/-- The same open footprint has a Ricci flow on the entire closed test window.
The restriction identities identify its metric with each actual surgical stage. -/
def MaterialPatch (first : Fin (H.eventCount + 1)) (rise : first ≤ last)
    (K : Set G.terminalRegularOpen) (c P : ℝ) (phi : ℝ → ℝ) : Prop :=
  let f := H.backwardSurvivorIncomingFootprintMap first last rise G K
  (∀ x ∈ K, Nonempty (BackwardPointTrace H first last rise x.val)) ∧
  range f = K ∧ Function.Injective f ∧ ∃ (flow : ℝ → SmoothRiemannianMetric ThreeModel
      (H.backwardSurvivorIncomingFootprint first last rise G K)) (hc : c ≤ T),
    (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        flow v = ((H.backwardSurvivorSlabMetric first last rise j hf hl v).restrictOpen
          (H.backwardSurvivorIncomingDomain first last rise G)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last rise G K)) ∧
    (∀ v ∈ Icc (H.time last) T,
      flow v = (H.backwardSurvivorIncomingMetric first last rise G L v).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last rise G K)) ∧
    flow T = localPullMetric L.metric f
      (H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first last rise G K) ∧
    IsSolutionOn ({ base := { metric := flow } } : SolutionOn (I := ThreeModel)
      (M := H.backwardSurvivorIncomingFootprint first last rise G K)
      (RealTimeInterval.closed c T hc)) ∧
    ∀ v ∈ Icc c T, ∀ y, normSq0S (flow v) y 4 (metricRm04At (flow v) y) ≤
      (4 * Real.sqrt 3 * (3 * P + phi (12 * P) + phi 0)) ^ 2

/-- A failed trace has its actual terminal point, cutoff event, partial
backward trace and born cap point. The upper bounds refer to that cap. -/
def RecentCap (first : Fin (H.eventCount + 1)) (rise : first ≤ last)
    (K : Set G.terminalRegularOpen) (c P : ℝ) (C : ℝ≥0) (p : CutoffParameters)
    (records : ∀ j : Fin H.eventCount, c < H.time j.succ →
      GeometricCutoffRecord H j p) : Prop :=
  ∃ x ∈ K, ¬ Nonempty (BackwardPointTrace H first last rise x.val) ∧
    ∃ (j : Fin H.eventCount), ∃ hc : c < H.time j.succ, first ≤ j.castSucc ∧
      ∃ hl : j.succ ≤ last, ∃ path : BackwardPointTrace H j.succ last hl x.val,
      ∃ b : (H.event j).RetainedBoundaryIndex, ∃ v : ThreeBall,
        let S := (records j hc).static b
        let born := path.point j.succ le_rfl hl
        (H.event j).transition.trace.presentation
          ((H.event j).transition.trace.capping.cap b.val v) =
          Sum.inl born ∧ born = S.inclusion (S.witness.cap v) ∧
        metricScalarAt (H.event j).outputMetric born < 6 * P ∧ S.neck.scale < 12 * P ∧
        0 < S.neck.scale * (T - H.time j.succ) ∧
        S.neck.scale * (T - H.time j.succ) < 4 * theta C

/-- Fix the bottom and retain which recent records are used on the exceptional branch. -/
def WindowAlternative (K : Set G.terminalRegularOpen) (P : ℝ) (C : ℝ≥0) (phi : ℝ → ℝ)
    (p : CutoffParameters) (records : ∀ j : Fin H.eventCount,
      T - theta C / (3 * P) < H.time j.succ → GeometricCutoffRecord H j p) : Prop :=
  let c := T - theta C / (3 * P)
  ∃ first : Fin (H.eventCount + 1), ∃ rise : first ≤ last, H.time first ≤ c ∧
    (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → c < H.time j.succ) ∧
    (MaterialPatch H last G L first rise K c P phi ∨
      RecentCap H last G first rise K c P C p records)

/-- For a family of sufficiently accurate canonical cap records, the alternative
is geometric. At a first failed crossing the scalar bound follows the trace,
and converts the positive scalar of the newly inserted cap to a bound on its
surgical scale. In the other case all the traces supply one material flow. -/
theorem material_flow_or_cap (D : ℝ) (hD : StandardCap.transitionEnd < D) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (H : ObservedHistory.{u}) (last : Fin (H.eventCount + 1)) {T : ℝ}
        (G : (H.stage last).IncomingSlab (H.time last) T) (L : G.TerminalLimitMetric)
        (K : Set G.terminalRegularOpen), IsOpen K →
      ∀ (q P : ℝ) (C : ℝ≥0) (phi : ℝ → ℝ), 0 < q → q ≤ 3 * P → 0 < P →
      0 ≤ T - theta C / (3 * P) →
      G.flow.base.metric (H.time last) = H.initialMetric last →
      (∀ x ∈ K, metricScalarAt L.metric x ≤ 4 * P) →
      (∀ j : Fin H.eventCount, j.succ ≤ last →
        ∀ y : (H.stage j.castSucc).Carrier, ∀ v ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q < (H.event j).incoming.flow.scalar v y →
          |derivWithin (fun t => (H.event j).incoming.flow.scalar t y) (Iic v) v| ≤
            C * (H.event j).incoming.flow.scalar v y ^ 2) →
      (∀ y ∈ K, ∀ v ∈ Ioo (H.time last) T, q < G.flow.scalar v y.val →
        |derivWithin (fun t => G.flow.scalar t y.val) (Iic v) v| ≤
          C * G.flow.scalar v y.val ^ 2) →
      AdmissiblePinchingFunction phi →
      (∀ j : Fin H.eventCount, j.succ ≤ last → PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) phi) →
      PhiAlmostNonnegative G.flow (Ico (H.time last) T) phi →
      ∀ (p : CutoffParameters) (records : ∀ j : Fin H.eventCount,
        T - theta C / (3 * P) < H.time j.succ → GeometricCutoffRecord H j p),
      D ≤ p.modelRadius → p.modelAccuracy ≤ ε → 2 ≤ p.modelOrder →
      (∀ j hj b, ((records j hj).static b).hasCanonicalWindow) →
      WindowAlternative H last G L K P C phi p records := by
  obtain ⟨ε,hε,capPositive⟩ :=
    exists_presented_cap_scalar_lower_bound_of_canonical_window_core.{u} D hD
  refine ⟨ε,hε,?_⟩
  intro H last T G L K hK q P C phi hq hqP hP room initial scalar deriv final adm pin endpin
    p records large accurate order canonical
  let c := T - theta C / (3 * P)
  obtain ⟨first,rise,early,cross⟩ := stage_at_bottom H last room
  obtain ⟨θpos,θquarter,budget,timeBudget⟩ := window_budget (T := T) C hP
  have hcs : c ≤ T := sub_le_self _ (div_nonneg θpos.le (by positivity))
  obtain outcome := H.backward_traces_on_set_or_recent_presented_cap first last rise G L initial K
    hq hqP θquarter budget cross (fun x hx => (scalar x hx).trans (by linarith))
    (fun j _ hl => deriv j hl) final
    (fun j hf hl => (records j (cross j hf hl)).old_eq_retained)
    (fun j hf hl => (records j (cross j hf hl)).static)
    (fun j hf hl b v => capPositive _ large accurate order _ (canonical j (cross j hf hl) b) v)
  refine ⟨first,rise,early,cross,?_⟩
  rcases outcome with allTraces | ⟨x,hx,j,hf,hl,path,b,v,failed,pres,born,low,scale,age,young,_⟩
  · left
    obtain ⟨cover,flow,slabs,terminal,metric,sol,bounds⟩ :=
      H.exists_backwardSurvivorIncomingFootprint_curvature_bound first last rise G L initial K
        hq hqP adm (fun j _ hl => deriv j hl) final (fun j _ hl => pin j hl) endpin
        (fun x hx => (scalar x hx).trans (by linarith)) allTraces early hcs timeBudget
    exact ⟨allTraces, cover.trans hK.interior_eq,
      H.backwardSurvivorIncomingFootprintMap_injective first last rise G K, flow, hcs, slabs,
      terminal, metric, sol, by
      simpa only [show 4 * (3 * P) = 12 * P by ring] using bounds⟩
  · right
    exact ⟨x,hx,failed,j,cross j hf hl,hf,hl,path,b,v,pres,born,by linarith,
      by linarith,age,young⟩

/-- A lower bound on all the recorded cutoff heights rules out a cap with
height strictly below 12P. Thus a full smooth material flow exists. -/
theorem material_of_cutoff_scales {K : Set G.terminalRegularOpen} {P : ℝ} {C : ℝ≥0}
    {phi : ℝ → ℝ} {p : CutoffParameters}
    {records : ∀ j : Fin H.eventCount, T - theta C / (3 * P) < H.time j.succ →
      GeometricCutoffRecord H j p}
    (outcome : WindowAlternative H last G L K P C phi p records)
    (fine : ∀ j hj b, 12 * P ≤ ((records j hj).static b).neck.scale) :
    ∃ first : Fin (H.eventCount + 1), ∃ rise : first ≤ last,
      H.time first ≤ T - theta C / (3 * P) ∧
      MaterialPatch H last G L first rise K (T - theta C / (3 * P)) P phi := by
  obtain ⟨first,rise,early,_,branch⟩ := outcome
  refine ⟨first,rise,early,?_⟩
  rcases branch with patch | cap
  · exact patch
  · obtain ⟨x,hx,failed,j,hj,hfirst,hl,path,b,v,_,_,_,scale,_⟩ := cap
    exact False.elim ((not_lt_of_ge (fine j hj b)) scale)

end RicciFlow.Book.NeckTrace

/-!
# A cap birth has a curvature scale comparable to the terminal height

The upper cap-model bound and the reciprocal scalar estimate on an actual
partial trace give the direction missing from the backward alternative.
-/

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Surgery DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Book.NeckTrace

universe u

/-- Quantify the lower scalar at the beginning of a short trace. -/
theorem birth_scalar_lower {P q terminal birth err : ℝ} (hP : 0 < P) (hq : 0 < q)
    (threshold : q ≤ P / 3) (height : 4 * P / 9 ≤ terminal)
    (recip : |(max q birth)⁻¹ - (max q terminal)⁻¹| ≤ err)
    (time : err ≤ 1 / (18 * P)) : 2 * P / 5 < birth := by
  have base : 0 < 4 * P / 9 := by positivity
  have hi := inv_anti₀ base (height.trans (le_max_right q terminal))
  have inv : (max q birth)⁻¹ < (2 * P / 5)⁻¹ := by
    calc (max q birth)⁻¹ ≤ (4 * P / 9)⁻¹ + 1 / (18 * P) := by linarith [(abs_le.mp recip).2]
      _ < (2 * P / 5)⁻¹ := by field_simp; linarith
  have bpos : 0 < 2 * P / 5 := by positivity
  have grows := (inv_lt_inv₀ (hq.trans_le (le_max_left q birth)) bpos).mp inv
  rcases lt_max_iff.mp grows with lo | yes
  · linarith
  · exact yes

/-- A single dimensional cap constant works for all births in sufficiently
accurate canonical charts. The time estimate is measured from this very
birth to the marked terminal slice, across every event met by the trace. -/
theorem comparable_cap_at_birth :
    ∃ B : ℝ, 0 < B ∧ ∀ (H : ObservedHistory.{u}) (j : Fin H.eventCount)
      (last : Fin (H.eventCount + 1)) (hl : j.succ ≤ last) {T : ℝ}
      (G : (H.stage last).IncomingSlab (H.time last) T) (L : G.TerminalLimitMetric),
    G.flow.base.metric (H.time last) = H.initialMetric last →
    ∀ (x : G.terminalRegularOpen) (path : BackwardPointTrace H j.succ last hl x.val)
      (q P θ : ℝ) (C : ℝ≥0), 0 < q → q ≤ P / 3 → 0 < P →
    4 * P / 9 ≤ metricScalarAt L.metric x →
    6 * C * θ ≤ 1 → T - θ / (3 * P) ≤ H.time j.succ →
    (∀ k : Fin H.eventCount, j.succ ≤ k.castSucc → k.succ ≤ last →
      ∀ y : (H.stage k.castSucc).Carrier, ∀ v ∈ Ioo (H.time k.castSucc) (H.time k.succ),
        q < (H.event k).incoming.flow.scalar v y →
          |derivWithin (fun t => (H.event k).incoming.flow.scalar t y) (Iic v) v| ≤
            C * (H.event k).incoming.flow.scalar v y ^ 2) →
    (∀ v ∈ Ioo (H.time last) T, q < G.flow.scalar v x.val →
      |derivWithin (fun t => G.flow.scalar t x.val) (Iic v) v| ≤ C * G.flow.scalar v x.val ^ 2) →
    ∀ {fixed : StaticCapScaffold} {D accuracy : ℝ} {m : ℕ} {b : (H.event j).RetainedBoundaryIndex}
      (chart : (H.event j).PresentedStaticCap fixed D m accuracy b), chart.hasCanonicalWindow →
      StandardCap.transitionEnd < D → accuracy ≤ 1 / 2 → 2 ≤ m → ∀ v : ThreeBall,
      path.point j.succ le_rfl hl = chart.inclusion (chart.witness.cap v) →
      let birth := metricScalarAt (H.event j).outputMetric (path.point j.succ le_rfl hl)
      2 * P / 5 < birth ∧ birth ≤ B * chart.neck.scale := by
  obtain ⟨B,hB,model⟩ := exists_uniform_presented_cap_scalar_abs_bound_of_canonical_window.{u}
  refine ⟨B,hB,?_⟩
  intro H j last hl T G L initial x path q P θ C hq small hP height budget time
    bound final fixed D accuracy m b chart canonical large precise order v born birth
  have recip := path.inv_max_scalar_initial_sub_incoming_terminal_le G L initial x hq
    (fun k hf hk t ht high => bound k hf hk _ t ht high) final
  rw [← H.event_output j] at recip
  have spent : (C : ℝ) * (T - H.time j.succ) ≤ 1 / (18 * P) := by
    have low := mul_le_mul_of_nonneg_left (show T - H.time j.succ ≤ θ / (3 * P) by linarith) C.2
    calc (C : ℝ) * (T - H.time j.succ) ≤ C * (θ / (3 * P)) := low
      _ ≤ 1 / (18 * P) := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right budget hP.le]
  refine ⟨birth_scalar_lower hP hq small height recip spent,?_⟩
  have cap := model (H.event j) large precise order chart canonical v
  dsimp only [birth]
  rw [born, ← chart.scalar_eq (H.event j)]
  exact (le_abs_self _).trans cap

end RicciFlow.Book.NeckTrace

/-!
# Choosing the backward windows on one subsequence

The geometric witnesses may depend on the required chart size, accuracy, and
derivative order. For each fixed test only sufficiently late rows are used.
-/
set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology NNReal

namespace RicciFlow.Book.NeckTrace

/-- Increase the allowable time-derivative constant to run the same genuine
trace theorem on progressively shorter test windows. The sharp estimates
along a partial trace continue to use the original geometric constant. -/
def testConstant (C : ℝ≥0) (k : ℕ) : ℝ≥0 := C + k

theorem test_fraction_limit (C : ℝ≥0) :
    Tendsto (fun n => theta (testConstant C n)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => (window_budget (T := 0) (testConstant C n) (P := 1) one_pos).1.le)
    (fun n => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  dsimp [theta,testConstant]
  push_cast
  apply one_div_le_one_div_of_le (by positivity)
  linarith [C.coe_nonneg, Nat.cast_nonneg (α := ℝ) n]

/-- Fixed regular rows, or increasingly demanding exceptional observations
on a single strictly increasing sequence of rows. -/
theorem choose_history_rows {good bad : ℕ → ℕ → Prop}
    (test : ∀ k, ∀ᶠ i in atTop, good i k ∨ bad i k) :
    (∃ k, ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ j, good (f j) k) ∨
    (∃ f : ℕ → ℕ, StrictMono f ∧ ∀ j, bad (f j) j) := by
  by_cases stable : ∃ k, ∃ᶠ i in atTop, good i k
  · obtain ⟨k,hk⟩ := stable
    obtain ⟨f,hf,rows⟩ := extraction_of_frequently_atTop hk
    exact Or.inl ⟨k,f,hf,rows⟩
  · right
    apply extraction_forall_of_eventually (P := fun k i => bad i k)
    intro k
    have fails : ∀ᶠ i in atTop, ¬good i k := not_frequently.mp (fun h => stable ⟨k,h⟩)
    filter_upwards [test k,fails] with i alternative excludes
    exact alternative.resolve_left excludes

/-- Reciprocal curvature changes little along the actual retained path.
Convert it to an absolute scalar difference in terminal curvature units. -/
theorem scalar_drift_on_partial_trace {P x y Δ C : ℝ} (hP : 0 < P) (hx : 0 < x)
    (hy : 0 < y) (upperX : x ≤ 6 * P) (upperY : y ≤ 4 * P)
    (h : |x⁻¹ - y⁻¹| ≤ C * Δ) :
    |x - y| / P ≤ 24 * C * (P * Δ) := by
  have prod : |x - y| = |x⁻¹ - y⁻¹| * (x * y) := by
    rw [← abs_of_pos (mul_pos hx hy), ← abs_mul]
    rw [show (x⁻¹ - y⁻¹) * (x * y) = -(x - y) by field_simp; ring, abs_neg]
  rw [prod, div_le_iff₀ hP]
  calc |x⁻¹ - y⁻¹| * (x * y) ≤ (C * Δ) * ((6 * P) * (4 * P)) :=
        mul_le_mul h (mul_le_mul upperX upperY hy.le (by positivity)) (mul_nonneg hx.le hy.le)
          ((abs_nonneg _).trans h)
    _ = 24 * C * (P * Δ) * P := by ring

/-- An actual sequence of births with shrinking test windows has vanishing
age under each of the three metric normalizations. The cap scales admit a
finite, strictly positive limit in distance units. -/
theorem physical_cap_age_limits {P S ℓ Δ drift θ : ℕ → ℝ} {A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (pos : ∀ n, 0 < P n) (radius : ∀ n, 0 < ℓ n)
    (actual : Tendsto (fun n => P n * (ℓ n) ^ 2) atTop (𝓝 A))
    (time : ∀ n, 0 ≤ Δ n) (early : ∀ n, P n * Δ n ≤ θ n)
    (vanishes : Tendsto θ atTop (𝓝 0))
    (lower : ∀ n, 2 * P n / 5 ≤ B * S n) (upper : ∀ n, S n ≤ 12 * P n)
    (driftNonneg : ∀ n, 0 ≤ drift n) (freeze : ∀ n, drift n ≤ C * (P n * Δ n)) :
    Tendsto (fun n => P n * Δ n) atTop (𝓝 0) ∧
    Tendsto (fun n => S n * Δ n) atTop (𝓝 0) ∧
    Tendsto (fun n => Δ n / (ℓ n) ^ 2) atTop (𝓝 0) ∧
    Tendsto drift atTop (𝓝 0) ∧
    ∃ σ ∈ Icc (2 * A / (5 * B)) (12 * A), ∃ f : ℕ → ℕ, StrictMono f ∧
      Tendsto (fun j => S (f j) * (ℓ (f j)) ^ 2) atTop (𝓝 σ) := by
  have htime := squeeze_zero (fun n => mul_nonneg (pos n).le (time n)) early vanishes
  have positive (n : ℕ) : 0 < S n := by
    apply pos_of_mul_pos_right (show 0 < B * S n by linarith [lower n,pos n]) hB.le
  have hcap := squeeze_zero (fun n => mul_nonneg (positive n).le (time n))
    (fun n => by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (upper n) (time n))
    (show Tendsto (fun n => 12 * (P n * Δ n)) atTop (𝓝 0) by simpa using htime.const_mul 12)
  have hphysical := htime.div actual hA.ne'
  change Tendsto (fun n => (P n * Δ n) / (P n * (ℓ n) ^ 2)) atTop (𝓝 (0 / A)) at hphysical
  rw [zero_div] at hphysical
  have hsqueeze := squeeze_zero driftNonneg freeze
    (show Tendsto (fun n => C * (P n * Δ n)) atTop (𝓝 0) by
      simpa using htime.const_mul C)
  refine ⟨htime,hcap,?_,hsqueeze,?_⟩
  · apply hphysical.congr
    intro n
    field_simp [(pos n).ne', (radius n).ne']
  · let y := fun n => S n * (ℓ n) ^ 2
    have lo (n : ℕ) : (2 / (5 * B)) * (P n * (ℓ n) ^ 2) ≤ y n := by
      have hc : 2 / (5 * B) * P n ≤ S n := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith [lower n]
      simpa only [y,mul_assoc] using mul_le_mul_of_nonneg_right hc (sq_nonneg (ℓ n))
    have hi (n : ℕ) : y n ≤ 12 * (P n * (ℓ n) ^ 2) := by
      simpa only [y,mul_assoc] using mul_le_mul_of_nonneg_right (upper n) (sq_nonneg (ℓ n))
    have ev : ∀ᶠ n in atTop, y n ∈ Icc 0 (24 * A) := by
      filter_upwards [actual.eventually (eventually_lt_nhds (show A < 2 * A by linarith))] with n hn
      exact ⟨mul_nonneg (positive n).le (sq_nonneg _), by linarith [hi n]⟩
    obtain ⟨σ,_,f,hf,lim⟩ := isCompact_Icc.tendsto_subseq' ev.frequently
    have slim := actual.comp hf.tendsto_atTop
    refine ⟨σ,⟨?_,?_⟩,f,hf,lim⟩
    · have le := le_of_tendsto_of_tendsto' (slim.const_mul (2 / (5 * B))) lim (fun j => lo (f j))
      convert le using 1; ring
    · exact le_of_tendsto_of_tendsto' lim (slim.const_mul 12) (fun j => hi (f j))

end RicciFlow.Book.NeckTrace

/-!
# One scale of the terminal backward-history test
-/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Surgery DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal Topology

namespace RicciFlow.Book.NeckTrace

universe u
variable (H : ObservedHistory.{u}) (last : Fin (H.eventCount + 1)) {T : ℝ}
  (G : (H.stage last).IncomingSlab (H.time last) T) (L : G.TerminalLimitMetric)

/-- Every member of the terminal open ball has a smooth material history
back to the lower endpoint, including across the intervening cutoffs. -/
def CommonHistory (K : Set G.terminalRegularOpen) (P : ℝ) (C : ℝ≥0) (k : ℕ)
    (phi : ℝ → ℝ) : Prop :=
  let c := T - theta (testConstant C k) / (3 * P)
  ∃ first, ∃ rise : first ≤ last, H.time first ≤ c ∧
    (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → c < H.time j.succ) ∧
    MaterialPatch H last G L first rise K c P phi

/-- A genuine partial trace ends in the ball of the identified canonical
surgery cap. Its scale, elapsed time and scalar change are the actual
quantities on this very path. The parameters certify a growing chart. -/
def CapHistory (K : Set G.terminalRegularOpen) (k : ℕ) (S Δ drift : ℝ)
    (fixed : StaticCapScaffold) (P : ℝ) : Prop :=
  ∃ (p : CutoffParameters) (j : Fin H.eventCount) (record : GeometricCutoffRecord H j p)
    (x : G.terminalRegularOpen), x ∈ K ∧
    ∃ hl : j.succ ≤ last, ∃ path : BackwardPointTrace H j.succ last hl x.val,
    ∃ (b : (H.event j).RetainedBoundaryIndex) (v : ThreeBall),
    let chart := record.static b
    let born := path.point j.succ le_rfl hl
    p.fixed = fixed ∧ StandardCap.transitionEnd + 1 + k ≤ p.modelRadius ∧
      p.modelAccuracy ≤ 1 / ((k:ℝ) + 1) ∧ k + 2 ≤ p.modelOrder ∧ chart.hasCanonicalWindow ∧
      (H.event j).transition.trace.presentation ((H.event j).transition.trace.capping.cap b.val v) =
        Sum.inl born ∧ born = chart.inclusion (chart.witness.cap v) ∧
      S = chart.neck.scale ∧ Δ = T - H.time j.succ ∧
      drift = |metricScalarAt (H.event j).outputMetric born - metricScalarAt L.metric x| / P

/-- Choose the cutoff parameters only on the late events crossed by this
window. All inequalities refer to the same cap record and the same trace. -/
theorem present_history_at_order :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ (H : ObservedHistory.{u}) (last : Fin (H.eventCount + 1)) {T : ℝ}
        (G : (H.stage last).IncomingSlab (H.time last) T) (L : G.TerminalLimitMetric)
        (K : Set G.terminalRegularOpen), IsOpen K →
      ∀ (q P : ℝ) (C : ℝ≥0) (phi : ℝ → ℝ), 0 < q → q ≤ P / 3 → 0 < P →
      let U := testConstant C k
      let c := T - theta U / (3 * P)
      0 ≤ c →
      G.flow.base.metric (H.time last) = H.initialMetric last →
      (∀ x ∈ K, 4 * P / 9 ≤ metricScalarAt L.metric x ∧ metricScalarAt L.metric x ≤ 4 * P) →
      (∀ j : Fin H.eventCount, j.succ ≤ last →
        ∀ y : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q < (H.event j).incoming.flow.scalar t y →
        |derivWithin (fun s => (H.event j).incoming.flow.scalar s y) (Iic t) t| ≤
          C * (H.event j).incoming.flow.scalar t y ^ 2) →
      (∀ x ∈ K, ∀ t ∈ Ioo (H.time last) T, q < G.flow.scalar t x.val →
        |derivWithin (fun s => G.flow.scalar s x.val) (Iic t) t| ≤ C * G.flow.scalar t x.val ^ 2) →
      AdmissiblePinchingFunction phi →
      (∀ j : Fin H.eventCount, j.succ ≤ last → PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) phi) →
      PhiAlmostNonnegative G.flow (Ico (H.time last) T) phi →
      ∀ (fixed : StaticCapScaffold) (p : CutoffParameters)
        (records : ∀ j : Fin H.eventCount, c < H.time j.succ → GeometricCutoffRecord H j p),
      p.fixed = fixed → StandardCap.transitionEnd + 1 + k ≤ p.modelRadius →
      p.modelAccuracy ≤ ε → k + 2 ≤ p.modelOrder →
      (∀ j hj b, ((records j hj).static b).hasCanonicalWindow) →
      CommonHistory H last G L K P C k phi ∨
      ∃ S Δ drift : ℝ, CapHistory H last G L K k S Δ drift fixed P ∧
        0 < Δ ∧ P * Δ ≤ theta U ∧ 2 * P / 5 ≤ B * S ∧ S ≤ 12 * P ∧ 0 ≤ drift ∧
        drift ≤ (24 * C) * (P * Δ) := by
  obtain ⟨B,hB,cap⟩ := comparable_cap_at_birth.{u}
  refine ⟨B,hB,?_⟩
  intro k
  let D := StandardCap.transitionEnd + 1 + (k:ℝ)
  have hd : StandardCap.transitionEnd < D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨ε,hε,alt⟩ := material_flow_or_cap.{u} D hd
  refine ⟨min ε (min (1 / 2) (1 / ((k:ℝ) + 1))),lt_min hε (lt_min (by norm_num) (by positivity)),?_⟩
  intro H last T G L K hopen q P C phi hq small hP U c room initial heights deriv final
    adm pin endpin fixed p records scaffold size precise order canonical
  have coe : (C:ℝ) ≤ U := by
    dsimp [U,testConstant]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have order2 : 2 ≤ p.modelOrder := by omega
  have ε1 := precise.trans (min_le_left _ _)
  have ε2 := precise.trans ((min_le_right _ _).trans (min_le_left _ _))
  have εk := precise.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨first,rise,early,cross,win⟩ := alt H last G L K hopen q P U phi hq (by linarith)
    hP room initial (fun x hx => (heights x hx).2)
    (fun j hl y t ht high => (deriv j hl y t ht high).trans
      (mul_le_mul_of_nonneg_right coe (sq_nonneg _)))
    (fun x hx t ht high =>
      (final x hx t ht high).trans (mul_le_mul_of_nonneg_right coe (sq_nonneg _)))
    adm pin endpin p records size ε1 order2 canonical
  rcases win with flow | ⟨x,hx,_,j,hc,_,hl,path,b,v,pres,born,upper,top,_,_⟩
  · exact Or.inl ⟨first,rise,early,cross,flow⟩
  let chart := (records j hc).static b
  let point := path.point j.succ le_rfl hl
  let Δ := T - H.time j.succ
  let Rb := metricScalarAt (H.event j).outputMetric point
  let Rt := metricScalarAt L.metric x
  have dt : 0 < Δ := sub_pos.mpr ((H.time_strictMono.monotone hl).trans_lt G.lt)
  obtain ⟨θpos,_,budget,_⟩ := window_budget (T := T) U hP
  have used : 6 * (C:ℝ) * theta U ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left coe (by norm_num)) θpos.le).trans budget
  have low := cap H j last hl G L initial x path q P (theta U) C hq small hP (heights x hx).1
    used hc.le (fun j _ hj => deriv j hj) (final x hx) chart (canonical j hc b)
      (hd.trans_le size) ε2 order2 v born
  have hh := path.inv_max_scalar_initial_sub_incoming_terminal_le G L initial x hq
    (fun j _ hj t ht high => deriv j hj _ t ht high) (final x hx)
  rw [← H.event_output j] at hh
  change |(max q Rb)⁻¹ - (max q Rt)⁻¹| ≤ C * Δ at hh
  have lb : 2 * P / 5 < Rb := low.1
  have lt : 4 * P / 9 ≤ Rt := (heights x hx).1
  rw [max_eq_right (show q ≤ Rb by linarith),max_eq_right (show q ≤ Rt by linarith)] at hh
  have dtime : P * Δ ≤ theta U := by
    have short : Δ < theta U / (3 * P) := by
      dsimp only [Δ]
      change T - theta U / (3 * P) < _ at hc
      linarith
    have := (lt_div_iff₀ (show 0 < 3 * P by positivity)).mp short
    nlinarith [mul_pos hP dt]
  refine Or.inr ⟨chart.neck.scale,Δ,|Rb - Rt| / P,?_,dt,dtime,lb.le.trans low.2,top.le,
    div_nonneg (abs_nonneg _) hP.le,?_⟩
  · exact ⟨p,j,records j hc,x,hx,hl,path,b,v,scaffold,size,εk,order,
      canonical j hc b,pres,born,rfl,rfl,rfl⟩
  · exact scalar_drift_on_partial_trace hP (by linarith) (by linarith) upper.le (heights x hx).2 hh

end RicciFlow.Book.NeckTrace

noncomputable section
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Surgery DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open Set Filter GC.LongTime GC.LongTime.Ch12 RicciFlow.Book.CanonicalRadius RicciFlow.Book.NeckTrace
open scoped Topology Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Book.SurgeryCapHistory

universe u
variable {P₀ : OrientedThreeStage.{u}} {g₀ : P₀.Metric}
  (Fs : GC.Interface.RawSurgery P₀ g₀) (s : RegularSlice Fs.observation)

/-- Physical scalar curvature at the original moving point. -/
abbrev height (z : s.stage.Carrier) : ℝ :=
  metricScalarAt ((sliceSlabR_O3 Fs s).flow.base.metric s.time) z

/-- Points within a small fixed fraction of a scalar-gradient radius, in
the actual observed stage. This footprint fits inside the second limit. -/
def footprint (z : s.stage.Carrier) (C : ℝ) :
    Set ((sliceSlabR_O3 Fs s).restrictIncoming le_rfl (sliceSlabR_O3 Fs s).lt le_rfl).terminalRegularOpen :=
  Subtype.val ⁻¹' riemannianBallOf ((sliceSlabR_O3 Fs s).flow.base.metric s.time)
    z (1 / (64 * C * Real.sqrt (height Fs s z)))

/-- The actual original stage ball admits one backward flow on the physical
interval of duration theta(Ctime+k)/(3P). -/
def Unbroken (z : s.stage.Carrier) (C : ℝ) (Ctime : ℝ≥0) (k : ℕ) (phi : ℝ → ℝ) : Prop :=
  let H := (sliceHistoryR_O3 Fs s).toHistory
  let last := Fin.last H.eventCount
  let slab := sliceSlabR_O3 Fs s
  let G := slab.restrictIncoming le_rfl slab.lt le_rfl
  CommonHistory H last G (slab.endpointTerminalLimitMetric _) (footprint Fs s z C)
    (height Fs s z) Ctime k phi

/-- The actual birth chart and terminal trace of a point in that same small
ball, with the same standard-cap scaffold as the original surgery profile. -/
def Born (z : s.stage.Carrier) (C : ℝ) (fixed : StaticCapScaffold) (k : ℕ)
    (S Δ drift : ℝ) : Prop :=
  let H := (sliceHistoryR_O3 Fs s).toHistory
  let last := Fin.last H.eventCount
  let slab := sliceSlabR_O3 Fs s
  let G := slab.restrictIncoming le_rfl slab.lt le_rfl
  CapHistory H last G (slab.endpointTerminalLimitMetric _) (footprint Fs s z C)
    k S Δ drift fixed (height Fs s z)

variable {Fs s}

set_option maxHeartbeats 2000000 in
/-- For every size, accuracy and order request there is a late time after
which all regular high marks pass one of the two actual geometric tests. -/
theorem regular_history_at_order {δ : ℝ → ℝ}
    (Hp : GC.LongTime.AnalyticSurgeryProfile Fs δ) (Ctime : ℝ≥0) (hP2 : P2_O2 Hp Ctime)
    (hP5 : P5_O3 Hp) :
    ∃ phi : ℝ → ℝ, AdmissiblePinchingFunction phi ∧ ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ,
      ∃ T₀ : ℝ, ∀ (s : RegularSlice Fs.observation), T₀ ≤ s.time → ∀ z : s.stage.Carrier,
      let P := height Fs s z
      1 ≤ P → (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ P / 3 →
      Unbroken Fs s z Hp.C2 Ctime k phi ∨
        ∃ S Δ drift : ℝ, Born Fs s z Hp.C2 Hp.parameters.fixed k S Δ drift ∧
          0 < Δ ∧ P * Δ ≤ theta (testConstant Ctime k) ∧ 2 * P / 5 ≤ B * S ∧ S ≤ 12 * P ∧
          0 ≤ drift ∧ drift ≤ (24 * Ctime) * (P * Δ) := by
  obtain ⟨phi,adm,pin⟩ := slice_pinching_O3 Hp
  obtain ⟨B,hB,test⟩ := present_history_at_order.{u}
  refine ⟨phi,adm,B,hB,?_⟩
  intro k
  obtain ⟨ε,hε,run⟩ := test k
  obtain ⟨Trec,lateRecords⟩ := hP5 (StandardCap.transitionEnd + 1 + k) ε (k + 2) hε
  refine ⟨max 0 Trec + 1,?_⟩
  intro s hT z P pone small
  let H := (sliceHistoryR_O3 Fs s).toHistory
  let last := Fin.last H.eventCount
  let slab := sliceSlabR_O3 Fs s
  let G := slab.restrictIncoming le_rfl slab.lt le_rfl
  let L := slab.endpointTerminalLimitMetric (H.stage last)
  let U := testConstant Ctime k
  let c := s.time - theta U / (3 * P)
  let q := (Hp.parameters.neckRadius s.time ^ 2)⁻¹
  let g := slab.flow.base.metric s.time
  let K := footprint Fs s z Hp.C2
  have openK : IsOpen K :=
    (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g z) continuous_const).preimage
      continuous_subtype_val
  have pos : 0 < P := zero_lt_one.trans_le pone
  have cpos := zero_lt_one.trans_le Hp.C2_ge_one
  have qpos : 0 < q := inv_pos.mpr (sq_pos_of_pos (Hp.parameters.neckRadius_pos _ s.positive.le))
  have grad : gradientAbove g q Hp.C2 := fun y hy v => (sliceSlab_canonical_O3 Hp s y hy).choose.gradient v
  have high : 9 * q / 4 < metricScalarAt g z := by change 9 * q / 4 < P; change q ≤ P / 3 at small; linarith
  have scalars (x : G.terminalRegularOpen) (hx : x ∈ K) :
      4 * P / 9 ≤ metricScalarAt L.metric x ∧ metricScalarAt L.metric x ≤ 4 * P := by
    have big : 1 / (64 * Hp.C2 * Real.sqrt P) ≤ 1 / (Hp.C2 * Real.sqrt P) := by
      apply one_div_le_one_div_of_le (mul_pos cpos (Real.sqrt_pos.mpr pos))
      nlinarith [mul_pos cpos (Real.sqrt_pos.mpr pos)]
    have core := high_curvature_core g qpos cpos grad high (y := x.val)
      ((show riemannianEDistOf g z x.val < _ from hx).le.trans (ENNReal.ofReal_le_ofReal big))
    have physical : metricScalarAt L.metric x = metricScalarAt g x.val :=
      metricScalarAt_restrictOpen g G.terminalRegularOpen x
    rw [physical]
    exact core
  obtain ⟨_,quarter,_,_⟩ := window_budget (T := s.time) U pos
  have length : theta U / (3 * P) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have floor : Trec ≤ c := by dsimp only [c]; linarith [le_max_right 0 Trec]
  have room : 0 ≤ c := by dsimp only [c]; linarith [le_max_left 0 Trec]
  obtain ⟨p,_,_,scaffold,size,precise,order,recs,canonical⟩ := lateRecords (sliceIndexR_O3 Fs s)
  let H₀ := Fs.tower.history (sliceIndexR_O3 Fs s)
  let k₀ := sliceStageR_O3 Fs s
  let records : ∀ j : Fin H.eventCount, c < H.time j.succ → GeometricCutoffRecord H j p :=
    fun j hj => H₀.geometricCutoffRecordOfPrefix k₀
      (recs (Fin.castLE (Nat.le_of_lt_succ k₀.isLt) j) (floor.trans hj.le))
  exact run H last G L K openK q P Ctime phi qpos small pos room (sliceSlabR_initial_O3 Fs s)
    scalars (fun j _ => sliceHistory_eventSlabsDerivative_O3 Hp s Ctime q hP2 le_rfl j (Fin.castSucc_lt_last j))
    (fun y _ v hv high => sliceSlab_derivative_O3 Hp s Ctime q hP2 le_rfl y.val v hv high)
    adm (fun j _ => (pin s).1 j) (pin s).2.2 Hp.parameters.fixed p records scaffold size precise order
    (fun j hj b => canonical _ _ b)

end RicciFlow.Book.SurgeryCapHistory

namespace RicciFlow.Book.SurgeryCapHistory

universe u
variable {P₀ : OrientedThreeStage.{u}} {g₀ : P₀.Metric} {Fs : GC.Interface.RawSurgery P₀ g₀}

/-- The limit records one of two geometric histories on rows of the given
regular observations. A fixed window remains positive in distance units,
or actual new canonical caps appear at a vanishing time with nondegenerate
cut scale and frozen scalar along their own partial traces. -/
theorem regular_history_subsequence {δ : ℝ → ℝ}
    (Hp : GC.LongTime.AnalyticSurgeryProfile Fs δ) (Ctime : ℝ≥0) (hP2 : P2_O2 Hp Ctime)
    (hP5 : P5_O3 Hp) (sl : ℕ → RegularSlice Fs.observation)
    (z : ∀ n, (sl n).stage.Carrier) (ℓ : ℕ → ℝ) (radius : ∀ n, 0 < ℓ n)
    (late : Tendsto (fun n => (sl n).time) atTop atTop)
    (small : Tendsto ℓ atTop (𝓝 0)) {A : ℝ} (hA : 0 < A)
    (scale : Tendsto (fun n => height Fs (sl n) (z n) * (ℓ n)^2) atTop (𝓝 A))
    (below : Tendsto (fun n => (Hp.parameters.neckRadius (sl n).time ^ 2)⁻¹ /
      height Fs (sl n) (z n)) atTop (𝓝 0)) :
    let P := fun n => height Fs (sl n) (z n)
    ∃ phi : ℝ → ℝ, AdmissiblePinchingFunction phi ∧ ∃ B : ℝ, 0 < B ∧
      ((∃ k : ℕ, ∃ f : ℕ → ℕ, StrictMono f ∧
        (∀ j, Unbroken Fs (sl (f j)) (z (f j)) Hp.C2 Ctime k phi) ∧
        Tendsto (fun j => (theta (testConstant Ctime k)/(3*P (f j)))/(ℓ (f j))^2)
          atTop (𝓝 (theta (testConstant Ctime k)/(3*A)))) ∨
      ∃ σ ∈ Icc (2*A/(5*B)) (12*A), ∃ f k : ℕ → ℕ, StrictMono f ∧ StrictMono k ∧
        ∃ S Δ drift : ℕ → ℝ,
        (∀ j, Born Fs (sl (f j)) (z (f j)) Hp.C2 Hp.parameters.fixed (k j) (S j) (Δ j) (drift j)) ∧
        (∀ j, 0 < Δ j ∧ 2*P (f j)/5 ≤ B*S j ∧ S j ≤ 12*P (f j)) ∧
        Tendsto (fun j => S j*(ℓ (f j))^2) atTop (𝓝 σ) ∧
        Tendsto (fun j => P (f j)*Δ j) atTop (𝓝 0) ∧ Tendsto (fun j => S j*Δ j) atTop (𝓝 0) ∧
        Tendsto (fun j => Δ j/(ℓ (f j))^2) atTop (𝓝 0) ∧ Tendsto drift atTop (𝓝 0)) := by
  intro P
  have sq : Tendsto (fun n => (ℓ n)^2) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using small.pow 2,
      .of_forall (fun n => sq_pos_of_pos (radius n))⟩
  have high : Tendsto P atTop atTop := (scale.pos_mul_atTop hA (tendsto_inv_nhdsGT_zero.comp sq)).congr
    (fun n => by change P n * (ℓ n)^2 * ((ℓ n)^2)⁻¹ = P n; field_simp [(radius n).ne'])
  obtain ⟨phi,adm,B,hB,observed⟩ := regular_history_at_order Hp Ctime hP2 hP5
  let good := fun i k => Unbroken Fs (sl i) (z i) Hp.C2 Ctime k phi
  let bad := fun i k => ∃ S Δ drift, Born Fs (sl i) (z i) Hp.C2 Hp.parameters.fixed k S Δ drift ∧
    0 < Δ ∧ P i*Δ ≤ theta (testConstant Ctime k) ∧ 2*P i/5 ≤ B*S ∧ S ≤ 12*P i ∧
    0 ≤ drift ∧ drift ≤ 24*Ctime*(P i*Δ) ∧ 1 ≤ P i
  have test (k : ℕ) : ∀ᶠ i in atTop, good i k ∨ bad i k := by
    obtain ⟨T₀,run⟩ := observed k
    filter_upwards [late.eventually_ge_atTop T₀,high.eventually_ge_atTop 1,
      below.eventually (eventually_lt_nhds (show (0:ℝ) < 1/3 by norm_num))] with i T one ratio
    have hP : 0 < P i := zero_lt_one.trans_le one
    have hq : (Hp.parameters.neckRadius (sl i).time ^ 2)⁻¹ ≤ P i/3 := by
      have bound := (div_lt_iff₀ hP).mp ratio
      linarith only [bound]
    rcases run (sl i) T (z i) one hq with ok | ⟨S,Δ,d,cap,age,early,low,top,positive,freeze⟩
    · exact Or.inl ok
    · exact Or.inr ⟨S,Δ,d,cap,age,early,low,top,positive,freeze,one⟩
  refine ⟨phi,adm,B,hB,?_⟩
  rcases choose_history_rows test with ⟨k,f,hf,common⟩ | ⟨f,hf,born⟩
  · left
    refine ⟨k,f,hf,common,?_⟩
    let θ := theta (testConstant Ctime k)
    have coeff := (scale.comp hf.tendsto_atTop).const_mul 3
    have rule := (tendsto_const_nhds (x := θ)).div coeff (by positivity : 3*A ≠ 0)
    change Tendsto (fun j => θ/(3*(P (f j)*(ℓ (f j))^2))) atTop (𝓝 (θ/(3*A))) at rule
    apply rule.congr (fun j => ?_)
    rw [div_div, mul_assoc]
  · right
    choose S Δ drift cap age early low top positive freeze one using born
    obtain ⟨pa,sa,da,dr,σ,hσ,g,hg,scale'⟩ := physical_cap_age_limits hA hB
      (fun j => zero_lt_one.trans_le (one j)) (fun j => radius (f j)) (scale.comp hf.tendsto_atTop)
      (fun j => (age j).le) early (test_fraction_limit Ctime) low top positive freeze
    refine ⟨σ,hσ,f ∘ g,g,hf.comp hg,hg,S ∘ g,Δ ∘ g,drift ∘ g,(fun j => cap (g j)),
      (fun j => ⟨age _,low _,top _⟩),scale',pa.comp hg.tendsto_atTop,sa.comp hg.tendsto_atTop,
      da.comp hg.tendsto_atTop,dr.comp hg.tendsto_atTop⟩

end RicciFlow.Book.SurgeryCapHistory

/-!
# Read the scalar curvature of a point born inside the inserted cap

A moving point of the actual cap has a coordinate in one fixed compact
part of the standard model. The accuracy needed for its scalar curvature is
uniform in the surgery, cap radius, derivative order and choice of point.
-/
set_option autoImplicit false
noncomputable section
open Set Function Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Book.NeckTrace

universe u
private local instance : Fact (Module.finrank ℝ ThreeSpace = 3) := ⟨by simp⟩
private local instance : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp⟩
private local instance (D : ℝ) : SigmaCompactSpace (standardCapWindow D) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      (standardCapWindow D).isOpen)

/-- The same point represents the traced physical birth and the standard-cap
coordinate in the shrinking scalar-error estimate. -/
theorem scalar_at_presented_cap_coordinate {η : ℝ} (tolerance : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {P Q : OrientedThreeStage.{u}} {a t : ℝ}
      (E : MetricCutCapEvent P Q a t) {fixed : StaticCapScaffold} {D ε : ℝ} {m : ℕ},
      StandardCap.transitionEnd + 1 ≤ D → ε ≤ ε₀ → 2 ≤ m →
      ∀ {b : E.RetainedBoundaryIndex} (S : E.PresentedStaticCap fixed D m ε b),
      S.hasCanonicalWindow → ∀ z : ThreeBall, ∃ x : standardCapWindow D,
      ‖x.val‖ ≤ StandardCap.transitionEnd ∧ S.window x = S.inclusion (S.witness.cap z) ∧
      |metricScalarAt E.outputMetric (S.window x) / S.neck.scale -
        metricScalarAt StandardCap.metric x.val| < η := by
  let Dstar := StandardCap.transitionEnd + 1
  let K : Set (standardCapWindow Dstar) := {x | ‖x.val‖ ≤ StandardCap.transitionEnd}
  let ref := StandardCap.metric.restrictOpen (standardCapWindow Dstar)
  have hD : StandardCap.transitionEnd < Dstar := lt_add_one _
  have hK : IsCompact K := by
    have closed : IsCompact {x : ThreeSpace | ‖x‖ ≤ StandardCap.transitionEnd} := by
      simpa only [Metric.closedBall,dist_zero_right] using
        isCompact_closedBall (0 : ThreeSpace) StandardCap.transitionEnd
    apply _root_.Topology.IsInducing.subtypeVal.isCompact_preimage' closed
    intro x hx
    refine ⟨⟨x,?_⟩,rfl⟩
    change ‖x‖ < Dstar + 1
    change ‖x‖ ≤ StandardCap.transitionEnd at hx
    linarith
  obtain ⟨ε₀,hε₀,control⟩ := exists_abs_metricScalarAt_sub_lt ref hK tolerance
  refine ⟨ε₀,hε₀,?_⟩
  intro P Q a t E fixed D ε m hDD hε hm b S hcanonical z
  obtain ⟨x₀, δ, k, d, w, _, hinner, hcap⟩ := hcanonical
  obtain ⟨x, hx, hpoint⟩ := hcap z
  have hDpos : 0 < Dstar := StandardCap.transitionEnd_pos.trans hD
  let ws := w.restrictWindow hDpos hDD
  have hs : standardCapWindow Dstar ≤ standardCapWindow D := fun _ hy =>
    hy.trans_le (add_le_add hDD le_rfl)
  let inc := TopologicalSpace.Opens.inclusion hs
  let x' : standardCapWindow Dstar := ⟨x.val, show ‖x.val‖ < Dstar + 1 by
    linarith [hx.trans_lt hD]⟩
  have hsmall := ws.properties.window_close
  change metricDerivENormSupOn
    {y : standardCapWindow Dstar |
      (riemannianEDistOf StandardCap.metric 0 y.val).toReal < Dstar} m
    ws.windowMetric (StandardCap.metric.restrictOpen (standardCapWindow Dstar))
      (StandardCap.metric.restrictOpen (standardCapWindow Dstar)) < ENNReal.ofReal ε at hsmall
  simp only [StandardCap.distance_zero] at hsmall
  have hrestrict := metricDerivENormSupOn_mono
    (show {y : standardCapWindow Dstar | ‖y.val‖ ≤ StandardCap.transitionEnd} ⊆
      {y : standardCapWindow Dstar | ‖y.val‖ < Dstar} from fun y hy => hy.trans_lt hD)
    hm ws.windowMetric (StandardCap.metric.restrictOpen (standardCapWindow Dstar))
      (StandardCap.metric.restrictOpen (standardCapWindow Dstar))
  have close := hrestrict.trans_lt (hsmall.trans_le (ENNReal.ofReal_le_ofReal hε))
  have herr := control ws.windowMetric
    (fun y hy j hj => (metricDerivNorm_lt_of_sup_lt K 2 ws.windowMetric ref ref close hj hy).le)
    x' hx
  have hinc : ContMDiff ThreeModel ThreeModel ∞ inc := contMDiff_inclusion hs
  have hJ : ContMDiff ThreeModel ThreeModel ∞ (S.window ∘ inc) :=
    S.window_smooth.contMDiff.comp hinc
  have hlocal : IsLocalDiffeomorph ThreeModel ThreeModel ∞ (S.window ∘ inc) :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
      (S.window ∘ inc) hJ
      (fun p => by
        have hd := mfderiv_comp p (S.window_smooth.contMDiff.mdifferentiableAt (by simp))
          (hinc.mdifferentiableAt (by simp))
        simp only [inc, mfderiv_opens_incl] at hd
        dsimp only [TangentSpace] at hd ⊢
        rw [hd]
        exact (S.window_smooth.isImmersion.isImmersionAt (inc p)).mfderiv_injective (by simp))
      rfl
  have hinj : Function.Injective (S.window ∘ inc) := fun p q h => by
    have h' := S.window_smooth.isEmbedding.injective h
    exact Subtype.ext (congrArg (fun y : standardCapWindow D => y.val) h')
  have heq := (curvature_of_injective_local_isometry ws.windowMetric
    (scaleMetric S.neck.scale S.neck.scale_pos E.outputMetric) (S.window ∘ inc) hlocal hinj
    (fun y v v' => by
      rw [scaleMetric_inner,
        StandardCap.CanonicalStaticInsertionWitness.restrictWindow_windowMetric]
      change w.windowMetric.inner (inc y) v v' = _
      have hd := mfderiv_comp y (S.window_smooth.contMDiff.mdifferentiableAt (by simp))
        (hinc.mdifferentiableAt (by simp))
      simp only [inc, mfderiv_opens_incl] at hd
      dsimp only [TangentSpace] at hd ⊢
      rw [hd]
      exact hinner (inc y) v v') x').1
  rw [metricScalarAt_scaleMetric] at heq
  have hx'eq : (S.window ∘ inc) x' = S.window x := rfl
  have hnormalized : S.neck.scale * metricScalarAt ws.windowMetric x' =
      metricScalarAt E.outputMetric (S.window x) := by
    rw [heq, hx'eq, ← mul_assoc, mul_inv_cancel₀ S.neck.scale_pos.ne', one_mul]
  refine ⟨x,hx,hpoint,?_⟩
  rw [← hnormalized, mul_div_cancel_left₀ _ S.neck.scale_pos.ne']
  change |metricScalarAt ws.windowMetric x' - metricScalarAt StandardCap.metric x'.val| < η
  rw [← metricScalarAt_restrictOpen StandardCap.metric (standardCapWindow Dstar) x']
  exact herr

end RicciFlow.Book.NeckTrace

/-!
# The limiting standard-cap scalar of a point with a recent birth
-/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Surgery DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal Topology

namespace RicciFlow.Book.NeckTrace

universe u
variable (H : ObservedHistory.{u}) (last : Fin (H.eventCount + 1)) {T : ℝ}
  (G : (H.stage last).IncomingSlab (H.time last) T) (L : G.TerminalLimitMetric)

/-- An observed terminal scalar and model coordinate measured on a single
identified cap, terminal point, and actual partial trace. -/
def CapReading (K : Set G.terminalRegularOpen) (fixed : StaticCapScaffold) (k : ℕ)
    (P S Δ drift R : ℝ) (u : ThreeSpace) : Prop :=
  ∃ (p : CutoffParameters) (j : Fin H.eventCount) (record : GeometricCutoffRecord H j p)
    (x : G.terminalRegularOpen), x ∈ K ∧
    ∃ hl : j.succ ≤ last, ∃ path : BackwardPointTrace H j.succ last hl x.val,
    ∃ (b : (H.event j).RetainedBoundaryIndex) (v : ThreeBall) (w : standardCapWindow p.modelRadius),
    let chart := record.static b
    let born := path.point j.succ le_rfl hl
    p.fixed = fixed ∧ k + 2 ≤ p.modelOrder ∧ p.modelAccuracy ≤ 1 / ((k : ℝ) + 1) ∧
    StandardCap.transitionEnd + 1 + k ≤ p.modelRadius ∧ chart.hasCanonicalWindow ∧
    chart.window w = born ∧ born = chart.inclusion (chart.witness.cap v) ∧
    u = w.val ∧ S = chart.neck.scale ∧ Δ = T - H.time j.succ ∧ R = metricScalarAt L.metric x ∧
    drift = |metricScalarAt (H.event j).outputMetric born - R| / P

/-- Uniform accuracy of a static birth chart and a scalar drift bound together
control the actual terminal scalar at that same tracked point. -/
theorem read_scalar_on_actual_cap {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (H : ObservedHistory.{u}) (last : Fin (H.eventCount + 1)) {T : ℝ}
      (G : (H.stage last).IncomingSlab (H.time last) T) (L : G.TerminalLimitMetric)
      (K : Set G.terminalRegularOpen) (k : ℕ) (S Δ drift P B : ℝ) (fixed : StaticCapScaffold),
      1 / ((k : ℝ) + 1) ≤ ε₀ → 0 < P → 0 < B → 2 * P / 5 ≤ B * S →
      CapHistory H last G L K k S Δ drift fixed P →
      ∃ u : ThreeSpace, ∃ R : ℝ, ‖u‖ ≤ StandardCap.transitionEnd ∧
      CapReading H last G L K fixed k P S Δ drift R u ∧
      |R / S - metricScalarAt StandardCap.metric u| ≤ (5 * B / 2) * drift + η := by
  obtain ⟨ε₀,hε₀,compare⟩ := scalar_at_presented_cap_coordinate.{u} hη
  refine ⟨ε₀,hε₀,?_⟩
  intro H last T G L K k S Δ drift P B fixed small hP hB lower born
  obtain ⟨p,j,rec,x,hx,hl,path,b,v,scaffold,size,precise,ord,canonical,_,origin,rfl,rfl,rfl⟩ := born
  let chart := rec.static b
  let q := chart.neck.scale
  let point := path.point j.succ le_rfl hl
  let Rb := metricScalarAt (H.event j).outputMetric point
  let Rt := metricScalarAt L.metric x
  have hq : 0 < q := chart.neck.scale_pos
  have hD : StandardCap.transitionEnd + 1 ≤ p.modelRadius :=
    (le_add_of_nonneg_right (Nat.cast_nonneg k)).trans size
  obtain ⟨w,hw,birth,err⟩ :=
    compare (H.event j) hD (precise.trans small) (by omega) chart canonical v
  have same : chart.window w = point := birth.trans origin.symm
  rw [same] at err
  change |Rb / q - _| < η at err
  refine ⟨w.val,Rt,hw,⟨p,j,rec,x,hx,hl,path,b,v,w,scaffold,ord,precise,size,canonical,
    same,origin,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  have split := abs_sub_le (Rt / q) (Rb / q) (metricScalarAt StandardCap.metric w.val)
  rw [← sub_div, abs_div, abs_of_pos hq,abs_sub_comm Rt Rb] at split
  have ratio : P / q ≤ 5 * B / 2 := (div_le_iff₀ hq).mpr (by
    change 2 * P / 5 ≤ B * q at lower
    linarith)
  have factor : |Rb-Rt| / q = P / q * (|Rb-Rt| / P) := by field_simp [hP.ne',hq.ne']
  exact split.trans (add_le_add (factor.le.trans
    (mul_le_mul_of_nonneg_right ratio (div_nonneg (abs_nonneg _) hP.le))) err.le)

/-- On one subsequence the calibrated point tends to a point in the compact
inserted part of the standard cap. Its terminal scalar in cap units tends
to the scalar of that very standard point. In endpoint units the limiting
scalar is multiplied by the limiting cap scale. -/
theorem limiting_scalar_of_actual_cap_births (H : ℕ → ObservedHistory.{u})
    (last : ∀ n, Fin ((H n).eventCount + 1)) (T : ℕ → ℝ)
    (G : ∀ n, ((H n).stage (last n)).IncomingSlab ((H n).time (last n)) (T n))
    (L : ∀ n, (G n).TerminalLimitMetric) (K : ∀ n, Set (G n).terminalRegularOpen)
    (fixed : StaticCapScaffold) {k : ℕ → ℕ} (increases : StrictMono k)
    {P S Δ drift ℓ : ℕ → ℝ} {B σ : ℝ} (hB : 0 < B) (hP : ∀ n, 0 < P n)
    (lower : ∀ n, 2 * P n / 5 ≤ B * S n) (freeze : Tendsto drift atTop (𝓝 0))
    (scale : Tendsto (fun n => S n * (ℓ n) ^ 2) atTop (𝓝 σ))
    (caps : ∀ n, CapHistory (H n) (last n) (G n) (L n) (K n) (k n)
      (S n) (Δ n) (drift n) fixed (P n)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ u₀ : ThreeSpace, ‖u₀‖ ≤ StandardCap.transitionEnd ∧
      1 ≤ metricScalarAt StandardCap.metric u₀ ∧ ∃ u : ℕ → ThreeSpace, ∃ R : ℕ → ℝ,
      (∀ j, CapReading (H (f j)) (last (f j)) (G (f j)) (L (f j)) (K (f j)) fixed (k (f j))
        (P (f j)) (S (f j)) (Δ (f j)) (drift (f j)) (R j) (u j)) ∧
      Tendsto u atTop (𝓝 u₀) ∧ Tendsto (fun j => R j / S (f j)) atTop
        (𝓝 (metricScalarAt StandardCap.metric u₀)) ∧
      Tendsto (fun j => R j * (ℓ (f j)) ^ 2) atTop
        (𝓝 (σ * metricScalarAt StandardCap.metric u₀)) := by
  let η := fun m : ℕ => 1 / ((m : ℝ) + 1)
  have small : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have test (m : ℕ) : ∀ᶠ n in atTop, ∃ u : ThreeSpace, ∃ R : ℝ, ‖u‖ ≤ StandardCap.transitionEnd ∧
      CapReading (H n) (last n) (G n) (L n) (K n) fixed (k n) (P n) (S n) (Δ n) (drift n) R u ∧
      |R / S n - metricScalarAt StandardCap.metric u| ≤ (5 * B / 2) * drift n + η m := by
    obtain ⟨ε₀,hε,run⟩ := read_scalar_on_actual_cap.{u} (show 0 < η m by dsimp [η]; positivity)
    filter_upwards [(small.comp increases.tendsto_atTop).eventually (eventually_lt_nhds hε)]
      with n hn
    exact run (H n) (last n) (G n) (L n) (K n) (k n) (S n) (Δ n) (drift n) (P n)
      B fixed hn.le (hP n) hB (lower n) (caps n)
  obtain ⟨f,hf,rows⟩ := extraction_forall_of_eventually test
  choose u R hu reading estimate using rows
  have compact : IsCompact {u : ThreeSpace | ‖u‖ ≤ StandardCap.transitionEnd} := by
    simpa only [Metric.closedBall,dist_zero_right] using
      isCompact_closedBall (0 : ThreeSpace) StandardCap.transitionEnd
  obtain ⟨u₀,hu₀,g,hg,lim⟩ := compact.tendsto_subseq (x := u) hu
  have diff : Tendsto (fun n => |R n / S (f n) - metricScalarAt StandardCap.metric (u n)|)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => abs_nonneg _) estimate
    simpa using ((freeze.comp hf.tendsto_atTop).const_mul (5 * B / 2)).add small
  have diff' : Tendsto (fun n => R n / S (f n) - metricScalarAt StandardCap.metric (u n))
      atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr diff
  have continuous :=
    (metricScalar_smooth StandardCap.metric).continuous.continuousAt.tendsto.comp lim
  have value := (diff'.comp hg.tendsto_atTop).add continuous
  have scalar : Tendsto (fun n => R (g n) / S (f (g n))) atTop
      (𝓝 (metricScalarAt StandardCap.metric u₀)) := by
    convert value using 1
    · ext n
      change R (g n) / S (f (g n)) = (R (g n) / S (f (g n)) -
        metricScalarAt StandardCap.metric (u (g n))) + metricScalarAt StandardCap.metric (u (g n))
      ring
    · simp
  refine ⟨f ∘ g,hf.comp hg,u₀,hu₀,StandardCap.one_le_metricScalarAt _,u ∘ g,R ∘ g,
    (fun n => reading (g n)),lim,scalar,?_⟩
  have result := (scale.comp (hf.comp hg).tendsto_atTop).mul scalar
  apply result.congr (fun j => ?_)
  have hS : 0 < S (f (g j)) :=
    pos_of_mul_pos_right (show 0 < B*S (f (g j)) by linarith [lower (f (g j)),hP (f (g j))]) hB.le
  change S (f (g j)) * _ * (R (g j) / S (f (g j))) = _
  field_simp [hS.ne']
  rfl

end RicciFlow.Book.NeckTrace

noncomputable section
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Surgery DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open Set Filter GC.LongTime GC.LongTime.Ch12 RicciFlow.Book.CanonicalRadius RicciFlow.Book.NeckTrace
open scoped Topology Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Book.SurgeryCapHistory

universe u
variable {P₀ : OrientedThreeStage.{u}} {g₀ : P₀.Metric} {Fs : GC.Interface.RawSurgery P₀ g₀}

/-- The terminal scalar in this record is evaluated at an actual point
of the physical ball whose trace was born at the recorded surgery. -/
def Reading (s : RegularSlice Fs.observation) (z : s.stage.Carrier) (C : ℝ)
    (fixed : StaticCapScaffold) (k : ℕ) (S Δ drift R : ℝ) (u : ThreeSpace) : Prop :=
  let H := (sliceHistoryR_O3 Fs s).toHistory
  let last := Fin.last H.eventCount
  let slab := sliceSlabR_O3 Fs s
  let G := slab.restrictIncoming le_rfl slab.lt le_rfl
  CapReading H last G (slab.endpointTerminalLimitMetric _) (footprint Fs s z C) fixed k
    (height Fs s z) S Δ drift R u

set_option maxHeartbeats 1000000 in
/-- On any given sequence of late regular observations, the alternative
retains every time limit and identifies the limiting terminal scalar at
the actual failed points with the scalar of the initial standard cap. -/
theorem regular_history_with_cap_scalar {δ : ℝ → ℝ}
    (Hp : GC.LongTime.AnalyticSurgeryProfile Fs δ) (Ctime : ℝ≥0) (hP2 : P2_O2 Hp Ctime)
    (hP5 : P5_O3 Hp) (sl : ℕ → RegularSlice Fs.observation)
    (z : ∀ n, (sl n).stage.Carrier) (ℓ : ℕ → ℝ) (radius : ∀ n, 0 < ℓ n)
    (late : Tendsto (fun n => (sl n).time) atTop atTop)
    (small : Tendsto ℓ atTop (𝓝 0)) {A : ℝ} (hA : 0 < A)
    (scale : Tendsto (fun n => height Fs (sl n) (z n) * (ℓ n) ^ 2) atTop (𝓝 A))
    (below : Tendsto (fun n => (Hp.parameters.neckRadius (sl n).time ^ 2)⁻¹ /
      height Fs (sl n) (z n)) atTop (𝓝 0)) :
    let P := fun n => height Fs (sl n) (z n)
    ∃ phi : ℝ → ℝ, AdmissiblePinchingFunction phi ∧ ∃ B : ℝ, 0 < B ∧
      ((∃ k : ℕ, ∃ f : ℕ → ℕ, StrictMono f ∧
        (∀ j, Unbroken Fs (sl (f j)) (z (f j)) Hp.C2 Ctime k phi) ∧
        Tendsto (fun j => (theta (testConstant Ctime k) / (3 * P (f j))) / (ℓ (f j)) ^ 2)
          atTop (𝓝 (theta (testConstant Ctime k) / (3 * A)))) ∨
      ∃ σ ∈ Icc (2 * A / (5 * B)) (12 * A), ∃ f k : ℕ → ℕ, StrictMono f ∧ StrictMono k ∧
        ∃ S Δ drift R : ℕ → ℝ, ∃ u : ℕ → ThreeSpace, ∃ u₀ : ThreeSpace,
        ‖u₀‖ ≤ StandardCap.transitionEnd ∧ 1 ≤ metricScalarAt StandardCap.metric u₀ ∧
        (∀ j, Reading (sl (f j)) (z (f j)) Hp.C2 Hp.parameters.fixed (k j)
          (S j) (Δ j) (drift j) (R j) (u j)) ∧
        Tendsto u atTop (𝓝 u₀) ∧
        Tendsto (fun j => S j * (ℓ (f j)) ^ 2) atTop (𝓝 σ) ∧
        Tendsto (fun j => P (f j) * Δ j) atTop (𝓝 0) ∧ Tendsto (fun j => S j * Δ j) atTop (𝓝 0) ∧
        Tendsto (fun j => Δ j / (ℓ (f j)) ^ 2) atTop (𝓝 0) ∧ Tendsto drift atTop (𝓝 0) ∧
        Tendsto (fun j => R j / S j) atTop (𝓝 (metricScalarAt StandardCap.metric u₀)) ∧
        Tendsto (fun j => R j * (ℓ (f j)) ^ 2) atTop (𝓝 (σ * metricScalarAt StandardCap.metric u₀))) := by
  intro P
  obtain ⟨phi,adm,B,hB,common | ⟨σ,hσ,f,k,hf,hk,S,Δ,drift,caps,raw,sc,pa,sa,da,freeze⟩⟩ :=
    regular_history_subsequence Hp Ctime hP2 hP5 sl z ℓ radius late small hA scale below
  · exact ⟨phi,adm,B,hB,Or.inl common⟩
  let H := fun j => (sliceHistoryR_O3 Fs (sl (f j))).toHistory
  let last := fun j => Fin.last (H j).eventCount
  let slab := fun j => sliceSlabR_O3 Fs (sl (f j))
  let G := fun j => (slab j).restrictIncoming le_rfl (slab j).lt le_rfl
  let L := fun j => (slab j).endpointTerminalLimitMetric ((H j).stage (last j))
  let K := fun j => footprint Fs (sl (f j)) (z (f j)) Hp.C2
  have positive (j : ℕ) : 0 < P (f j) := by
    obtain ⟨p,e,rec,x,_,hl,path,b,v,_,_,_,_,_,_,_,hs,_,_⟩ := caps j
    have a : 0 < S j := hs ▸ (rec.static b).neck.scale_pos
    linarith [(raw j).2.2]
  obtain ⟨g,hg,u₀,hu₀,hR₀,u,R,read,point,RS,Rell⟩ :=
    limiting_scalar_of_actual_cap_births H last _ G L K Hp.parameters.fixed hk hB positive
      (fun j => (raw j).2.1) freeze sc caps
  refine ⟨phi,adm,B,hB,Or.inr ⟨σ,hσ,f ∘ g,k ∘ g,hf.comp hg,hk.comp hg,S ∘ g,Δ ∘ g,
    drift ∘ g,R,u,u₀,hu₀,hR₀,read,point,sc.comp hg.tendsto_atTop,pa.comp hg.tendsto_atTop,
    sa.comp hg.tendsto_atTop,da.comp hg.tendsto_atTop,freeze.comp hg.tendsto_atTop,RS,Rell⟩⟩

end RicciFlow.Book.SurgeryCapHistory

/-!
# Where a drifting terminal scalar is attained in a local pointed limit
-/
set_option autoImplicit false
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Book.NeckTrace

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- A point in a smaller target ball has a preimage in one compact source
ball, even when it varies with the row. Its observed scalar limit is a
scalar of the fixed limiting metric. -/
theorem scalar_at_tracked_limit_point (X : PointedRiemannianSeq.{u, 0, 0} ThreeModel)
    {f : ℕ → ℕ} (L : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
    (F : PointedRiemannianConvergenceMaps X L f) (C : MetricConvergenceData F)
    (canonical : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    {b : ℝ} (hb : 0 < b)
    (compact : IsCompact (riemannianClosedBallOf L.metric L.basepoint (2 * b / 3)))
    (i : ℕ → ℕ) (hi : StrictMono i) (y : ∀ n, (X.obj (f (i n))).M)
    (inside : ∀ᶠ n in atTop, y n ∈ riemannianClosedBallOf (X.obj (f (i n))).metric
      (X.obj (f (i n))).basepoint (b / 4))
    {s : ℝ} (observed : Tendsto (fun n => metricScalarAt (X.obj (f (i n))).metric (y n))
      atTop (𝓝 s)) :
    ∃ p ∈ riemannianClosedBallOf L.metric L.basepoint (2 * b / 3),
      metricScalarAt L.metric p = s ∧ ∃ g : ℕ → ℕ, StrictMono g ∧
      ∃ z : ℕ → L.M, Tendsto z atTop (𝓝 p) ∧
      (∀ᶠ n in atTop, z n ∈ F.source (i (g n)) ∧ F.map (i (g n)) (z n) = y (g n)) := by
  let _ : MetrizableSpace L.M := Manifold.metrizableSpace ThreeModel L.M
  let K := riemannianClosedBallOf L.metric L.basepoint (2 * b / 3)
  have href (n) : (C.domain n).referenceMetric = (C.domain n).limitMetric := by rw [canonical]; rfl
  obtain ⟨N,bound⟩ := KappaSolutions.exists_pointed_full_ambient_quadratic_control
    C href K compact (1 / 2) (by norm_num)
  let z := fun n => (F.partialDiffeomorph (i n)).symm (y n)
  have capture : ∀ᶠ n in atTop, z n ∈ K ∧ z n ∈ F.source (i n) ∧ F.map (i n) (z n) = y n := by
    filter_upwards [inside,hi.tendsto_atTop.eventually_ge_atTop N] with n hy hn
    have source := (bound (i n) hn).1
    have endmap := F.basepoint_map (i n)
    rw [← endmap] at hy
    have contains :=
      DifferentialGeometry.PartialDiffeomorph.closedBall_subset_image_closedBall_of_metric_lower
      L.metric (X.obj (f (i n))).metric (F.partialDiffeomorph (i n)) L.basepoint
      (R := 2 * b / 3) (L := 2) (r := b / 4) (by positivity) (by norm_num) (by linarith)
      compact source (fun w hw v => ?_) hy
    · obtain ⟨w,hw,same⟩ := contains
      have src : w ∈ (F.partialDiffeomorph (i n)).source := source hw
      have inv : z n = w := by
        dsimp only [z]
        rw [← same]
        exact (F.partialDiffeomorph (i n)).left_inv src
      rw [inv]
      exact ⟨hw,src,same⟩
    · have low := (abs_le.mp ((bound (i n) hn).2 w hw v)).1
      have pos := metric_inner_self_nonneg L.metric w v
      change L.metric.inner w v v ≤ (2:ℝ)^2 * (X.obj (f (i n))).metric.inner (F.map (i n) w)
        (mfderiv ThreeModel ThreeModel (F.map (i n)) w v)
        (mfderiv ThreeModel ThreeModel (F.map (i n)) w v)
      nlinarith
  obtain ⟨p,hp,g,hg,lim⟩ :=
    compact.tendsto_subseq' ((capture.mono fun _ h => h.1).frequently)
  have diff : Tendsto (fun n => metricScalarAt (X.obj (f (i n))).metric (y n) -
      metricScalarAt L.metric (z n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,uniform⟩ := KappaSolutions.pointedScalar_uniform_on_compact_of_canonical_domains
      C canonical K compact ε hε
    filter_upwards [capture,hi.tendsto_atTop.eventually_ge_atTop N] with n h hn
    simpa only [Real.dist_eq, sub_zero,← h.2.2] using (uniform (i n) hn).2 _ h.1
  have twice := observed.sub diff
  have zg : Tendsto (fun n => metricScalarAt L.metric (z n)) atTop (𝓝 s) := by
    change Tendsto (fun n => _ - (_ - _)) atTop (𝓝 (s - 0)) at twice
    simpa only [sub_sub_cancel, sub_zero] using twice
  have limit := (metricScalar_smooth L.metric).continuous.continuousAt.tendsto.comp lim
  refine ⟨p,hp,tendsto_nhds_unique limit (zg.comp hg.tendsto_atTop),
    g,hg,z ∘ g,lim,?_⟩
  exact hg.tendsto_atTop.eventually (capture.mono (fun _ h => h.2))

/-- The tested physical radius eventually occupies less than one quarter
of the height-independent second patch in endpoint units. -/
theorem capture_radius_for_recent_births {P ℓ : ℕ → ℝ} {A C : ℝ} (hA : 0 < A) (hC : 0 < C)
    (radius : ∀ n, 0 < ℓ n) (scale : Tendsto (fun n => P n * (ℓ n) ^ 2) atTop (𝓝 A)) :
    ∀ᶠ n in atTop, (ℓ n)⁻¹ * (1 / (64 * C * Real.sqrt (P n))) <
      (1 / (8 * C * Real.sqrt (3 * A))) / 4 := by
  have sq : Real.sqrt (3 * A) < 2 * Real.sqrt A := by
    nlinarith [Real.sq_sqrt hA.le,Real.sq_sqrt (show 0 ≤ 3 * A by positivity),
      Real.sqrt_nonneg (3 * A),Real.sqrt_pos.mpr hA]
  have gap : 1 / (64 * C * Real.sqrt A) < (1 / (8 * C * Real.sqrt (3 * A))) / 4 := by
    rw [div_div]
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith [mul_lt_mul_of_pos_left sq hC]
  have cont := (Real.continuous_sqrt.tendsto A).comp scale
  have rate := (tendsto_const_nhds (x := (1:ℝ))).div (cont.const_mul (64 * C))
    (show 64 * C * Real.sqrt A ≠ 0 by positivity)
  filter_upwards [rate.eventually (eventually_lt_nhds gap)] with n fit
  change 1 / (64 * C * Real.sqrt (P n * (ℓ n) ^ 2)) < _ at fit
  rw [Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (radius n).le] at fit
  simpa only [one_div, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm] using fit

end RicciFlow.Book.NeckTrace

noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open scoped Topology Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Book.NeckTrace

universe u

/-- The second pointed sequence consists of the actual closed stages with
their original marks and the metric divided by the square of the chosen length. -/
def endpointStages (S : ℕ → OrientedThreeStage.{u}) (g : ∀ n, (S n).Metric)
    (z : ∀ n, (S n).Carrier) (ℓ : ℕ → ℝ) (hℓ : ∀ n, 0 < ℓ n) :
    PointedRiemannianSeq.{u, 0, 0} ThreeModel where
  obj n := { M := (S n).Carrier, basepoint := z n,
             metric := scaleMetric ((ℓ n) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hℓ n))) (g n) }

end RicciFlow.Book.NeckTrace

noncomputable section
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Surgery DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open Set Filter GC.LongTime GC.LongTime.Ch12 RicciFlow.Book.NeckTrace
open scoped Topology Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Book.SurgeryCapHistory

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {P₀ : OrientedThreeStage.{u}} {g₀ : P₀.Metric} {Fs : GC.Interface.RawSurgery P₀ g₀}

/-- A specified physical point has the actual recorded cap-coordinate origin. -/
def TracedMark (s : RegularSlice Fs.observation) (y : s.stage.Carrier)
    (S Δ : ℝ) (u : ThreeSpace) : Prop :=
  let H := (sliceHistoryR_O3 Fs s).toHistory
  let last := Fin.last H.eventCount
  ∃ (p : CutoffParameters) (j : Fin H.eventCount) (rec : GeometricCutoffRecord H j p),
    ∃ hl : j.succ ≤ last, ∃ path : BackwardPointTrace H j.succ last hl y,
    ∃ (b : (H.event j).RetainedBoundaryIndex) (v : ThreeBall) (w : standardCapWindow p.modelRadius),
    let chart := rec.static b
    w.val = u ∧ chart.window w = path.point j.succ le_rfl hl ∧
    path.point j.succ le_rfl hl = chart.inclusion (chart.witness.cap v) ∧
    S = chart.neck.scale ∧ Δ = s.time - H.time j.succ

/-- The point returned by a cap reading is on the genuine terminal stage
and its scalar is computed in that stage's smooth metric. -/
theorem Reading.actual_point {s : RegularSlice Fs.observation} {z : s.stage.Carrier} {C : ℝ}
    {fixed : StaticCapScaffold} {k : ℕ} {S Δ drift R : ℝ} {u : ThreeSpace}
    (reading : Reading s z C fixed k S Δ drift R u) :
    ∃ y ∈ riemannianBallOf ((sliceSlabR_O3 Fs s).flow.base.metric s.time) z
      (1 / (64 * C * Real.sqrt (height Fs s z))),
      metricScalarAt ((sliceSlabR_O3 Fs s).flow.base.metric s.time) y = R ∧ TracedMark s y S Δ u := by
  obtain ⟨p,j,rec,x,hx,hl,path,b,v,w,_,_,_,_,_,realPoint,born,coord,sc,age,eqR,_⟩ := reading
  refine ⟨x.val,hx,?_,⟨p,j,rec,hl,path,b,v,w,coord.symm,realPoint,born,sc,age⟩⟩
  let slab := sliceSlabR_O3 Fs s
  let G := slab.restrictIncoming le_rfl slab.lt le_rfl
  exact (metricScalarAt_restrictOpen (slab.flow.base.metric s.time) G.terminalRegularOpen x).symm.trans
    eqR.symm

set_option maxHeartbeats 1000000 in
/-- On the exact comparison subsequence of the second pointed limit, either
the terminal ball has a fixed material past or the standard-cap scalar is
attained by this very smooth limiting metric at a point in a smaller ball. -/
theorem history_on_given_smooth_limit {δ : ℝ → ℝ}
    (Hp : GC.LongTime.AnalyticSurgeryProfile Fs δ) (Ctime : ℝ≥0) (hP2 : P2_O2 Hp Ctime)
    (hP5 : P5_O3 Hp) (sl : ℕ → RegularSlice Fs.observation) (z : ∀ n, (sl n).stage.Carrier)
    (ℓ : ℕ → ℝ) (radius : ∀ n, 0 < ℓ n)
    (late : Tendsto (fun n => (sl n).time) atTop atTop) (small : Tendsto ℓ atTop (𝓝 0))
    {A : ℝ} (hA : 0 < A)
    (scale : Tendsto (fun n => height Fs (sl n) (z n) * (ℓ n) ^ 2) atTop (𝓝 A))
    (below : Tendsto (fun n => (Hp.parameters.neckRadius (sl n).time ^ 2)⁻¹ /
      height Fs (sl n) (z n)) atTop (𝓝 0)) :
    let g := fun n => (sliceSlabR_O3 Fs (sl n)).flow.base.metric (sl n).time
    let X := endpointStages (fun n => (sl n).stage) g z ℓ radius
    let b := 1 / (8 * Hp.C2 * Real.sqrt (3 * A))
    ∀ (f : ℕ → ℕ), StrictMono f → ∀ (L : PointedRiemannianManifold.{u,0,0} ThreeModel)
      (F : PointedRiemannianConvergenceMaps X L f) (D : MetricConvergenceData F),
      (∀ n, D.domain n = CanonicalMetricCompactness.canonicalSourceData F n) →
      IsCompact (riemannianClosedBallOf L.metric L.basepoint (2 * b / 3)) →
      ∃ phi : ℝ → ℝ, AdmissiblePinchingFunction phi ∧ ∃ B : ℝ, 0 < B ∧
      ((∃ k : ℕ, ∃ i : ℕ → ℕ, StrictMono i ∧ ∀ j,
        Unbroken Fs (sl (f (i j))) (z (f (i j))) Hp.C2 Ctime k phi) ∨
      ∃ σ ∈ Icc (2 * A / (5 * B)) (12 * A), ∃ u₀ : ThreeSpace,
        ‖u₀‖ ≤ StandardCap.transitionEnd ∧ 1 ≤ metricScalarAt StandardCap.metric u₀ ∧
        ∃ p ∈ riemannianClosedBallOf L.metric L.basepoint (2 * b / 3),
        metricScalarAt L.metric p = σ * metricScalarAt StandardCap.metric u₀ ∧
        ∃ i k : ℕ → ℕ, StrictMono i ∧ StrictMono k ∧ ∃ S Δ drift R : ℕ → ℝ,
        ∃ u : ℕ → ThreeSpace, ∃ w : ℕ → L.M, Tendsto w atTop (𝓝 p) ∧
        (∀ᶠ j in atTop, w j ∈ F.source (i j) ∧
          F.map (i j) (w j) ∈ riemannianBallOf (g (f (i j))) (z (f (i j)))
            (1 / (64 * Hp.C2 * Real.sqrt (height Fs (sl (f (i j))) (z (f (i j)))))) ∧
          metricScalarAt (g (f (i j))) (F.map (i j) (w j)) = R j ∧
          TracedMark (sl (f (i j))) (F.map (i j) (w j)) (S j) (Δ j) (u j)) ∧
        (∀ j, Reading (sl (f (i j))) (z (f (i j))) Hp.C2 Hp.parameters.fixed (k j)
          (S j) (Δ j) (drift j) (R j) (u j)) ∧ Tendsto u atTop (𝓝 u₀) ∧
        Tendsto (fun j => S j * (ℓ (f (i j))) ^ 2) atTop (𝓝 σ) ∧
        Tendsto (fun j => S j * Δ j) atTop (𝓝 0) ∧
        Tendsto (fun j => R j / S j) atTop (𝓝 (metricScalarAt StandardCap.metric u₀))) := by
  intro g X b f hf L F D can compact
  have cpos := zero_lt_one.trans_le Hp.C2_ge_one
  obtain ⟨phi,adm,B,hB,common | ⟨σ,hσ,i,k,hi,hk,S,Δ,drift,R,u,u₀,bounded,positive,
    read,coord,sc,_,age,_,_,cap,Rlim⟩⟩ :=
    regular_history_with_cap_scalar Hp Ctime hP2 hP5 (fun n => sl (f n)) (fun n => z (f n))
      (ℓ ∘ f) (fun n => radius (f n)) (late.comp hf.tendsto_atTop) (small.comp hf.tendsto_atTop)
      hA (scale.comp hf.tendsto_atTop) (below.comp hf.tendsto_atTop)
  · obtain ⟨k,i,hi,all,_⟩ := common
    exact ⟨phi,adm,B,hB,Or.inl ⟨k,i,hi,all⟩⟩
  choose y inball result birth using fun n => (read n).actual_point
  let j := f ∘ i
  have E := capture_radius_for_recent_births hA cpos radius scale
  have inside : ∀ᶠ n in atTop, y n ∈ riemannianClosedBallOf (X.obj (j n)).metric
      (X.obj (j n)).basepoint (b / 4) := by
    filter_upwards [(hf.comp hi).tendsto_atTop.eventually E] with n fit
    let s := (1 / (64 * Hp.C2 * Real.sqrt (height Fs (sl (j n)) (z (j n)))))
    let Q := ((ℓ (j n)) ^ 2)⁻¹
    have hQ : 0 < Q := inv_pos.mpr (sq_pos_of_pos (radius _))
    have hy : y n ∈ riemannianClosedBallOf (g (j n)) (z (j n)) s :=
      (show riemannianEDistOf _ _ _ < _ from inball n).le
    have scaled : y n ∈ riemannianClosedBallOf (scaleMetric Q hQ (g (j n))) (z (j n))
        (Real.sqrt Q * s) := by
      rw [riemannianClosedBallOf_scaleMetric (I := ThreeModel) Q hQ (g (j n)) (z (j n)) s]
      exact hy
    change y n ∈ riemannianClosedBallOf (scaleMetric Q hQ (g (j n))) (z (j n)) (b / 4)
    apply riemannianClosedBallOf_mono _ _ _ scaled
    simpa only [Q,Real.sqrt_inv,Real.sqrt_sq (radius _).le] using fit.le
  have rs : Tendsto (fun n => metricScalarAt (X.obj (j n)).metric (y n))
      atTop (𝓝 (σ * metricScalarAt StandardCap.metric u₀)) := by
    apply Rlim.congr (fun n => ?_)
    change R n * (ℓ (j n)) ^ 2 = metricScalarAt (scaleMetric ((ℓ (j n)) ^ 2)⁻¹
      (inv_pos.mpr (sq_pos_of_pos (radius _))) (g (j n))) (y n)
    have actualR : metricScalarAt (g (j n)) (y n) = R n := result n
    rw [metricScalarAt_scaleMetric,actualR]
    simp [mul_comm]
  have hb : 0 < b := by dsimp only [b]; positivity
  obtain ⟨p,hp,scalar,l,hl,w,point,images⟩ :=
    scalar_at_tracked_limit_point X L F D can hb compact i hi y inside rs
  refine ⟨phi,adm,B,hB,Or.inr ⟨σ,hσ,u₀,bounded,positive,p,hp,scalar,i ∘ l,k ∘ l,
    hi.comp hl,hk.comp hl,S ∘ l,Δ ∘ l,drift ∘ l,R ∘ l,u ∘ l,w,point,?_,(fun n => read (l n)),
    coord.comp hl.tendsto_atTop,sc.comp hl.tendsto_atTop,age.comp hl.tendsto_atTop,
    cap.comp hl.tendsto_atTop⟩⟩
  filter_upwards [images] with n hn
  dsimp only [Function.comp_apply]
  rw [hn.2]
  exact ⟨hn.1,inball _,result _,birth _⟩

end RicciFlow.Book.SurgeryCapHistory
