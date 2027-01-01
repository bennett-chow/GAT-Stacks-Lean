/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmetric
import DifferentialGeometry.Geometry.Exponential.GaussLemma.Framed

/-! # Smoothness from pointwise metric equality -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry

open scoped BoundedContinuousFunction

/-- Only the two tensors in the given tangent slots at one time.
No continuity assumption on the map or its derivative is included. -/
def nativeDiscPointIsometry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Type*} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℝ, F) ∞ U]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℝ, F) ∞ V]
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) U) (h : SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (i : U → V) : Prop :=
  ∀ (x : U) (v w : TangentSpace 𝓘(ℝ, F) x),
    g.inner x v w = h.inner (i x)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x w)

/-- Recover smoothness of the proper identification directly from
pointwise metric equality in equal positive finite dimensions. -/
def nativeDiscMarkingPointderivContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [Nontrivial F] {U : Type*} [TopologicalSpace U] [ChartedSpace F U]
    [IsManifold 𝓘(ℝ, F) ∞ U] [T2Space U] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℝ, F) ∞ V] [T2Space V]
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) U) (h : SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (i : U → V), Function.Injective i → nativeDiscPointIsometry g h i →
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ i

section Radial

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma radial_descent {r s : ℝ → ℝ} {d e a : ℝ}
    (hr : HasDerivAt r d 0) (hs : HasDerivAt s e 0)
    (hd : 0 < d) (he : |e| ≤ d) (ha : 0 ≤ a) (ha' : a < 1) (c : ℝ) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), r t + a * |s t - c| < r 0 + a * |s 0 - c| := by
  have h := hr.tendsto_slope_zero_left.sub
    (tendsto_const_nhds (x := a) |>.mul hs.tendsto_slope_zero_left.abs)
  have hp : 0 < d - a * |e| :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_left he ha).trans_lt (mul_lt_of_lt_one_left hd ha'))
  filter_upwards [h.eventually (lt_mem_nhds hp), self_mem_nhdsWithin] with t ht ht'
  change t < 0 at ht'
  simp only [zero_add, smul_eq_mul, abs_mul, abs_of_neg (inv_lt_zero.mpr ht')] at ht
  have hl : r t - r 0 + a * |s t - s 0| < 0 := by
    apply neg_of_mul_pos_right _ (inv_lt_zero.mpr ht').le
    linarith only [ht]
  have htri : |s t - c| ≤ |s t - s 0| + |s 0 - c| := abs_sub_le _ _ _
  linarith only [hl, mul_le_mul_of_nonneg_left htri ha]

variable [FiniteDimensional ℝ F]

/-- Compare radii near the center using a two-sided cone. The
competitor need only be differentiable along one path per point. -/
private lemma radius_compare (r s : F → ℝ) (hr : r 0 = 0) (hs : s 0 = 0)
    (h : ∀ᶠ y in 𝓝 (0 : F), ContinuousAt r y ∧ ContinuousAt s y ∧
      (y ≠ 0 → 0 < r y ∧ ∃ (v : F) (e : ℝ), |e| ≤ r y ∧
        HasDerivAt (fun t : ℝ => r (y + t • v)) (r y) 0 ∧
        HasDerivAt (fun t : ℝ => s (y + t • v)) e 0)) :
    ∀ᶠ x in 𝓝 (0 : F), s x ≤ r x := by
  obtain ⟨R, hR, hb⟩ := _root_.Metric.mem_nhds_iff.mp h
  let B := _root_.Metric.closedBall (0 : F) (R / 2)
  let A := _root_.Metric.ball (0 : F) (R / 2)
  have hb' : B ⊆ _root_.Metric.ball (0 : F) R :=
    _root_.Metric.closedBall_subset_ball (half_lt_self hR)
  have hA : (0 : F) ∈ A := _root_.Metric.mem_ball_self (half_pos hR)
  have hc : IsCompact B := isCompact_closedBall _ _
  have hrc : ContinuousOn r B := fun _ hy => (hb (hb' hy)).1.continuousWithinAt
  have hsc : ContinuousOn s B := fun _ hy => (hb (hb' hy)).2.1.continuousWithinAt
  obtain ⟨b, hp, he⟩ := (hc.diff _root_.Metric.isOpen_ball).exists_forall_le'
    (hrc.mono sdiff_subset) (a := 0) fun y hy =>
      ((hb (hb' hy.1)).2.2 (fun h0 => hy.2 (h0.symm ▸ hA))).1
  filter_upwards [_root_.Metric.isOpen_ball.mem_nhds hA,
    h.self_of_nhds.1.eventually (gt_mem_nhds (hr.trans_lt hp))] with x hx hx'
  have hxB : x ∈ B := _root_.Metric.ball_subset_closedBall hx
  by_contra! hbad
  have hx0 : x ≠ 0 := by rintro rfl; exact (hr.trans hs.symm).not_lt hbad
  have hpos := ((hb (hb' hxB)).2.2 hx0).1
  obtain ⟨a, hax, ha⟩ := exists_between ((div_lt_one (hpos.trans hbad)).mpr hbad)
  have ha₀ := (div_pos hpos (hpos.trans hbad)).trans hax
  let P := fun y => r y + a * |s y - s x|
  have heq : P x = r x := by simp [P]
  have hP : ContinuousOn P B :=
    hrc.add (continuousOn_const.mul (hsc.sub continuousOn_const).abs)
  obtain ⟨y, hy, hm⟩ := hc.exists_isMinOn_mem_subset (s := A) hP hxB (by
    intro z hz
    rw [heq]
    exact (hx'.trans_le (he z hz)).trans_le
      (le_add_of_nonneg_right (mul_nonneg ha₀.le (abs_nonneg _))))
  have hy0 : y ≠ 0 := by
    rintro rfl
    have h₀ : P 0 = a * s x := by
      simp only [P, hr, hs, zero_add, zero_sub, abs_neg, abs_of_pos (hpos.trans hbad)]
    exact ((div_lt_iff₀ (hpos.trans hbad)).mp hax).not_ge
      (h₀.symm.trans_le ((hm hxB).trans_eq heq))
  obtain ⟨hd, v, e, h₁, h₂, h₃⟩ :=
    (hb (hb' (_root_.Metric.ball_subset_closedBall hy))).2.2 hy0
  have ht : Tendsto (fun t : ℝ => y + t • v) (𝓝[<] 0) (𝓝 y) := by
    simpa using! ((continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => y + t • v)).continuousWithinAt
        (x := 0) (s := Iio (0 : ℝ))).tendsto
  obtain ⟨t, hti, hlt⟩ := ((ht.eventually (_root_.Metric.isOpen_ball.eventually_mem hy)).and
    (radial_descent h₂ h₃ hd h₁ ha₀.le ha (s x))).exists
  exact (hm (_root_.Metric.ball_subset_closedBall hti)).not_gt
    (by simpa only [zero_smul, add_zero, P] using hlt)

omit [FiniteDimensional ℝ F] in
private lemma norm_direction {f : ℝ → F} {w : F}
    (h : HasDerivAt f w 0) (hne : f 0 ≠ 0) :
    HasDerivAt (fun t => ‖f t‖) (inner ℝ (f 0) w / ‖f 0‖) 0 := by
  have hd := h.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
  simpa only [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
    using hd

omit [FiniteDimensional ℝ F] in
private lemma direction (x v : F) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using! (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)

omit [FiniteDimensional ℝ F] in
private lemma norm_along {f : F → F} {x : F} (hf : DifferentiableAt ℝ f x)
    (hne : f x ≠ 0) (v : F) :
    HasDerivAt (fun t : ℝ => ‖f (x + t • v)‖)
      (inner ℝ (f x) (fderiv ℝ f x v) / ‖f x‖) 0 := by
  have hd := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (direction x v) (by simp)
  simpa only [Function.comp_apply, zero_smul, add_zero] using
    norm_direction hd (by simpa using hne)

omit [FiniteDimensional ℝ F] in
private lemma radial_linear (f : F → F) (h0 : f 0 = 0)
    (h : ∀ᶠ x in 𝓝 (0 : F), DifferentiableAt ℝ f x ∧ fderiv ℝ f x x = f x) :
    f =ᶠ[𝓝 0] (fderiv ℝ f 0 : F → F) := by
  obtain ⟨R, hR, hb⟩ := _root_.Metric.mem_nhds_iff.mp h
  filter_upwards [_root_.Metric.ball_mem_nhds (0 : F) (half_pos hR)] with x hx
  rw [_root_.Metric.mem_ball, dist_zero_right] at hx
  let q := fun t : ℝ => t⁻¹ • f (t • x)
  have dt (t : ℝ) : HasDerivAt (fun u : ℝ => u • x) x t := by
    simpa using (hasDerivAt_id' t).smul_const x
  have hz (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 2) : HasDerivAt q 0 t := by
    have hu : t • x ∈ _root_.Metric.ball (0 : F) R := by
      rw [_root_.Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le]
      linarith only [hx, mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg x)]
    obtain ⟨hd, he⟩ := hb hu
    have hq := ((hasDerivAt_id' t).inv ht.1.ne').smul (hd.hasFDerivAt.comp_hasDerivAt t (dt t))
    rw [_root_.map_smul] at he
    change HasDerivAt q (t⁻¹ • fderiv ℝ f (t • x) x + (-1 / t ^ 2) • f (t • x)) t at hq
    conv at hq => arg 2; rhs; rhs; rw [← he]
    rw [smul_smul, ← add_smul, show t⁻¹ + -1 / t ^ 2 * t = 0 by
      have := ht.1.ne'
      field_simp
      ring, zero_smul] at hq
    exact hq
  have he : q =ᶠ[𝓝[>] (0 : ℝ)] fun _ => f x := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with t ht
    have hc := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu => (hz u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hz u hu).deriv) ht (show (1 : ℝ) ∈ Ioo 0 2 by constructor <;> norm_num)
    simpa [q] using hc
  have hh := (h.self_of_nhds.1.hasFDerivAt.comp_hasDerivAt_of_eq 0 (dt 0)
    (by simp)).tendsto_slope_zero_right
  have ht : Tendsto q (𝓝[>] 0) (𝓝 (fderiv ℝ f 0 x)) := by
    simpa only [Function.comp_apply, zero_add, zero_smul, h0, sub_zero] using hh
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' he.symm) ht

private lemma radial_match (f : F → F) (h0 : f 0 = 0)
    (h : ∀ᶠ x in 𝓝 (0 : F), DifferentiableAt ℝ f x ∧ (x ≠ 0 → f x ≠ 0) ∧
      let D := fderiv ℝ f x
      ∃ v : F, D v = f x ∧ inner ℝ x v = inner ℝ (f x) (D x) ∧
        |inner ℝ (f x) (D x)| ≤ ‖f x‖ * ‖x‖ ∧
        (‖f x‖ = ‖x‖ → inner ℝ (f x) (D x) = ‖x‖ ^ 2 → D x = f x)) :
    f =ᶠ[𝓝 0] (fderiv ℝ f 0 : F → F) := by
  have h₀ : ‖f 0‖ = 0 := by rw [h0, norm_zero]
  have h₁ : ∀ᶠ x in 𝓝 (0 : F), ‖x‖ ≤ ‖f x‖ := by
    refine radius_compare (fun x => ‖f x‖) (fun x => ‖x‖) h₀ norm_zero ?_
    filter_upwards [h] with x hx
    obtain ⟨hd, hn, v, hv, he, hc, _⟩ := hx
    refine ⟨hd.continuousAt.norm, continuousAt_id.norm, fun hne =>
      ⟨norm_pos_iff.mpr (hn hne), v, inner ℝ x v / ‖x‖, ?_, ?_, ?_⟩⟩
    · rw [abs_div, abs_norm, div_le_iff₀ (norm_pos_iff.mpr hne), he]
      exact hc
    · have ht := norm_along hd (hn hne) v
      rw [hv, real_inner_self_eq_norm_sq, sq, mul_div_cancel_right₀ _
        (norm_ne_zero_iff.mpr (hn hne))] at ht
      exact ht
    · simpa using norm_direction (direction x v) (by simpa using hne)
  have h₂ : ∀ᶠ x in 𝓝 (0 : F), ‖f x‖ ≤ ‖x‖ := by
    refine radius_compare (fun x => ‖x‖) (fun x => ‖f x‖) norm_zero h₀ ?_
    filter_upwards [h] with x hx
    obtain ⟨hd, hn, _, _, _, hc, _⟩ := hx
    refine ⟨continuousAt_id.norm, hd.continuousAt.norm, fun hne =>
      ⟨norm_pos_iff.mpr hne, x, _, ?_, ?_, norm_along hd (hn hne) x⟩⟩
    · rw [abs_div, abs_norm, div_le_iff₀ (norm_pos_iff.mpr (hn hne)), mul_comm]
      exact hc
    · have ht := norm_direction (direction x x) (by simpa using hne)
      rw [zero_smul, add_zero, real_inner_self_eq_norm_sq, sq,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hne)] at ht
      exact ht
  have he : (fun x => ‖f x‖ ^ 2) =ᶠ[𝓝 0] fun x => ‖x‖ ^ 2 := by
    filter_upwards [h₁, h₂] with x hx hy using congrArg (· ^ 2) (hy.antisymm hx)
  apply radial_linear f h0
  filter_upwards [h, h₁, h₂, he.eventuallyEq_nhds] with x hx ha hb hc
  obtain ⟨hd, _, _, _, _, _, hv⟩ := hx
  refine ⟨hd, hv (hb.antisymm ha) ?_⟩
  have hh := hd.hasFDerivAt.norm_sq.congr_of_eventuallyEq hc.symm
  have heq := DFunLike.congr_fun (hh.unique (hasStrictFDerivAt_norm_sq x).hasFDerivAt) x
  simp only [two_smul] at heq
  change inner ℝ (f x) (fderiv ℝ f x x) + inner ℝ (f x) (fderiv ℝ f x x) =
    inner ℝ x x + inner ℝ x x at heq
  rw [real_inner_self_eq_norm_sq] at heq
  linarith only [heq]

open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {U : Type*} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℝ, F) ∞ U]
variable {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℝ, F) ∞ V]

private lemma gaussian_chart [T2Space U] (g : SmoothRiemannianMetric 𝓘(ℝ, F) U) (p : U) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) F U ∞, 0 ∈ e.source ∧ e 0 = p ∧
      ∀ᶠ x in 𝓝 (0 : F), ∀ w : F,
        g.inner (e x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) e x x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) e x w) =
          inner ℝ x w := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let A := normalFrame g p
  let W : Set F := A ⁻¹' expDomain g p
  have hw : IsOpen W := (isOpen_expDomain g p).preimage A.continuous
  have hw₀ : (0 : F) ∈ W := by
    change normalFrame g p 0 ∈ expDomain g p
    rw [_root_.map_zero]
    exact zero_mem_expDomain g p
  have hd : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (framedExpMap g p) W :=
    fun _ hx => (contMDiffAt_framedExpMap g p hx).contMDiffWithinAt
  have hD : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (framedExpMap g p) (0 : F) = A.toContinuousLinearMap := by
    rw [mfderiv_framedExpMap g p hw₀, _root_.map_zero]
    have hcomp := congrArg (fun D : F →L[ℝ] F => D.comp A.toContinuousLinearMap)
      (mfderiv_expMap_at_zero g p)
    simpa only [ContinuousLinearMap.id_comp] using! hcomp
  have h₀ := (contMDiffAt_framedExpMap g p hw₀).mdifferentiableAt (by decide)
  obtain ⟨e, he, ha⟩ :=
    isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv (framedExpMap g p)
      hd hw 0 hw₀ A (hD ▸ h₀.hasMFDerivAt)
  refine ⟨e, he, ?_, ?_⟩
  · rw [← ha he, framedExpMap_apply, _root_.map_zero, expMap_zero]
  have hag : (⇑e) =ᶠ[𝓝 0] framedExpMap g p :=
    (e.open_source.eventually_mem he).mono fun _ hx => (ha hx).symm
  filter_upwards [hw.eventually_mem hw₀, hag.eventuallyEq_nhds] with x hx hg
  intro w
  have hm : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) e x : F →L[ℝ] F) =
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (framedExpMap g p) x := hg.mfderiv_eq
  let G : U → F →L[ℝ] F →L[ℝ] ℝ := fun t => g.inner t
  change G (e x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) e x x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) e x w) = _
  erw [congrArg G hg.self_of_nhds, hm]
  exact gauss_lemma_framedExpMap g p w hx

omit [FiniteDimensional ℝ F] in
private lemma radial_pair (h : SmoothRiemannianMetric 𝓘(ℝ, F) V) (q : V)
    (A D : F →L[ℝ] F) (x y : F) (ha : Function.Injective A) (hd : Function.Surjective D)
    (hb : ∀ w, h.inner q (A y) (A w) = inner ℝ y w)
    (hc : ∀ w, h.inner q (A (D x)) (A (D w)) = inner ℝ x w) :
    ∃ v : F, D v = y ∧ inner ℝ x v = inner ℝ y (D x) ∧
      |inner ℝ y (D x)| ≤ ‖y‖ * ‖x‖ ∧
      (‖y‖ = ‖x‖ → inner ℝ y (D x) = ‖x‖ ^ 2 → D x = y) := by
  obtain ⟨v, hv⟩ := hd y
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · rw [← hc, hv, ← hb]
    exact h.symm q _ _
  · have hp := h.abs_metric_inner_le_sqrt_metric_quadratic q (A y) (A (D x))
    rwa [hb, hb, hc, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hp
  intro hn hi
  apply ha
  by_contra hne
  have hp : 0 < h.inner q (A (D x) - A y) (A (D x) - A y) :=
    h.pos q _ (sub_ne_zero.mpr hne)
  erw [map_sub (h.inner q), _root_.sub_apply, map_sub, map_sub, h.symm q (A (D x)) (A y),
    hb, hc, hb, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, hi] at hp
  linarith only [hp]

omit [FiniteDimensional ℝ F] in
private lemma point_mdifferentiable [Nontrivial F]
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) U) (h : SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (i : U → V) (hi : nativeDiscPointIsometry g h i) (p : U) :
    MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) i p ∧
      Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i p) := by
  have hin : Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i p) := by
    intro v w he
    by_contra hne
    have hp : 0 < g.inner p (v - w) (v - w) := g.pos p _ (sub_ne_zero.mpr hne)
    rw [hi p, map_sub, he, sub_self, _root_.map_zero] at hp
    exact lt_irrefl _ hp
  refine ⟨?_, hin⟩
  by_contra hn
  rw [mfderiv_zero_of_not_mdifferentiableAt hn] at hin
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  exact hv (hin (a₁ := v) (a₂ := 0) rfl)

private lemma radial_coordinates [Nontrivial F]
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) U) (h : SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (i : U → V) (hi : nativeDiscPointIsometry g h i)
    (e : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) F U ∞)
    (a : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) F V ∞)
    (f : F → F) (x : F) (he : x ∈ e.source) (ha : f x ∈ a.source)
    (hf : DifferentiableAt ℝ f x) (heq : (⇑a) ∘ f =ᶠ[𝓝 x] i ∘ e)
    (h₁ : ∀ w : F, g.inner (e x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) e x x)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) e x w) = inner ℝ x w)
    (h₂ : ∀ w : F, h.inner (a (f x)) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) a (f x) (f x))
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) a (f x) w) = inner ℝ (f x) w) :
    let D := fderiv ℝ f x
    ∃ v : F, D v = f x ∧ inner ℝ x v = inner ℝ (f x) (D x) ∧
      |inner ℝ (f x) (D x)| ≤ ‖f x‖ * ‖x‖ ∧
      (‖f x‖ = ‖x‖ → inner ℝ (f x) (D x) = ‖x‖ ^ 2 → D x = f x) := by
  let A : F →L[ℝ] F := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) a (f x)
  let B : F →L[ℝ] F := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) e x
  let C : F →L[ℝ] F := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i (e x)
  intro D
  let hA := (a.isLocalDiffeomorphAt _ _ _ ha).mfderivToContinuousLinearEquiv (by decide)
  let hB := (e.isLocalDiffeomorphAt _ _ _ he).mfderivToContinuousLinearEquiv (by decide)
  obtain ⟨hC, hCi⟩ := point_mdifferentiable g h i hi (e x)
  have hd : A.comp D = C.comp B := by
    have hl := heq.mfderiv_eq (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, F))
    rw [mfderiv_comp x (a.mdifferentiableAt (by decide) ha) hf.mdifferentiableAt,
      mfderiv_comp x hC (e.mdifferentiableAt (by decide) he), mfderiv_eq_fderiv] at hl
    exact hl
  have hD : Function.Injective D := by
    intro v w hvw
    have heq' : (A.comp D) v = (A.comp D) w := congrArg A hvw
    rw [hd] at heq'
    exact hB.injective (hCi heq')
  refine radial_pair h (a (f x)) A D x (f x) hA.injective
    (LinearMap.surjective_of_injective hD) h₂ ?_
  intro w
  let H : V → F →L[ℝ] F →L[ℝ] ℝ := fun y => h.inner y
  change H ((⇑a ∘ f) x) ((A.comp D) x) ((A.comp D) w) = _
  rw [heq.self_of_nhds, hd]
  exact (hi (e x) (B x) (B w)).symm.trans (h₁ w)

end Radial

/-- In two framed normal charts the two radii satisfy the cone
comparison in both directions. Differentiating their equality forces
linearity on each short ray, with the derivative at its center. -/
theorem native_disc_marking_pointderiv : nativeDiscMarkingPointderivContract := by
  intro F _ _ _ _ U _ _ _ _ V _ _ _ _ g h i hin hi p
  obtain ⟨e, he, hep, h₁⟩ := gaussian_chart g p
  obtain ⟨a, ha, hap, h₂⟩ := gaussian_chart h (i p)
  let f := (⇑a.symm) ∘ i ∘ e
  have hi' := fun y => (point_mdifferentiable g h i hi y).1
  have ha₀ : i (e 0) ∈ a.target := by rw [hep, ← hap]; exact a.map_source ha
  have hf₀ : f 0 = 0 := by
    change a.symm (i (e 0)) = 0
    rw [hep, ← hap]
    exact a.left_inv ha
  have he₀ : ∀ᶠ x in 𝓝 (0 : F), x ∈ e.source := e.open_source.eventually_mem he
  have hi₀ : ∀ᶠ x in 𝓝 (0 : F), i (e x) ∈ a.target :=
    ((hi' (e 0)).continuousAt.comp (e.mdifferentiableAt (by decide) he).continuousAt).eventually
      (a.open_target.eventually_mem ha₀)
  have heq : (⇑a) ∘ f =ᶠ[𝓝 0] i ∘ e := hi₀.mono fun _ hx => a.right_inv hx
  have hd : ∀ᶠ x in 𝓝 (0 : F), DifferentiableAt ℝ f x := by
    filter_upwards [he₀, hi₀] with x hx hy
    exact ((a.symm.mdifferentiableAt (by decide) hy).comp x
      ((hi' _).comp x (e.mdifferentiableAt (by decide) hx))).differentiableAt
  have hlin : f =ᶠ[𝓝 0] (fderiv ℝ f 0 : F → F) := by
    have ht : Tendsto f (𝓝 0) (𝓝 0) := by
      simpa only [hf₀] using hd.self_of_nhds.continuousAt.tendsto
    apply radial_match f hf₀
    filter_upwards [he₀, hi₀, hd, heq.eventuallyEq_nhds, h₁, ht.eventually h₂]
      with x hx hy hz hu h₃ h₄
    refine ⟨hz, ?_, radial_coordinates g h i hi e a f x hx (a.map_target hy) hz hu h₃ h₄⟩
    intro hn hz'
    apply hn
    apply e.toPartialEquiv.injOn hx he
    apply hin
    rw [hep, ← hap, ← hz']
    exact hu.self_of_nhds.symm
  have he' : p ∈ e.target := hep ▸ e.map_source he
  have hs := (e.symm.isLocalDiffeomorphAt _ _ _ he').contMDiffAt
  have hz : e.symm p = 0 := by rw [← hep]; exact e.left_inv he
  have hc : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (⇑a ∘ f) 0 := by
    have hf : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ f 0 :=
      (fderiv ℝ f 0).contMDiff.contMDiffAt.congr_of_eventuallyEq hlin
    exact (a.isLocalDiffeomorphAt _ _ _ (hf₀.symm ▸ ha)).contMDiffAt.comp 0 hf
  have hi₁ := hc.congr_of_eventuallyEq heq.symm
  rw [← hz] at hi₁
  apply (hi₁.comp p hs).congr_of_eventuallyEq
  filter_upwards [e.open_target.eventually_mem he'] with y hy
  exact congrArg i (e.right_inv hy).symm

end DifferentialGeometry.PDE.RicciFlow
end
