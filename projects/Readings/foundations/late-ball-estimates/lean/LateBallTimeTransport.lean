/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.RicciLowerMetricComparison
import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
import DifferentialGeometry.Geometry.Metric.LocalMetricBallContainment
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Composition
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.NoncollapseLocalization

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

/-! # Following a tangent vector under near-hyperbolic expansion

In Kleiner–Lott 88.1(c) the defect of an expanding Einstein metric is small
on a common smooth spatial region. Integration uses only the Ricci equation
there. Distances compared below are the actual ambient distances of the two slices.
-/

noncomputable section

open Set Bundle Function Filter
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.LateBall

open Geometry.Curvature Geometry.Metric Geometry.Riemannian

private theorem weighted_metric_deriv {m : ℝ → ℝ} {s m' k : ℝ} (hs : 0 < s)
    (hm : HasDerivAt m m' s) :
    HasDerivAt (fun r : ℝ => r ^ (-k) * m r)
      (s ^ (-k - 1) * (s * m' - k * m s)) s := by
  have h := (Real.hasDerivAt_rpow_const (p := -k) (Or.inl hs.ne')).mul hm
  convert h using 1
  rw [show s ^ (-k) = s ^ (-k - 1) * s by
    rw [← Real.rpow_add_one hs.ne', sub_add_cancel]]
  ring

private theorem weighted_metric_cont {m : ℝ → ℝ} {a b k : ℝ} (ha : 0 < a)
    (hm : ContinuousOn m (Icc a b)) :
    ContinuousOn (fun s : ℝ => s ^ (-k) * m s) (Icc a b) := by
  apply ContinuousOn.mul _ hm
  intro s hs
  have hd := Real.hasDerivAt_rpow_const (p := -k) (Or.inl (ha.trans_le hs.1).ne')
  exact hd.continuousAt.continuousWithinAt

private theorem metric_between_powers {m m' : ℝ → ℝ} {a b l u : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hm : ContinuousOn m (Icc a b))
    (hderiv : ∀ s ∈ Ioo a b, HasDerivAt m (m' s) s)
    (hODE : ∀ s ∈ Ioo a b, l * m s ≤ s * m' s ∧ s * m' s ≤ u * m s) :
    (b / a) ^ l * m a ≤ m b ∧ m b ≤ (b / a) ^ u * m a := by
  have hmono : MonotoneOn (fun s : ℝ => s ^ (-l) * m s) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (f' := fun s => s ^ (-l - 1) * (s * m' s - l * m s)) (weighted_metric_cont ha hm)
    · intro s hs
      rw [interior_Icc] at hs
      exact (weighted_metric_deriv (ha.trans hs.1) (hderiv s hs)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact mul_nonneg (Real.rpow_nonneg (ha.trans hs.1).le _) (sub_nonneg.mpr (hODE s hs).1)
  have hanti : AntitoneOn (fun s : ℝ => s ^ (-u) * m s) (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (f' := fun s => s ^ (-u - 1) * (s * m' s - u * m s)) (weighted_metric_cont ha hm)
    · intro s hs
      rw [interior_Icc] at hs
      exact (weighted_metric_deriv (ha.trans hs.1) (hderiv s hs)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (ha.trans hs.1).le _)
        (sub_nonpos.mpr (hODE s hs).2)
  have hlow := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hupp := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hb := ha.trans_le hab
  simp only [Real.rpow_neg ha.le, Real.rpow_neg hb.le] at hlow hupp
  rw [Real.div_rpow hb.le ha.le, Real.div_rpow hb.le ha.le]
  constructor
  · calc
      b ^ l / a ^ l * m a = b ^ l * ((a ^ l)⁻¹ * m a) := by ring
      _ ≤ b ^ l * ((b ^ l)⁻¹ * m b) :=
        mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg hb.le _)
      _ = m b := by rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hb _).ne', one_mul]
  · calc
      m b = b ^ u * ((b ^ u)⁻¹ * m b) := by
        rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hb _).ne', one_mul]
      _ ≤ b ^ u * ((a ^ u)⁻¹ * m a) :=
        mul_le_mul_of_nonneg_left hupp (Real.rpow_nonneg hb.le _)
      _ = b ^ u / a ^ u * m a := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : RealTimeInterval}

private local instance lateBallC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

/-- At a fixed tangent vector the deviation of 2t Ric + g from zero controls
the distortion between two positive times. The Ricci form here belongs to the
actual solution. No Ricci bound is assumed at another point. -/
theorem metric_comparison_of_einstein_defect
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) {a b ξ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular) (x : M) (v : TangentSpace I x)
    (hdefect : ∀ s ∈ Ioo a b,
      |2 * s * S.ricciAt s x (vec2 v v) + (S.base.metric s).inner x v v| ≤
        ξ * (S.base.metric s).inner x v v) :
    (b / a) ^ (1 - ξ) * (S.base.metric a).inner x v v ≤ (S.base.metric b).inner x v v ∧
    (S.base.metric b).inner x v v ≤ (b / a) ^ (1 + ξ) * (S.base.metric a).inner x v v := by
  have hcont : ContinuousOn (fun s : ℝ => (S.base.metric s).inner x v v) D.carrier := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hS.smoothMetric.metricTensor_cont.eval_continuous
      (P := {s : ℝ // s ∈ D.carrier}) (τ := Subtype.val) (b := fun _ => x)
      continuous_subtype_val (fun p => p.2) continuous_const
      (v := fun i _ => vec2 v v i) (fun _ => continuous_const)
  apply metric_between_powers (m' := fun s => -2 * S.ricciAt s x (vec2 v v))
    ha hab (hcont.mono hslab)
  · intro s hs
    exact metricDerivAt (I := I) S hS ⟨s, hreg hs⟩ x v v
  · intro s hs
    obtain ⟨hl, hu⟩ := abs_le.mp (hdefect s hs)
    constructor <;> linarith

/-- On a smooth region of a flow the pointwise defect controls two different
ambient balls. Late points close to the mark stay inside the old controlled
region, and an earlier inner ball fits inside the later ball. -/
theorem ambient_ball_buffers_of_einstein_defect [RegularSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (p : M)
    {a b R r ξ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R)
    (hrR : r ≤ R)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hdefect : ∀ x ∈ riemannianClosedBallOf (S.base.metric a) p R, ∀ s ∈ Ioo a b,
      einsteinDefectNorm (S.base.metric s) s x ≤ ξ) :
    let l := (b / a) ^ (1 - ξ)
    let u := (b / a) ^ (1 + ξ)
    riemannianBallOf (S.base.metric b) p (R / (2 * Real.sqrt l⁻¹)) ⊆
        riemannianBallOf (S.base.metric a) p R ∧
      riemannianBallOf (S.base.metric a) p r ⊆
        riemannianBallOf (S.base.metric b) p (Real.sqrt u * r) := by
  dsimp only
  let g := S.base.metric a
  let h := S.base.metric b
  let l := (b / a) ^ (1 - ξ)
  let u := (b / a) ^ (1 + ξ)
  have hl : 0 < l := Real.rpow_pos_of_pos (div_pos (ha.trans_le hab) ha) _
  have hu : 0 < u := Real.rpow_pos_of_pos (div_pos (ha.trans_le hab) ha) _
  have hmet (x) (hx : x ∈ riemannianClosedBallOf g p R) (v : TangentSpace I x) :
      l * g.inner x v v ≤ h.inner x v v ∧ h.inner x v v ≤ u * g.inner x v v :=
    metric_comparison_of_einstein_defect S hS ha hab hslab hreg x v fun s hs =>
      (abs_einstein_defect_diagonal_le (S.base.metric s) s x v).trans
        (mul_le_mul_of_nonneg_right (hdefect x hx s hs) (metric_inner_self_nonneg _ x v))
  constructor
  · apply riemannianEDistOf_ball_subset_of_local_quad g h p p hR (inv_pos.mpr hl)
    · rw [riemannianEDistOf_self, ENNReal.ofReal_pos]
      positivity
    · intro x hx v
      calc
        g.inner x v v = l⁻¹ * (l * g.inner x v v) := by
          rw [← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmet x hx.le v).1 (inv_pos.mpr hl).le
  · intro y hy
    have hyR := riemannianBallOf_mono g p hrR hy
    let Φ : PartialDiffeomorph I I M M ∞ := PartialDiffeomorph.refl M
    have hd := Perelman.KappaSolutions.edistOf_map_le_of_metric_upper_on_ball g h Φ p y hR
      (Real.sqrt_pos.mpr hu) (Set.subset_univ _) (fun x hx v => ?_) hyR
    · exact hd.trans_lt (by
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hu)).ne'
          ENNReal.ofReal_ne_top hy)
    · simp only [Φ, PartialDiffeomorph.refl, PartialEquiv.refl_coe, mfderiv_id,
        Real.sq_sqrt hu.le]
      exact (hmet x hx v).2

open Integral.Measure MeasureTheory

/-- At late time the old inner ball, carried along its worldlines, still
supplies at least its original volume to the new test ball. This is a
comparison of the Riemannian volume measures of the actual two metrics. -/
theorem volume_buffer_of_einstein_defect [RegularSpace M] [SigmaCompactSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (p : M)
    {a b R r ξ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) (hrR : r ≤ R)
    (hξ : ξ ≤ 1) (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hdefect : ∀ x ∈ riemannianClosedBallOf (S.base.metric a) p R, ∀ s ∈ Ioo a b,
      einsteinDefectNorm (S.base.metric s) s x ≤ ξ) :
    riemannianVolumeMeasure I M (S.base.metric a) (riemannianBallOf (S.base.metric a) p r) ≤
      riemannianVolumeMeasure I M (S.base.metric b) (riemannianBallOf (S.base.metric b) p
        (Real.sqrt ((b / a) ^ (1 + ξ)) * r)) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hsmall := (ambient_ball_buffers_of_einstein_defect S hS p ha hab hR hrR
    hslab hreg hdefect).2
  have hmeasure := Geometry.Measure.riemannianVolumeMeasure_apply_le_of_inner_le
    (S.base.metric b) (S.base.metric a) (C := 1) zero_lt_one
    (isOpen_riemannianBallOf (S.base.metric a) p r).measurableSet (fun x hx v => ?_)
  · simpa only [one_pow, Real.sqrt_one, ENNReal.ofReal_one, one_mul] using
      (hmeasure.trans (mul_le_mul' le_rfl (measure_mono hsmall)))
  · have hxd : riemannianEDistOf (S.base.metric a) p x < ENNReal.ofReal R :=
      riemannianBallOf_mono (S.base.metric a) p hrR hx
    have hxR : x ∈ riemannianClosedBallOf (S.base.metric a) p R := hxd.le
    have hmetric := (metric_comparison_of_einstein_defect S hS ha hab hslab hreg x v
      (fun s hs => (abs_einstein_defect_diagonal_le (S.base.metric s) s x v).trans
        (mul_le_mul_of_nonneg_right (hdefect x hxR s hs)
          (metric_inner_self_nonneg (S.base.metric s) x v)))).1
    rw [one_mul]
    apply le_trans _ hmetric
    exact le_mul_of_one_le_left (metric_inner_self_nonneg (S.base.metric a) x v)
      (Real.one_le_rpow ((one_le_div ha).mpr hab) (sub_nonneg.mpr hξ))

end DifferentialGeometry.PDE.RicciFlow.LateBall

end
