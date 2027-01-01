/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.IntrinsicDerivation
import DifferentialGeometry.Geometry.Metric.Family.TensorNorm
import DifferentialGeometry.Geometry.Operator.CutoffSupport

/-! # Why a thick limiting flow has sectional curvature −¼ at the marked time

The first two sections reproduce the book's metric lemmas used in Figure 1.11.
The last section applies scalar-curvature evolution to the profile of a genuine
smooth Ricci flow and extends the conclusion from a backward cylinder to its
last slice. All declarations outside this file come from the pinned libraries.

Lean 4.35.0-rc3, DifferentialGeometry commit
`10ddf1ae376ca4679fbeca5631e37de9f1a32342`, Mathlib commit
`c55e6e786f49471c72fbddbec5415808896aec1e`.
-/

/-! # The squared norm of trace-free Ricci in dimension three

Subtracting one third of the scalar curvature times the metric removes the trace.
The squared norm of the resulting covariant tensor is the scalar quantity controlled
by Hamilton's pinching estimate.
-/

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The orthogonal trace decomposition for the Ricci tensor of a three-dimensional metric. -/
theorem normSq_traceFreeRicci_three (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (x : M) :
    normSq0S g x 2 (metricRicci g x - (metricScalarAt g x / 3) • metricTensor0S g x) =
      normSq0S g x 2 (metricRicci g x) - (metricScalarAt g x) ^ 2 / 3 := by
  rw [normSq0S_sub_smul_metricTensor0S, hdim]
  change _ - 2 * (_ / 3) * metricScalarAt g x + _ = _
  push_cast
  ring

/-- Zero scalar defect forces the trace-free Ricci tensor itself to vanish at the point. -/
theorem traceFreeRicci_eq_zero_of_defect_eq_zero (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (x : M)
    (h : normSq0S g x 2 (metricRicci g x) - (metricScalarAt g x) ^ 2 / 3 = 0) :
    metricRicci g x - (metricScalarAt g x / 3) • metricTensor0S g x = 0 :=
  (normSq0S_eq_zero_iff g x 2 _).mp ((normSq_traceFreeRicci_three hdim g x).trans h)

end DifferentialGeometry.Geometry.Curvature

/-! # Sectional curvature of a three-dimensional Einstein metric

When the trace-free Ricci tensor vanishes at a point, the three-dimensional
curvature identity gives the numerator of sectional curvature as the scalar
curvature divided by six times the Gram determinant of the spanning pair.
Linear independence makes this determinant positive, so it can be canceled.
-/

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- In dimension three, a point with zero trace-free Ricci tensor has sectional
curvature `R/6` on every two-plane through it. -/
theorem sectionalCurvature_eq_scalar_div_six_of_traceFreeRicci_zero
    (hdim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M) (x : M)
    (hRic : metricRicci g x - (metricScalarAt g x / 3) • metricTensor0S g x = 0)
    (v w : TangentSpace I x) (hvw : LinearIndependent ℝ ![v, w]) :
    Riemannian.sectionalCurvature g x v w = metricScalarAt g x / 6 := by
  have hEin (u z : TangentSpace I x) :
      metricRicciAt g x (vec2 (I := I) u z) = (metricScalarAt g x / 3) * g.inner x u z := by
    have h := congrArg (fun S : Tensor02At (I := I) (M := M) x => S (vec2 (I := I) u z))
      (sub_eq_zero.mp hRic)
    simpa [Tensor0SSpace.smul_apply, metricTensor0S_apply, vec2, smul_eq_mul] using h
  have hden := Riemannian.sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hvw
  rw [Riemannian.sectionalCurvatureDenominator_def] at hden
  rw [Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div]
  apply (div_eq_iff hden.ne').mpr
  rw [pow_two]
  exact metricRm04StdAt_eq_scalar_div_six_of_finrank_eq_three_of_einstein g x hdim hEin v w

end DifferentialGeometry.Geometry.Curvature

/-! # Equality in the expanding scalar-curvature bound

On a smooth Ricci flow, a scalar profile depending only on time near a point
has time derivative twice the squared norm of Ricci there. In dimension three
the profile `-3 / (2 * t)` realizes equality in the trace inequality. The metric
then has sectional curvature `-1 / (4 * t)` at every two-plane at the point.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

/-- If the scalar curvature agrees near a spacetime point with a differentiable
time profile, its derivative there is twice the squared norm of Ricci. -/
theorem two_mul_ricciNormSq_eq_of_scalar_profile
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular) (x : M) {f : ℝ → ℝ} {a : ℝ}
    (hR : (fun p : ℝ × M => S.scalar p.1 p.2) =ᶠ[𝓝 (t, x)] fun p => f p.1)
    (hf : HasDerivAt f a t) :
    2 * normSq0S (S.family.metric t) x 2 (S.ricci t x) = a := by
  have hspace := hR.comp_tendsto
    (show Filter.Tendsto (fun y : M => (t, y)) (𝓝 x) (𝓝 (t, x)) from
      (continuousAt_const.prodMk continuousAt_id).tendsto)
  change S.scalar t =ᶠ[𝓝 x] fun _ => f t at hspace
  have htime := hR.comp_tendsto
    (show Filter.Tendsto (fun u : ℝ => (u, x)) (𝓝 t) (𝓝 (t, x)) from
      (continuousAt_id.prodMk continuousAt_const).tendsto)
  change (fun u => S.scalar u x) =ᶠ[𝓝 t] f at htime
  have hlap : laplacianAt (flowG S) t (S.scalar t) x = 0 :=
    (laplacian_gradient_eq_zero_of_eventuallyEq_const _ _ hspace).1
  have hevol := (scalar_curvature_evolution S hS ⟨t, ht⟩ x).hasDerivAt
    (D.regular_mem_nhds ht)
  simpa only [hlap, zero_add] using hevol.unique (hf.congr_of_eventuallyEq htime)

private theorem expanding_scalar_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => -3 / (2 * u)) (3 / (2 * t ^ 2)) t := by
  apply ((hasDerivAt_const t (-3 : ℝ)).fun_div ((hasDerivAt_id t).const_mul 2)
    (mul_ne_zero (by norm_num) ht.ne')).congr_deriv
  simp
  ring

private theorem curvature_of_expanding_values
    (hdim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M) (x : M) {t : ℝ}
    (hscalar : metricScalarAt g x = -3 / (2 * t))
    (hnorm : 2 * normSq0S g x 2 (metricRicci g x) = 3 / (2 * t ^ 2)) :
    metricRicci g x = (-1 / (2 * t)) • metricTensor0S g x ∧
      ∀ (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
        Riemannian.sectionalCurvature g x v w = -1 / (4 * t) := by
  have hdefect : normSq0S g x 2 (metricRicci g x) - (metricScalarAt g x) ^ 2 / 3 = 0 := by
    rw [hscalar]
    linear_combination (norm := ring_nf) hnorm / 2
  have htf := traceFreeRicci_eq_zero_of_defect_eq_zero hdim g x hdefect
  constructor
  · rw [sub_eq_zero.mp htf, hscalar]
    congr 1
    ring
  · intro v w hvw
    rw [sectionalCurvature_eq_scalar_div_six_of_traceFreeRicci_zero hdim _ x htf v w hvw,
      hscalar]
    ring

/-- On a three-dimensional Ricci flow, the expanding scalar profile on a
spacetime neighborhood forces the Einstein equality and determines sectional
curvature on every tangent two-plane at its center. -/
theorem ricci_and_sectional_of_expanding_scalar
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3) {t : ℝ} (ht : t ∈ D.regular)
    (htpos : 0 < t) (x : M)
    (hR : (fun p : ℝ × M => S.scalar p.1 p.2) =ᶠ[𝓝 (t, x)] fun p => -3 / (2 * p.1)) :
    S.ricci t x = (-1 / (2 * t)) • metricTensor0S (S.family.metric t) x ∧
      ∀ (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
        Riemannian.sectionalCurvature (S.family.metric t) x v w = -1 / (4 * t) := by
  apply curvature_of_expanding_values hdim (S.family.metric t) x hR.eq_of_nhds
  exact two_mul_ricciNormSq_eq_of_scalar_profile S hS ht x hR (expanding_scalar_hasDerivAt htpos)

/-- A backward open cylinder of equality gives the same curvature at its last
slice. The last time need only belong to the flow domain. The Ricci-flow
equation is used strictly before that time. -/
theorem ricci_and_sectional_at_endpoint_of_expanding_scalar
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3) {a t : ℝ} (ha : 0 ≤ a) (hat : a < t)
    (hregular : Set.Ioo a t ⊆ D.regular) (ht : t ∈ D.carrier)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hR : ∀ s ∈ Set.Ioo a t, ∀ y ∈ U, S.scalar s y = -3 / (2 * s)) :
    S.ricci t x = (-1 / (2 * t)) • metricTensor0S (S.family.metric t) x ∧
      ∀ (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
        Riemannian.sectionalCurvature (S.family.metric t) x v w = -1 / (4 * t) := by
  have hpos := ha.trans_lt hat
  have hmem : D.carrier ∈ 𝓝[<] t :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT hat) (hregular.trans D.regular_subset)
  have hleft : 𝓝[<] t ≤ 𝓝[D.carrier] t :=
    le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hmem)
  have hscalar : ContinuousOn (fun s => S.scalar s x) D.carrier :=
    hS.scalarCont.comp (f := fun s : ℝ => (s, x))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs, Set.mem_univ x⟩)
  have hnorm : ContinuousOn (fun s => 2 * normSq0S (S.family.metric s) x 2 (S.ricci s x))
      D.carrier := by
    have hc := continuous_normSq0S_family S.family.metric (fun s y => S.ricci s y)
      hS.smoothMetric.metricTensor_cont hS.ricciCont
    have hcx : Continuous (fun s : D.carrier => (s, x)) := continuous_id.prodMk continuous_const
    have hc' := (hc.comp hcx).const_mul (2 : ℝ)
    exact continuousOn_iff_continuous_domRestrict.mpr hc'
  apply curvature_of_expanding_values hdim (S.family.metric t) x
  · apply tendsto_nhds_unique_of_eventuallyEq ((hscalar t ht).mono_left hleft)
      (expanding_scalar_hasDerivAt hpos).continuousAt.continuousWithinAt
    filter_upwards [Ioo_mem_nhdsLT hat] with s hs using hR s hs x hx
  · have hf : ContinuousAt (fun s : ℝ => 3 / (2 * s ^ 2)) t :=
      continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
        (mul_ne_zero (by norm_num) (pow_ne_zero _ hpos.ne'))
    apply tendsto_nhds_unique_of_eventuallyEq ((hnorm t ht).mono_left hleft) hf.continuousWithinAt
    filter_upwards [Ioo_mem_nhdsLT hat] with s hs
    have hlocal : (fun p : ℝ × M => S.scalar p.1 p.2) =ᶠ[𝓝 (s, x)]
        fun p => -3 / (2 * p.1) :=
      Filter.mem_of_superset (prod_mem_nhds (isOpen_Ioo.mem_nhds hs) (hU.mem_nhds hx))
        (fun p hp => hR p.1 hp.1 p.2 hp.2)
    exact two_mul_ricciNormSq_eq_of_scalar_profile S hS (hregular hs) x hlocal
      (expanding_scalar_hasDerivAt (ha.trans_lt hs.1))

/-- At the marked time of the parabolic rescaling, every plane has curvature −¼. -/
example (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3) {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hregular : Set.Ioo a 1 ⊆ D.regular) (h1 : 1 ∈ D.carrier)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hR : ∀ s ∈ Set.Ioo a 1, ∀ y ∈ U, S.scalar s y = -3 / (2 * s))
    (v w : TangentSpace I x) (hvw : LinearIndependent ℝ ![v, w]) :
    Riemannian.sectionalCurvature (S.family.metric 1) x v w = -(1 / 4 : ℝ) := by
  have h := ricci_and_sectional_at_endpoint_of_expanding_scalar S hS hdim ha ha1
    hregular h1 hU hx hR
  simpa only [mul_one, neg_div] using h.2 v w hvw

end DifferentialGeometry.PDE.RicciFlow
