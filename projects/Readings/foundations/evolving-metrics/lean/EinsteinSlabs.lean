/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Ricci flow with Einstein slices

On a closed time interval the metric equation is needed only in its interior.
The reference tangent vector supplies a positive scalar against which all metric
components can be compared, even at the two endpoints.
-/

noncomputable section
set_option autoImplicit false

namespace RicciFlow.EinsteinSlabs

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

private theorem increment_of_constant_derivative {f : ℝ → ℝ} {s b k : ℝ}
    (hsb : s ≤ b) (hc : ContinuousOn f (Icc s b))
    (hd : ∀ t ∈ Ioo s b, HasDerivAt f k t) :
    f b - f s = k * (b - s) := by
  rcases hsb.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨u, _, hu⟩ := exists_hasDerivAt_eq_slope f (fun _ => k) hlt hc hd
  exact ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).1 hu).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- All Einstein slices of a Ricci flow on one regular open interval are constant
multiples of its last slice. The factor is affine in time and positive even at
the two endpoints. The Einstein coefficient may initially depend on time. -/
theorem metric_of_einstein_slices {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a ≤ b) (hclosed : Icc a b ⊆ D.carrier)
    (hregular : Ioo a b ⊆ D.regular) (p : M) (u : TangentSpace I p) (hu : u ≠ 0)
    (k : ℝ → ℝ) (hein : ∀ t ∈ Icc a b, ∀ (x : M) (v w : TangentSpace I x),
      S.ricciAt t x (vec2 v w) = k t * (S.base.metric t).inner x v w)
    (s : ℝ) (hs : s ∈ Icc a b) :
    ∃ hpos : 0 < 1 - 2 * k b * (s - b),
      S.base.metric s = scaleMetric (1 - 2 * k b * (s - b)) hpos (S.base.metric b) := by
  let G := S.base.metric
  let L := fun t : ℝ => (G t).inner p u u
  have hL (t : ℝ) : 0 < L t := (G t).pos p u hu
  have hcont (x : M) (v w : TangentSpace I x) :
      ContinuousOn (fun t => (G t).inner x v w) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hev := tensor0SFamilyContinuousOnSet.eval_continuous
      (hA := metricTensor_cont_of_metricFamilySmoothOn S.family.metric hS.smoothMetric)
      (P := {s : ℝ // s ∈ Icc a b}) (τ := Subtype.val) (b := fun _ => x)
      continuous_subtype_val (fun t => hclosed t.2) continuous_const
      (v := fun i _ => vec2 v w i) (fun i => continuous_const)
    refine hev.congr ?_
    intro t
    rw [Tensor0SBundle.metricTensorField_apply]
    rfl
  have hflow (t : ℝ) (ht : t ∈ Ioo a b) (x : M) (v w : TangentSpace I x) :
      HasDerivAt (fun q => (G q).inner x v w) (-2 * S.ricciAt t x (vec2 v w)) t :=
    (hS.equation ⟨t, hregular ht⟩ x v w).hasDerivAt (D.regular_mem_nhds (hregular ht))
  have hcoeff (t : ℝ) (ht : t ∈ Ioo a b) (x : M) (v w : TangentSpace I x) :
      HasDerivAt (fun q => (G q).inner x v w) ((-2 * k t) * (G t).inner x v w) t := by
    simpa only [hein t (Ioo_subset_Icc_self ht) x v w, mul_assoc] using hflow t ht x v w
  have hmetric (t : ℝ) (ht : t ∈ Icc a b) :
      G t = scaleMetric (L t / L b) (div_pos (hL t) (hL b)) (G b) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    let f := fun q : ℝ => (G q).inner x v w
    have hc : ContinuousOn (fun q => f q / L q) (Icc t b) :=
      ((hcont x v w).div (hcont p u u) (fun q _ => (hL q).ne')).mono
        (Icc_subset_Icc ht.1 le_rfl)
    have hd (q : ℝ) (hq : q ∈ Ioo t b) : HasDerivAt (fun j => f j / L j) 0 q := by
      have hin : q ∈ Ioo a b := ⟨ht.1.trans_lt hq.1, hq.2⟩
      convert (hcoeff q hin x v w).div (hcoeff q hin p u u) (hL q).ne' using 1
      ring
    have hratio := increment_of_constant_derivative ht.2 hc hd
    rw [zero_mul, sub_eq_zero] at hratio
    rw [scaleMetric_inner]
    change f t = L t / L b * f b
    field_simp [(hL t).ne', (hL b).ne'] at hratio ⊢
    linarith only [hratio]
  have hric (t : ℝ) (ht : t ∈ Icc a b) :
      S.ricciAt t p (vec2 u u) = S.ricciAt b p (vec2 u u) := by
    change metricRicciAt (G t) p (vec2 u u) = metricRicciAt (G b) p (vec2 u u)
    rw [hmetric t ht, metricRicciAt_scaleMetric]
  have hdL (t : ℝ) (ht : t ∈ Ioo s b) :
      HasDerivAt L (-2 * (k b * L b)) t := by
    have hin : t ∈ Ioo a b := ⟨hs.1.trans_lt ht.1, ht.2⟩
    simpa only [hric t (Ioo_subset_Icc_self hin), hein b ⟨hab, le_rfl⟩ p u u] using
      hflow t hin p u u
  have hlinear := increment_of_constant_derivative hs.2
    ((hcont p u u).mono (Icc_subset_Icc hs.1 le_rfl)) hdL
  have hscale : L s / L b = 1 - 2 * k b * (s - b) := by
    apply (div_eq_iff (hL b).ne').2
    linarith only [hlinear]
  have hp := div_pos (hL s) (hL b)
  rw [hscale] at hp
  exact ⟨hp, by simpa only [hscale] using hmetric s hs⟩

end RicciFlow.EinsteinSlabs
