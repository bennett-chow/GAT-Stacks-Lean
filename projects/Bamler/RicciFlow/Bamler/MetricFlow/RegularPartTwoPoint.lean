/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPart
import RicciFlow.Bamler.MetricFlow.TwoPointFlow

/-!
# The two-point flow has no regular points

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Definition 9.11
applied to the two-point metric flow `X_{C,D}` of Example 3.50 (`MetricFlow.twoPoint`): every
slice is the two-point set `{-D/2, D/2}` and the backward kernels mix the two points. This is the
witness that Definition 9.11 has teeth.

Let `x` be a point of `X_{C,D}` over an interval `I` with at least two times, and suppose a
regular chart `φ` passes through `x`.
- The chart manifold `M'` injects into a two-point slice, so it is finite, while a nonempty
  manifold of positive dimension is infinite. So `dim M' = 0`.
- On a `0`-dimensional manifold every Laplacian vanishes (the trace on the zero tangent space), so
  condition (4) forces every bounded heat flow to be constant in time along `φ`.
- The odd heat flow `u_t(±D/2) = ±exp(-C(t - t₀)/D²)` (`twoPointOddHeatFlow`) has
  `|u_t| = exp(-C(t - t₀)/D²)`, strictly decreasing in `t`. On a left-open subinterval of the
  chart interval this contradicts (4).

Main results: `not_isRegularPoint_twoPoint`, `regularPart_twoPoint_eq_empty`.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel
open Bamler.TwoPointFlow
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow

variable {C D : ℝ} {hC : ConstantCondition C} {hD : 0 < D}

/-- The odd heat flow of the two-point flow, `u_t(±D/2) = ±exp(-C(t - t₀)/D²)`, over any set of
times: the backward kernel multiplies the odd part by `2 w - 1 = exp(-C(t - s)/D²)`. -/
def twoPointOddHeatFlow (C D : ℝ) (hC : ConstantCondition C) (hD : 0 < D) (t₀ : ℝ)
    (J : Set ℝ) : (twoPoint C D hC hD J).HeatFlow where
  value t y := Real.exp (-(C * ((t : ℝ) - t₀)) / D ^ 2) * ((y : ℝ) / (D / 2))
  integrable s t hst _ := by
    have := (twoPoint C D hC hD J).markov s t hst
    exact Integrable.of_finite
  reproduction s t hst x := by
    change _ = ∫ y, _ ∂TwoPointFlow.kernel C D ((t : ℝ) - s) x
    rw [integral_kernel hC.pos.le (sub_nonneg.mpr hst), coe_swap, weight]
    have hexp : Real.exp (-(C * ((t : ℝ) - t₀)) / D ^ 2) =
        Real.exp (-(C * ((t : ℝ) - s)) / D ^ 2) * Real.exp (-(C * ((s : ℝ) - t₀)) / D ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring

/-- The odd heat flow has absolute value `exp(-C(t - t₀)/D²)`. -/
theorem abs_twoPointOddHeatFlow_value (t₀ : ℝ) {J : Set ℝ} (t : J) (y : TwoPointFlow.Slice D) :
    |(twoPointOddHeatFlow C D hC hD t₀ J).value t y| =
      Real.exp (-(C * ((t : ℝ) - t₀)) / D ^ 2) := by
  change |Real.exp _ * ((y : ℝ) / (D / 2))| = _
  rw [abs_mul, Real.abs_exp, abs_div, abs_coe, abs_of_pos hD, abs_of_pos (by linarith : 0 < D / 2),
    div_self (by linarith : D / 2 ≠ 0), mul_one]

/-- On a regular chart of dimension `0` every Laplacian vanishes: the tangent spaces are zero. -/
theorem RegularChart.laplacianAt_eq_zero {I : Set ℝ} {F : MetricFlow I} (φ : F.RegularChart)
    (h : φ.dim = 0) (G : MetricConnectionFamily (I := 𝓡 φ.dim) (M := φ.Carrier) ℝ) (t : ℝ)
    (f : φ.Carrier → ℝ) (y : φ.Carrier) : laplacianAt G t f y = 0 := by
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 φ.dim) y) = 0 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)) = 0
    rw [finrank_euclideanSpace_fin, h]
  have : Subsingleton (TangentSpace (𝓡 φ.dim) y) := Module.finrank_zero_iff.mp hdim
  simp only [laplacianAt, laplacian, divergence]
  rw [Subsingleton.elim (G.connection t (gradientFun (G.metric t) f) y).toLinearMap 0, map_zero]

/-- A nonempty manifold modelled on `ℝⁿ`, `n ≥ 1`, is infinite. -/
private theorem infinite_of_dim_ne_zero {I : Set ℝ} {F : MetricFlow I} (φ : F.RegularChart)
    (h : φ.dim ≠ 0) (p : φ.Carrier) : Infinite φ.Carrier := by
  have : Nontrivial (EuclideanSpace ℝ (Fin φ.dim)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero h)
  let e := chartAt (EuclideanSpace ℝ (Fin φ.dim)) p
  have hinf : e.target.Infinite :=
    infinite_of_mem_nhds (e p) (e.open_target.mem_nhds (e.map_source (mem_chart_source _ p)))
  have himg : (e.symm '' e.target).Infinite := hinf.image (e.symm_source ▸ e.symm.injOn)
  exact Set.infinite_univ_iff.mp (himg.mono (subset_univ _))

/-- **The two-point flow has no regular points** (journal Definition 9.11 applied to
Example 3.50). Over an interval `I` with at least two times, no point of `X_{C,D}` is regular. -/
theorem not_isRegularPoint_twoPoint {I : Set ℝ} (hI : I.OrdConnected)
    (x : (twoPoint C D hC hD I).SpaceTime) (hx2 : ∃ s ∈ I, s ≠ (x.time : ℝ)) :
    ¬ (twoPoint C D hC hD I).IsRegularPoint x := by
  rintro ⟨φ, hφ, p₀, hp₀⟩
  -- the chart manifold is finite, hence `0`-dimensional
  have hfin : Finite φ.Carrier := Finite.of_injective _ (φ.injective_slice p₀.2)
  have hdim : φ.dim = 0 := by
    by_contra h
    have := infinite_of_dim_ne_zero φ h p₀.1
    exact not_finite φ.Carrier
  -- two distinct times `a < b` of the chart interval
  have hxt : (x.time : ℝ) ∈ φ.times := φ.time_mem_times_of_mem_range ⟨p₀, hp₀⟩
  obtain ⟨s, hs, hsx⟩ := hx2
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b, a ∈ φ.times ∧ b ∈ φ.times ∧ a < b := by
    rcases lt_or_gt_of_ne hsx with hlt | hgt
    · obtain ⟨r, -, hr, hrx⟩ :=
        exists_lt_mem_of_mem_nhdsWithin hI hφ subset_rfl x.time.2 hs hlt
      exact ⟨r, x.time, hr, hxt, hrx⟩
    · obtain ⟨r, -, hr, hxr⟩ :=
        exists_gt_mem_of_mem_nhdsWithin hI hφ subset_rfl x.time.2 hs hgt
      exact ⟨x.time, r, hxt, hr, hxr⟩
  -- the left-open subinterval `(a, b)` and the odd heat flow on it
  have hJ : Ioo a b ⊆ φ.times := fun t ht =>
    φ.ordConnected_times.out ha hb (Ioo_subset_Icc_self ht)
  have hJl : ∀ t ∈ Ioo a b, ∃ r ∈ Ioo a b, r < t := fun t ht =>
    ⟨(a + t) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith [ht.1]⟩
  let u : ((twoPoint C D hC hD I).restrict (hJ.trans φ.times_subset)).HeatFlow :=
    twoPointOddHeatFlow C D hC hD a (Ioo a b)
  have hu : ∃ K : ℝ, ∀ t y, |u.value t y| ≤ K := ⟨1, fun t y => by
    refine (abs_twoPointOddHeatFlow_value (hC := hC) (hD := hD) a t y).trans_le ?_
    refine Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg D))
    exact neg_nonpos.mpr (mul_nonneg hC.pos.le (sub_nonneg.mpr t.2.1.le))⟩
  let v : ℝ → φ.Carrier → ℝ := fun t y =>
    if ht : t ∈ Ioo a b then u.value ⟨t, ht⟩ (φ.slice ⟨t, hJ ht⟩ y) else 0
  set c := (2 * a + b) / 3 with hc
  set d := (a + 2 * b) / 3 with hd
  have hcJ : c ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hdJ : d ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hcd : c < d := by linarith
  have hheat := φ.heat (Ioo a b) hJ ordConnected_Ioo hJl u hu v
    (fun t ht y => dite_eq_left ht) c hcJ d hdJ hcd.le
  -- along `p₀.1` the pulled-back heat flow is constant on `[c, d]`
  set f : ℝ → ℝ := fun t => v t p₀.1 with hf
  have hfc : ContinuousOn f (Icc c d) :=
    hheat.jointCont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht => ⟨ht, mem_univ _⟩
  have hfd : ∀ t ∈ Ioo c d, HasDerivAt f 0 t := fun t ht => by
    have h := hheat.equation t ht p₀.1
    rwa [φ.laplacianAt_eq_zero hdim, zero_mul, add_zero] at h
  obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hcd hfc hfd
  have hfeq : f d = f c := by
    have h := hξ.symm
    rw [div_eq_zero_iff, sub_eq_zero] at h
    exact h.resolve_right (by linarith)
  -- but its absolute value `exp(-C(t - a)/D²)` is strictly decreasing
  have habs : ∀ t (ht : t ∈ Ioo a b), |f t| = Real.exp (-(C * (t - a)) / D ^ 2) := fun t ht => by
    simp only [hf, v, dite_eq_left ht]
    exact abs_twoPointOddHeatFlow_value a ⟨t, ht⟩ _
  have hlt : Real.exp (-(C * (d - a)) / D ^ 2) < Real.exp (-(C * (c - a)) / D ^ 2) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg (mul_lt_mul_of_pos_left
      (by linarith) hC.pos)) (by positivity))
  rw [← habs d hdJ, ← habs c hcJ, hfeq] at hlt
  exact lt_irrefl _ hlt

/-- **The regular part of the two-point flow is empty** over every interval with at least two
times; its singular part is everything. -/
theorem regularPart_twoPoint_eq_empty {I : Set ℝ} (hI : I.OrdConnected) (hI2 : I.Nontrivial) :
    (twoPoint C D hC hD I).regularPart = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨s, hs, hsx⟩ := hI2.exists_ne x.time
  exact not_isRegularPoint_twoPoint hI x ⟨s, hs, hsx⟩ hx

theorem singularPart_twoPoint_eq_univ {I : Set ℝ} (hI : I.OrdConnected) (hI2 : I.Nontrivial) :
    (twoPoint C D hC hD I).singularPart = univ := by
  rw [singularPart, regularPart_twoPoint_eq_empty hI hI2, compl_empty]

end Bamler.MetricFlow

end
