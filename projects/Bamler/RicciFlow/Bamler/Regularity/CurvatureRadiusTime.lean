/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Comparison.Inverse
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import RicciFlow.Bamler.Regularity.CurvatureRadius
import Mathlib.Topology.Instances.NNReal.Lemmas
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
/-! # Time comparison for the actual two-sided curvature radius

The local fixed-reference ball argument gives an extended squared-radius
estimate with coefficient 2 * (n^2+1). Infinity is retained until the finite
real-valued consequence; every time window uses the original flow carrier.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
universe u
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem closed_ball_capture (g h : SmoothRiemannianMetric I M) (x : M) {R L r : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hr : r < R / L)
    (hcompact : IsCompact (riemannianClosedBallOf g x R))
    (hmetric : ∀ y ∈ riemannianClosedBallOf g x R, ∀ v : TangentSpace I y,
      g.inner y v v ≤ L ^ 2 * h.inner y v v) :
    riemannianClosedBallOf h x r ⊆ riemannianClosedBallOf g x R := by
  let Φ := (Diffeomorph.refl I M ∞).toPartialDiffeomorph
  have hh := PDE.RicciFlow.Perelman.CanonicalNeighborhood.closedBall_subset_image_of_metric_lower
    g h Φ x hR hL hr hcompact (subset_univ _) (by
      intro y hy v
      change g.inner y v v ≤ L ^ 2 *
        h.inner y ((mfderiv I I (id : M → M) y) v) ((mfderiv I I (id : M → M) y) v)
      simpa only [mfderiv_id, ContinuousLinearMap.id_apply] using hmetric y hy v)
  change riemannianClosedBallOf h x r ⊆ id '' riemannianClosedBallOf g x R at hh
  simpa only [image_id] using hh

end DifferentialGeometry

namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Analysis.Parabolic
universe u
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {D : RealTimeInterval}

private theorem time_transfer (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hI : D.carrier.OrdConnected) (hreg : interior D.carrier ⊆ D.regular)
    {x : M} {s t r ρ : ℝ} (hs : s ∈ D.carrier) (ht : t ∈ D.carrier)
    (hr : IsCurvatureRadius S x t r) (hρ : 0 < ρ)
    (htime : ρ ^ 2 + |s - t| ≤ r ^ 2)
    (hspace : ρ * Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * r⁻¹ ^ 2 * |s - t|) < r) :
    IsCurvatureRadius S x s ρ := by
  let L := Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * r⁻¹ ^ 2 * |s - t|)
  have hL : 0 < L := Real.exp_pos _
  have hL1 : 1 ≤ L := Real.one_le_exp_iff.mpr (by positivity)
  have hρr : ρ ≤ r := (le_mul_of_one_le_right hρ.le hL1).trans hspace.le
  obtain ⟨R,hρR,hRr⟩ := exists_between hspace
  have hR : 0 < R := (mul_pos hρ hL).trans hρR
  have hcar : Icc (min s t) (max s t) ⊆ D.carrier := hI.uIcc_subset hs ht
  have hregular : Ioo (min s t) (max s t) ⊆ D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hcar)).trans hreg
  have hst : |s - t| ≤ r ^ 2 := (le_add_of_nonneg_left (sq_nonneg ρ)).trans htime
  have hu (z : ℝ) (hz : z ∈ Icc (min s t) (max s t)) : |z-t| ≤ r ^ 2 := by
    apply le_trans _ hst
    rcases le_total s t with h | h
    · simp only [min_eq_left h,max_eq_right h,mem_Icc] at hz
      rw [abs_of_nonpos (sub_nonpos.mpr hz.2),abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [hz.1]
    · simp only [min_eq_right h,max_eq_left h,mem_Icc] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1),abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [hz.2]
  have hmet (y : M) (hy : y ∈ riemannianClosedBallOf (S.base.metric t) x R)
      (v : TangentSpace I y) :
      (S.base.metric t).inner y v v ≤ L ^ 2 * (S.base.metric s).inner y v v := by
    have hball : riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal r :=
      hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr.1).mpr hRr)
    have hb (z : ℝ) (hz : z ∈ Icc (min s t) (max s t)) :
        normSq0S (S.base.metric z) y 4 (S.base.rm04 z y) ≤ (r⁻¹ ^ 2) ^ 2 := by
      have h := hr.2 z (hcar hz) (hu z hz) y hball
      have he := Real.sq_sqrt (normSq0S_nonneg (S.base.metric z) y 4 (S.base.rm04 z y))
      nlinarith only [h,he,
        Real.sqrt_nonneg (normSq0S (S.base.metric z) y 4 (S.base.rm04 z y)),sq_nonneg (r⁻¹)]
    have hm := (metric_inner_exp_bounds_of_curvature_bound S hS hcar hregular y hb
      ⟨min_le_right _ _,le_max_right _ _⟩ ⟨min_le_left _ _,le_max_left _ _⟩ v).2
    rw [Real.sqrt_sq (sq_nonneg (r⁻¹)), abs_sub_comm t s] at hm
    have he : Real.exp (2 * (Module.finrank ℝ E : ℝ)^2 * (r⁻¹)^2 * |s - t|) = L ^ 2 := by
      dsimp only [L]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rwa [he] at hm
  have hballs := DifferentialGeometry.closed_ball_capture (S.base.metric t) (S.base.metric s) x
    hR hL ((lt_div_iff₀ hL).mpr hρR)
    (Geometry.Metric.isClosed_riemannianClosedBallOf (S.base.metric t) x R).isCompact hmet
  refine ⟨hρ,?_⟩
  intro z hz hzs y hy
  have hyt := hballs (show y ∈ riemannianClosedBallOf (S.base.metric s) x ρ from hy.le)
  have hyt' : riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal r :=
    hyt.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr.1).mpr hRr)
  have hzt : |z-t| ≤ r ^ 2 := (abs_sub_le z s t).trans
    ((add_le_add hzs le_rfl).trans htime)
  exact (hr.2 z hz hzt y hyt').trans
    ((sq_le_sq₀ (inv_nonneg.mpr hr.1.le) (inv_nonneg.mpr hρ.le)).mpr (inv_anti₀ hρ hρr))
end DifferentialGeometry.PDE.RicciFlow

private theorem sqrt_transfer {a h r : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hr : 0 < r)
    (hsmall : 2 * (a + 1) * h < r ^ 2) :
    let ρ := Real.sqrt (r ^ 2 - 2 * (a + 1)*h)
    0 < ρ ∧ ρ ^ 2 + h ≤ r ^ 2 ∧ ρ * Real.exp (a * r⁻¹ ^ 2 * h) < r := by
  intro ρ
  have hsqpos : 0 < r ^ 2 - 2 * (a + 1)*h := sub_pos.mpr hsmall
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hsqpos
  have hρsq : ρ ^ 2 = r ^ 2 - 2 * (a + 1)*h := Real.sq_sqrt hsqpos.le
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  let k := a * r⁻¹ ^ 2 * h
  have hk : k * r ^ 2 = a * h := by
    dsimp only [k]
    field_simp
  have he := Real.add_one_le_exp (-(2 * k))
  have he' := mul_le_mul_of_nonneg_left he hr2.le
  have hstrict : ρ ^ 2 < r ^ 2 * Real.exp (-(2 * k)) := by
    nlinarith only [he',hρsq,hk,hh]
  have hm := mul_lt_mul_of_pos_right hstrict (Real.exp_pos (2 * k))
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hm
  have he2 : Real.exp (2 * k) = (Real.exp k)^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he2, ← mul_pow] at hm
  refine ⟨hρ,?_,?_⟩
  · nlinarith only [hρsq,hh,mul_nonneg ha hh.le]
  · exact (sq_lt_sq₀ (mul_pos hρ (Real.exp_pos k)).le hr.le).mp hm

namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
universe u
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {D : RealTimeInterval}

/-- Squared curvature radii differ by at most a dimensional multiple of time. -/
theorem curvatureRadius_sq_le_sq_add_time (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hI : D.carrier.OrdConnected) (hreg : interior D.carrier ⊆ D.regular)
    {s t : ℝ} (hs : s ∈ D.carrier) (ht : t ∈ D.carrier) (x : M) :
    curvatureRadius S x t ^ 2 ≤ curvatureRadius S x s ^ 2 +
      ENNReal.ofReal (2 * ((Module.finrank ℝ E : ℝ)^2 + 1) * |s - t|) := by
  let a : ℝ := (Module.finrank ℝ E : ℝ)^2
  let c : ℝ := 2 * (a + 1) * |s - t|
  have ha : 0 ≤ a := sq_nonneg _
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  change (⨆ r : ℝ, ⨆ _ : IsCurvatureRadius S x t r, ENNReal.ofReal r)^2 ≤
    curvatureRadius S x s ^ 2 + ENNReal.ofReal c
  rw [ENNReal.iSup₂_pow_of_ne_zero (n := 2) _ (by decide)]
  refine iSup_le fun r => iSup_le fun hr => ?_
  by_cases hlarge : r ^ 2 ≤ c
  · rw [← ENNReal.ofReal_pow hr.1.le]
    exact (ENNReal.ofReal_le_ofReal hlarge).trans (le_add_left le_rfl)
  have hsmall : 2 * (a + 1) * |s - t| < r ^ 2 := lt_of_not_ge hlarge
  by_cases heq : s = t
  · subst s
    have hb := pow_le_pow_left₀ bot_le hr.le_radius 2
    exact hb.trans (le_add_right le_rfl)
  have hh : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr heq)
  obtain ⟨hρ,hρtime,hρspace⟩ := sqrt_transfer ha hh hr.1 hsmall
  let ρ := Real.sqrt (r ^ 2 - c)
  have had : IsCurvatureRadius S x s ρ :=
    time_transfer S hS hI hreg hs ht hr hρ hρtime hρspace
  have hb : ENNReal.ofReal ρ ^ 2 ≤ curvatureRadius S x s ^ 2 :=
    pow_le_pow_left₀ bot_le had.le_radius 2
  have he : r ^ 2 = ρ ^ 2 + c := by
    have hρsq := Real.sq_sqrt (sub_pos.mpr hsmall).le
    change (Real.sqrt (r ^ 2 - c))^2 = r ^ 2 - c at hρsq
    change r ^ 2 = (Real.sqrt (r ^ 2 - c))^2 + c
    linarith only [hρsq]
  calc
    ENNReal.ofReal r ^ 2 = ENNReal.ofReal ρ ^ 2 + ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_pow hr.1.le,he,ENNReal.ofReal_add (sq_nonneg _) hc,
        ENNReal.ofReal_pow hρ.le]
    _ ≤ _ := add_le_add hb le_rfl

/-- Infinite curvature radius is invariant along each admitted original worldline. -/
theorem curvatureRadius_eq_top_iff_time (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hI : D.carrier.OrdConnected) (hreg : interior D.carrier ⊆ D.regular)
    {s t : ℝ} (hs : s ∈ D.carrier) (ht : t ∈ D.carrier) (x : M) :
    curvatureRadius S x t = ⊤ ↔ curvatureRadius S x s = ⊤ := by
  have transfer {a b : ℝ} (ha : a ∈ D.carrier) (hb : b ∈ D.carrier)
      (htop : curvatureRadius S x a = ⊤) : curvatureRadius S x b = ⊤ := by
    have h := curvatureRadius_sq_le_sq_add_time S hS hI hreg hb ha x
    rw [htop, ENNReal.top_pow (by decide), top_le_iff, ENNReal.add_eq_top] at h
    exact ENNReal.eq_top_of_pow 2 (h.resolve_right ENNReal.ofReal_ne_top)
  exact ⟨transfer ht hs, transfer hs ht⟩

/-- Finite squared curvature radii satisfy the real time comparison. -/
theorem abs_curvatureRadius_sq_sub_le_time
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hI : D.carrier.OrdConnected) (hreg : interior D.carrier ⊆ D.regular)
    {s t : ℝ} (hs : s ∈ D.carrier) (ht : t ∈ D.carrier) (x : M)
    (hf : curvatureRadius S x s ≠ ⊤) :
    |(curvatureRadius S x t).toReal ^ 2 - (curvatureRadius S x s).toReal ^ 2| ≤
      2 * ((Module.finrank ℝ E : ℝ)^2 + 1) * |s - t| := by
  have hft : curvatureRadius S x t ≠ ⊤ :=
    fun h => hf ((curvatureRadius_eq_top_iff_time S hS hI hreg hs ht x).mp h)
  have bound {a b : ℝ} (ha : a ∈ D.carrier) (hb : b ∈ D.carrier)
      (hfb : curvatureRadius S x b ≠ ⊤) :
      (curvatureRadius S x a).toReal ^ 2 ≤ (curvatureRadius S x b).toReal ^ 2 +
        2 * ((Module.finrank ℝ E : ℝ)^2 + 1) * |b - a| := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top hfb, ENNReal.ofReal_ne_top⟩)
      (curvatureRadius_sq_le_sq_add_time S hS hI hreg hb ha x)
    have hc : 0 ≤ 2 * ((Module.finrank ℝ E : ℝ)^2 + 1) * |b - a| := by positivity
    simpa only [ENNReal.toReal_add (ENNReal.pow_ne_top hfb) ENNReal.ofReal_ne_top,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hc] using h
  have h1 := bound ht hs hf
  have h2 := bound hs ht hft
  rw [abs_sub_comm t s] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith only [h1], by linarith only [h2]⟩

/-- The actual extended radius has a square-root time modulus along admitted worldlines.
Infinity is retained; only finite radii are converted to reals inside the proof. -/
theorem curvatureRadius_le_add_sqrt_time (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hi : OrdConnected D.carrier) (hreg : interior D.carrier ⊆ D.regular)
    {s t : ℝ} (hs : s ∈ D.carrier) (ht : t ∈ D.carrier) (x : M) :
    curvatureRadius S x t ≤ curvatureRadius S x s +
      ENNReal.ofReal (Real.sqrt (2 * ((Module.finrank ℝ E : ℝ)^2 + 1) * |s - t|)) := by
  by_cases hf : curvatureRadius S x s = ⊤
  · simp [hf]
  have hf' : curvatureRadius S x t ≠ ⊤ :=
    fun h => hf ((curvatureRadius_eq_top_iff_time S hS hi hreg hs ht x).mp h)
  let c := 2 * ((Module.finrank ℝ E : ℝ)^2 + 1) * |s - t|
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hsq := Real.sq_sqrt hc
  have hd := abs_curvatureRadius_sq_sub_le_time S hS hi hreg hs ht x hf
  have hb : (curvatureRadius S x t).toReal ≤
      (curvatureRadius S x s).toReal + Real.sqrt c := by
    have hh := (le_abs_self ((curvatureRadius S x t).toReal ^ 2 -
      (curvatureRadius S x s).toReal ^ 2)).trans hd
    have hs0 := ENNReal.toReal_nonneg (a := curvatureRadius S x s)
    have ht0 := ENNReal.toReal_nonneg (a := curvatureRadius S x t)
    have hr0 := Real.sqrt_nonneg c
    nlinarith [mul_nonneg hs0 hr0]
  rw [← ENNReal.ofReal_toReal hf', ← ENNReal.ofReal_toReal hf,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hb

end DifferentialGeometry.PDE.RicciFlow
