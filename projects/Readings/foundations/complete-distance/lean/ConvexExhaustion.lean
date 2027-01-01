/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Comparison.Soul.SoulConvexCore
import DifferentialGeometry.Geometry.Comparison.HopfRinow.MinimizingRay
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A convex exhaustion and the distance between its levels

The height is the supremum of the Busemann functions of **all** isometric
rays starting at one point. We construct a minimizing geodesic from any
chosen point along which this supremum increases at unit speed, and derive
the exact ambient distance to the boundary of each enclosing sublevel.
-/

noncomputable section

open Bundle Filter Manifold Set
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Comparison.Toponogov
open scoped Topology NNReal ContDiff Manifold

namespace RicciFlow.ConvexExhaustion

section Metric

variable {X : Type*} [MetricSpace X]

/-- All distance-preserving rays with the specified starting point. -/
def RaysFrom (o : X) := {c : ℝ≥0 → X // Isometry c ∧ c 0 = o}

/-- The height before subtracting its minimum. -/
def rayHeight (o x : X) : ℝ := ⨆ c : RaysFrom o, busemann c.val x

private theorem heights_bounded (o x : X) :
    BddAbove (range (fun c : RaysFrom o => busemann c.val x)) := by
  refine ⟨dist x o, ?_⟩
  rintro _ ⟨c, rfl⟩
  have h := (le_abs_self (busemann c.val x)).trans (abs_busemann_le c.property.1 x)
  simpa only [c.property.2] using h

private theorem height_le {o : X} (c : RaysFrom o) (x : X) : busemann c.val x ≤ rayHeight o x :=
  le_ciSup (heights_bounded o x) c

/-- Taking the supremum over rays retains the unit Lipschitz bound. -/
theorem rayHeight_lipschitz (o : X) [Nonempty (RaysFrom o)] : LipschitzWith 1 (rayHeight o) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have step (p q : X) : rayHeight o p - rayHeight o q ≤ dist p q := by
    apply sub_le_iff_le_add.mpr
    apply ciSup_le
    intro c
    have h := (lipschitzWith_busemann c.property.1).dist_le_mul p q
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
    have hle := (le_abs_self _).trans h
    linarith [height_le c q]
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  exact ⟨by have := step y x; rw [dist_comm] at this; linarith, step x y⟩

private theorem sublevel_eq (o : X) [Nonempty (RaysFrom o)] (a : ℝ) :
    {x : X | rayHeight o x ≤ a} = rayBusemannSublevel o a := by
  ext x
  constructor
  · intro hx c hc hco
    exact (height_le (⟨c, hc, hco⟩ : RaysFrom o) x).trans hx
  · intro hx
    exact ciSup_le (fun c : RaysFrom o => hx c.val c.property.1 c.property.2)

end Metric

section Riemannian

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M] [NoncompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private theorem rays_nonempty (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) g) (o : M) : Nonempty (RaysFrom o) := by
  obtain ⟨c, hc, hco⟩ := exists_isometric_ray g hg o
  exact ⟨⟨c, hc, hco⟩⟩

/-- The supremum height is convex along every intrinsic geodesic, including long segments. -/
theorem height_convex_on_geodesic (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (o p : M) (v : TangentSpace I p) :
    ConvexOn ℝ univ (fun s => rayHeight o (intrinsicGeodesic g hg p v s)) := by
  let := rays_nonempty g hg o
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  apply ciSup_le
  intro c
  have h := (convexOn_busemann_intrinsicGeodesic g hg hsec c.property.1 p v convex_univ).2
    (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  exact h.trans (add_le_add (smul_le_smul_of_nonneg_left (height_le c _) ha)
    (smul_le_smul_of_nonneg_left (height_le c _) hb))

/-- The actual sublevels are compact, totally convex, and exhaust the manifold. -/
theorem compact_convex_exhaustion (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (o : M) :
    (∀ a : ℝ, IsCompact {x : M | rayHeight o x ≤ a} ∧
      DifferentialGeometry.Geometry.Topology.IsTotallyConvex (I := I) g
        {x : M | rayHeight o x ≤ a}) ∧
      (⋃ n : ℕ, {x : M | rayHeight o x ≤ (n : ℝ)}) = univ := by
  let := rays_nonempty g hg o
  simp_rw [sublevel_eq o]
  exact ⟨fun a => ⟨isCompact_rayBusemannSublevel g hg hsec o a,
    isTotallyConvex_rayBusemannSublevel g hg hsec o a⟩, iUnion_rayBusemannSublevel o⟩

/-- A single ray from `x` realizes the full supremum increment at every nonnegative time. -/
theorem exists_exhaustion_calibrated_ray (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) g) (o x : M) :
    ∃ u : TangentSpace I x, g.inner x u u = 1 ∧
      Isometry (fun s : ℝ≥0 => intrinsicGeodesic g hg x u (s : ℝ)) ∧
      ∀ s : ℝ≥0, rayHeight o (intrinsicGeodesic g hg x u (s : ℝ)) = rayHeight o x + s := by
  let := rays_nonempty g hg o
  have hL := rayHeight_lipschitz o
  have hnear (n : ℕ) : ∃ c : RaysFrom o,
      rayHeight o x - 1 / ((n : ℝ) + 1) < busemann c.val x :=
    exists_lt_of_lt_ciSup (by change rayHeight o x - 1 / ((n : ℝ) + 1) < rayHeight o x
                              exact sub_lt_self _ (by positivity))
  choose c hcrit using hnear
  choose v hunit hiso hcal using fun n =>
    exists_calibrated_intrinsic_ray g hg (c n).val (c n).property.1 x
  obtain ⟨u, hu, φ, hφ, hlim⟩ := (gUnitSphere_isCompact (I := I) g x).tendsto_subseq hunit
  let γ := intrinsicGeodesic g hg x u
  let η (n : ℕ) := intrinsicGeodesic g hg x (v (φ n))
  have hpoint (s : ℝ) : Tendsto (fun n => η n s) atTop (𝓝 (γ s)) := by
    have hc := (expMapIntrinsic_continuous (I := I) g hg x).comp
      (continuous_const_smul s : Continuous (fun w : TangentSpace I x => s • w))
    simpa only [η, γ, Function.comp_def, expMapIntrinsic_def, intrinsicGeodesic_smul] using
      (hc.tendsto u).comp hlim
  have hdist : Isometry (fun s : ℝ≥0 => γ s) := by
    apply Isometry.of_dist_eq
    intro s t
    have h := (hpoint s).dist (hpoint t)
    have he : ∀ n, dist (η n s) (η n t) = dist s t := fun n => (hiso (φ n)).dist_eq s t
    have hconst : Tendsto (fun n => dist (η n s) (η n t)) atTop (𝓝 (dist s t)) := by
      simpa only [he] using (tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := dist s t))
    exact tendsto_nhds_unique h hconst
  refine ⟨u, hu, hdist, ?_⟩
  intro s
  have hlow : rayHeight o x + s ≤ rayHeight o (γ s) := by
    have hε := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    have hleft := ((tendsto_const_nhds (x := rayHeight o x)).sub hε).add_const (s : ℝ)
    have hright := (hL.continuous.tendsto _).comp (hpoint s)
    have hineq (n : ℕ) : rayHeight o x - 1 / ((φ n : ℝ) + 1) + s ≤ rayHeight o (η n s) := by
      have h := height_le (c (φ n)) (η n s)
      rw [show busemann (c (φ n)).val (η n s) = busemann (c (φ n)).val x + s from
        hcal (φ n) s s.coe_nonneg] at h
      linarith [hcrit (φ n)]
    simpa only [sub_zero] using le_of_tendsto_of_tendsto' hleft hright hineq
  have hupper := hL.dist_le_mul (γ s) x
  have d := hdist.dist_eq s 0
  simp only [γ, NNReal.coe_zero, intrinsicGeodesic_zero, NNReal.dist_eq, sub_zero,
    abs_of_nonneg s.coe_nonneg] at d
  rw [NNReal.coe_one, one_mul, Real.dist_eq, show dist (γ s) x = s from d] at hupper
  exact le_antisymm (by linarith [(le_abs_self _).trans hupper]) hlow

/-- The boundary of a height sublevel is its whole level, even when the height has corners. -/
theorem exhaustion_frontier (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) g) (o : M) (a : ℝ) :
    frontier {x : M | rayHeight o x ≤ a} = {x : M | rayHeight o x = a} := by
  let := rays_nonempty g hg o
  have hcont := (rayHeight_lipschitz o).continuous
  rw [(isClosed_le hcont continuous_const).frontier_eq]
  ext x
  change (rayHeight o x ≤ a ∧ x ∉ interior {y : M | rayHeight o y ≤ a}) ↔
    rayHeight o x = a
  constructor
  · rintro ⟨hx, hn⟩
    refine le_antisymm hx (le_of_not_gt fun hlt => hn ?_)
    exact mem_interior.mpr ⟨{y : M | rayHeight o y < a},
      fun y (hy : rayHeight o y < a) => (show rayHeight o y ≤ a from hy.le),
      isOpen_lt hcont continuous_const, hlt⟩
  · intro hx
    refine ⟨hx.le, ?_⟩
    intro hin
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hin)
    obtain ⟨u, _, hd, hcal⟩ := exists_exhaustion_calibrated_ray g hg o x
    let s : ℝ≥0 := ⟨r / 2, by positivity⟩
    have d := hd.dist_eq s 0
    simp only [NNReal.coe_zero, intrinsicGeodesic_zero, NNReal.dist_eq, sub_zero,
      abs_of_nonneg s.coe_nonneg] at d
    have hy := hball (show intrinsicGeodesic g hg x u s ∈ Metric.ball x r from
      d.trans_lt (show (s : ℝ) < r from half_lt_self hr))
    change rayHeight o (intrinsicGeodesic g hg x u s) ≤ a at hy
    rw [hcal s, hx] at hy
    have hs : 0 < (s : ℝ) := half_pos hr
    linarith

/-- Exact ambient distance to the boundary of the actual compact convex exhaustion sets. -/
theorem inner_parallel_distance (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) g) (o x : M) (a : ℝ) (hx : rayHeight o x ≤ a) :
    Metric.infDist x (frontier (rayBusemannSublevel o a)) = a - rayHeight o x := by
  let := rays_nonempty g hg o
  rw [← sublevel_eq o a, exhaustion_frontier g hg]
  obtain ⟨u, _, hiso, hcal⟩ := exists_exhaustion_calibrated_ray g hg o x
  let s : ℝ≥0 := ⟨a - rayHeight o x, sub_nonneg.mpr hx⟩
  let y := intrinsicGeodesic g hg x u s
  have hy : rayHeight o y = a := by
    rw [show rayHeight o y = rayHeight o x + s from hcal s]
    change rayHeight o x + (a - rayHeight o x) = a
    ring
  have hd := hiso.dist_eq 0 s
  simp only [NNReal.coe_zero, intrinsicGeodesic_zero, NNReal.dist_eq, zero_sub,
    abs_neg, abs_of_nonneg s.coe_nonneg] at hd
  apply le_antisymm
  · have hmem : y ∈ {z : M | rayHeight o z = a} := hy
    exact (Metric.infDist_le_dist_of_mem (x := x) hmem).trans hd.le
  · apply (Metric.le_infDist ⟨y, hy⟩).2
    intro z hz
    change rayHeight o z = a at hz
    have h := (rayHeight_lipschitz o).dist_le_mul x z
    rw [NNReal.coe_one, one_mul, Real.dist_eq, hz,
      abs_of_nonpos (sub_nonpos.mpr hx)] at h
    linarith

end Riemannian

/-- Physical arclength along the meridian of the three-dimensional paraboloid.
The two derivatives are the radial and vertical coordinates of its velocity. -/
theorem paraboloid_meridian_length (u v : ℝ) :
    (∀ t : ℝ, HasDerivAt Real.sinh (Real.cosh t) t ∧
      HasDerivAt (fun w => Real.sinh w ^ 2 / 2) (Real.sinh t * Real.cosh t) t ∧
      Real.sqrt (Real.cosh t ^ 2 + (Real.sinh t * Real.cosh t) ^ 2) = Real.cosh t ^ 2) ∧
    (∫ t in u..v, Real.cosh t ^ 2) =
      (Real.sinh (2 * v) + 2 * v) / 4 - (Real.sinh (2 * u) + 2 * u) / 4 := by
  constructor
  · intro t
    refine ⟨Real.hasDerivAt_sinh t, ?_, ?_⟩
    · convert ((Real.hasDerivAt_sinh t).fun_pow 2).div_const 2 using 1
      ring
    · have hsq : Real.cosh t ^ 2 + (Real.sinh t * Real.cosh t) ^ 2 = (Real.cosh t ^ 2) ^ 2 := by
        nlinarith only [congrArg (fun a : ℝ => Real.cosh t ^ 2 * a) (Real.cosh_sq t)]
      rw [hsq, Real.sqrt_sq (sq_nonneg (Real.cosh t))]
  · apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t _
      have hlin := (hasDerivAt_id t).const_mul 2
      have h := ((Real.hasDerivAt_sinh (2 * t)).comp t hlin).fun_add hlin
      have hderiv : (Real.cosh (2 * t) * (2 * 1) + 2 * 1) / 4 = Real.cosh t ^ 2 := by
        rw [Real.cosh_two_mul]
        nlinarith [Real.cosh_sq t]
      exact hderiv ▸ h.div_const 4
    · exact (Real.continuous_cosh.pow 2).intervalIntegrable u v

/-- The transformed radius `t = log k` gives the exact height printed at each marked point. -/
theorem paraboloid_height_at_log {k : ℝ} (hk : 0 < k) :
    Real.sinh (Real.log k) = (k - k⁻¹) / 2 ∧
    (Real.sinh (2 * Real.log k) + 2 * Real.log k) / 4 =
      (k ^ 2 - k⁻¹ ^ 2) / 8 + Real.log k / 2 := by
  have h₁ : Real.sinh (Real.log k) = (k - k⁻¹) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hk]
  have h₂ : Real.cosh (Real.log k) = (k + k⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hk]
  refine ⟨h₁, ?_⟩
  rw [Real.sinh_two_mul, h₁, h₂]
  ring

end RicciFlow.ConvexExhaustion
