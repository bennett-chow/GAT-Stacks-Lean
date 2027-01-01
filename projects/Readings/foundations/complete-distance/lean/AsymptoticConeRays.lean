/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Comparison.Toponogov.EscapingRadialArms

/-!
# Finite marks and ray distances in a blow-down

The equal-arm hinge estimate approximates any escaping sequence by marks on a
single minimizing ray along a subsequence. Shortening both arms gives the same
limiting comparison angle for independent positive radii. These are intrinsic
Riemannian distances on the original, complete manifold.
-/

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Comparison.Toponogov

namespace RicciFlow.AsymptoticConeRays

/-- The common infimum of comparison angles over all two-arm lengths. -/
def angleAtInfinity (D : ℝ → ℝ → ℝ) : ℝ :=
  sInf {z | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ comparisonAngle a b (D a b) = z}

private theorem angle_limit {D : ℝ → ℝ → ℝ}
    (hshort : ∀ a A b B, 0 < a → a ≤ A → 0 < b → b ≤ B →
      comparisonAngle A B (D A B) ≤ comparisonAngle a b (D a b))
    {a b : ℝ → ℝ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    Tendsto (fun L => comparisonAngle (a L) (b L) (D (a L) (b L))) atTop
      (𝓝 (angleAtInfinity D)) := by
  let S : Set ℝ := {z | ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ comparisonAngle x y (D x y) = z}
  have hne : S.Nonempty := ⟨_, 1, 1, zero_lt_one, zero_lt_one, rfl⟩
  have hbd : BddBelow S := ⟨0, by
    rintro _ ⟨x, y, _, _, rfl⟩
    exact (comparisonAngle_mem_Icc x y _).1⟩
  change Tendsto _ _ (𝓝 (sInf S))
  apply tendsto_order.2
  constructor
  · intro v hv
    filter_upwards [ha (eventually_gt_atTop 0), hb (eventually_gt_atTop 0)] with L hLa hLb
    exact hv.trans_le (csInf_le hbd ⟨a L, b L, hLa, hLb, rfl⟩)
  · intro v hv
    obtain ⟨z, ⟨x, y, hx, hy, rfl⟩, hz⟩ := exists_lt_of_csInf_lt hne hv
    filter_upwards [ha (eventually_ge_atTop x), hb (eventually_ge_atTop y)] with L hxL hyL
    exact (hshort x (a L) y (b L) hx hxL hy hyL).trans_lt hz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

/-- A single minimizing ray follows a subsequence of the actual escaping marks
with error negligible relative to their distance from the base point. -/
theorem exists_ray_tracking_escaping_marks
    (g : SmoothRiemannianMetric I M) (hn : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (p : M) (x : ℕ → M)
    (hfar : Tendsto (fun i => (riemannianEDist I p (x i)).toReal) atTop atTop) :
    let D := fun i => (riemannianEDist I p (x i)).toReal
    ∃ (u : TangentSpace I p) (φ : ℕ → ℕ), StrictMono φ ∧ g.inner p u u = 1 ∧
      (∀ t : ℝ, 0 ≤ t → riemannianEDist I p
        (intrinsicGeodesic (I := I) g hn p u t) = ENNReal.ofReal t) ∧
      Tendsto (fun j => (riemannianEDist I (x (φ j))
        (intrinsicGeodesic (I := I) g hn p u (D (φ j)))).toReal / D (φ j)) atTop (𝓝 0) := by
  intro D
  obtain ⟨φ, hφ, u, v, hu, hv, hvu, hend, hD, _, _, _, _, hray⟩ :=
    exists_convergent_fast_radial_arms (I := I) g hn p x (fun _ => 1) hfar
      (by simpa only [one_mul] using hfar)
  refine ⟨u, φ, hφ, hu, hray, ?_⟩
  have hinner : Continuous (fun z : TangentSpace I p × TangentSpace I p => g.inner p z.1 z.2) :=
    ((g.inner p).continuous.comp continuous_fst).clm_apply continuous_snd
  have hdiff : Tendsto (fun j => v j - u) atTop (𝓝 (0 : TangentSpace I p)) := by
    simpa only [sub_self] using hvu.sub (tendsto_const_nhds (x := u))
  have hsmall : Tendsto (fun j => Real.sqrt (g.inner p (v j - u) (v j - u))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero, zero_apply, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        ((hinner.tendsto (0, 0)).comp (hdiff.prodMk_nhds hdiff))
  apply squeeze_zero (fun j => div_nonneg ENNReal.toReal_nonneg (zero_le_one.trans (hD j)))
    (fun j => ?_) hsmall
  have hj : 0 < D (φ j) := zero_lt_one.trans_le (hD j)
  have h := complete_equal_arm_norm (I := I) g hn hsec p (v j) u (D (φ j)) hj (hv j) hu
    (by rw [hend j])
  rw [hend j] at h
  exact (div_le_iff₀ hj).2 (by simpa only [mul_comm] using h)

/-- For two actual unit rays, sending both arm lengths independently to infinity
computes the infimum of their Euclidean comparison angles. -/
theorem angle_at_infinity_of_rays
    (g : SmoothRiemannianMetric I M) (hn : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (p : M) (u v : TangentSpace I p) (hu : g.inner p u u = 1) (hv : g.inner p v v = 1)
    (hrayu : ∀ t, 0 < t → (riemannianEDist I p (intrinsicGeodesic g hn p u t)).toReal = t)
    (hrayv : ∀ t, 0 < t → (riemannianEDist I p (intrinsicGeodesic g hn p v t)).toReal = t)
    {a b : ℝ → ℝ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    let D := fun s t => (riemannianEDist I (intrinsicGeodesic g hn p u s)
      (intrinsicGeodesic g hn p v t)).toReal
    Tendsto (fun L => comparisonAngle (a L) (b L) (D (a L) (b L))) atTop
      (𝓝 (angleAtInfinity D)) := by
  intro D
  apply angle_limit (D := D) _ ha hb
  intro s S t T hs hsS ht htT
  exact complete_comparisonAngle_shortening (I := I) g hn hsec p u v s S t T
    hs hsS ht htT hu hv (hrayu _ (hs.trans_le hsS)) (hrayv _ (ht.trans_le htT))

/-- The rescaled distance between marks of two prescribed positive radii
converges to the chord determined by their angle at infinity. -/
theorem unequal_arm_cone_distance
    (g : SmoothRiemannianMetric I M) (hn : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (p : M) (u v : TangentSpace I p) (hu : g.inner p u u = 1) (hv : g.inner p v v = 1)
    (hrayu : ∀ t, 0 < t → (riemannianEDist I p (intrinsicGeodesic g hn p u t)).toReal = t)
    (hrayv : ∀ t, 0 < t → (riemannianEDist I p (intrinsicGeodesic g hn p v t)).toReal = t)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    let D := fun a b => (riemannianEDist I (intrinsicGeodesic g hn p u a)
      (intrinsicGeodesic g hn p v b)).toReal
    Tendsto (fun L : ℝ => D (L * r) (L * s) / L) atTop
      (𝓝 (Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (angleAtInfinity D)))) := by
  intro D
  have hang := angle_at_infinity_of_rays g hn hsec p u v hu hv hrayu hrayv
    (tendsto_id.atTop_mul_const hr) (tendsto_id.atTop_mul_const hs)
  have hcos := Real.continuous_cos.continuousAt.tendsto.comp hang
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul hcos) : Tendsto
      (fun L : ℝ => r ^ 2 + s ^ 2 - 2 * r * s *
        Real.cos (comparisonAngle (L * r) (L * s) (D (L * r) (L * s)))) atTop _)
  apply hroot.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  let x := intrinsicGeodesic g hn p u (L * r)
  let y := intrinsicGeodesic g hn p v (L * s)
  have hx := hrayu (L * r) (mul_pos hL hr)
  have hy := hrayv (L * s) (mul_pos hL hs)
  have tri (a b c : M) : (riemannianEDist I a c).toReal ≤
      (riemannianEDist I a b).toReal + (riemannianEDist I b c).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨riemannianEDist_ne_top (I := I) a b, riemannianEDist_ne_top (I := I) b c⟩)
      (riemannianEDist_triangle (I := I) (x := a) (y := b) (z := c))
    simpa only [ENNReal.toReal_add (riemannianEDist_ne_top (I := I) a b)
      (riemannianEDist_ne_top (I := I) b c)] using h
  have hyx := tri p y x
  rw [riemannianEDist_comm (I := I) (x := y) (y := x)] at hyx
  change (riemannianEDist I p x).toReal = L * r at hx
  change (riemannianEDist I p y).toReal = L * s at hy
  have lower : |L * r - L * s| ≤ D (L * r) (L * s) := by
    change _ ≤ (riemannianEDist I x y).toReal
    have hxy := tri p x y
    rw [hx, hy] at hxy hyx
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have upper := tri x p y
  rw [riemannianEDist_comm (I := I) (x := x) (y := p), hx, hy] at upper
  have h := cos_comparisonAngle (mul_pos hL hr) (mul_pos hL hs) lower upper
  change Real.sqrt (_ - _ * Real.cos _) = _
  rw [h]
  have halg : r ^ 2 + s ^ 2 - 2 * r * s * (((L * r) ^ 2 + (L * s) ^ 2 -
      D (L * r) (L * s) ^ 2) / (2 * (L * r) * (L * s))) = (D (L * r) (L * s) / L) ^ 2 := by
    field_simp [hL.ne', hr.ne', hs.ne']
    ring
  rw [halg, Real.sqrt_sq (div_nonneg ENNReal.toReal_nonneg hL.le)]

end RicciFlow.AsymptoticConeRays
