import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornModelObstruction
import DifferentialGeometry.Geometry.Metric.CompleteMetricExists
import DifferentialGeometry.Geometry.Metric.Comparison.CurveLength

/-!
# Intrinsic distance on an exact cone end

The conformal round cylinder with factor exp(−2δu) is an open cone when δ > 0.
Its radial coordinate is globally 1-Lipschitz for the intrinsic metric.
On each fixed angular ray all pairs of points realize equality. Thus the
remaining radial length, and not only a formal coordinate, sets the scale.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Book.RoundConeDistance

/-- Radius in the height coordinate of the conformal cylinder. -/
def radialCoordinate (δ : ℝ) (x : Cylinder) : ℝ := Real.exp (-δ * x.2) / δ

private theorem radial_deriv {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-δ * s) / δ) (-Real.exp (-δ * t)) t := by
  have h := (((hasDerivAt_id t).const_mul (-δ)).exp.div_const δ)
  change HasDerivAt (fun s : ℝ => Real.exp (-δ * s) / δ)
    (Real.exp (-δ*t) * (-δ * 1) / δ) t at h
  convert h using 1
  field_simp


private theorem radial_differential {δ : ℝ} (hδ : 0 < δ) (x : Cylinder) (v : TangentSpace IC x) :
    mvfderiv IC (radialCoordinate δ) x v = -Real.exp (-δ * x.2) * v.2 := by
  let f := fun s : ℝ => Real.exp (-δ * s) / δ
  have hd := radial_deriv hδ x.2
  have h := mvfderiv_comp_apply (I := 𝓘(ℝ)) (I' := IC) (f := Prod.snd) (g := f) x
    hd.differentiableAt.mdifferentiableAt mdifferentiableAt_snd v
  rw [mvfderiv_real_model_eq_fderiv, hd.hasFDerivAt.fderiv, mfderiv_snd] at h
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h
  change mvfderiv IC (radialCoordinate δ) x v = v.2 * -Real.exp (-δ*x.2) at h
  exact h.trans (mul_comm _ _)

/-- Every path in the open cone is at least as long as its radial change. -/
theorem radial_change_le_distance {δ : ℝ} (hδ : 0 < δ) (x y : Cylinder) :
    ENNReal.ofReal |radialCoordinate δ x - radialCoordinate δ y| ≤
      riemannianEDistOf (conformalCylinderMetric δ) x y := by
  apply ofReal_abs_sub_le_riemannianEDistOf
  · have hs : ContDiff ℝ ∞ (fun s : ℝ => Real.exp (-δ * s) / δ) := by fun_prop
    exact hs.contMDiff.comp contMDiff_snd
  · intro z v
    rw [radial_differential hδ, conformalCylinderMetric, conformalMetricOfContDiff_inner]
    erw [roundCylinderMetric, cylinderMetric_inner]
    have hpos := metric_inner_self_nonneg (scaleMetric 2 (by norm_num)
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))) z.1 v.1
    rw [show 2 * hornHeightProfile δ z.2 = (-δ * z.2) + (-δ * z.2) by
      dsimp only [hornHeightProfile]; ring, Real.exp_add]
    nlinarith only [mul_nonneg (sq_nonneg (Real.exp (-δ * z.2))) hpos]

private theorem axial_speed (δ : ℝ) (p : Sphere 2) (t : ℝ) :
    let c := fun s : ℝ => (p,s)
    Real.sqrt ((conformalCylinderMetric δ).inner (c t)
      (mfderiv 𝓘(ℝ,ℝ) IC c t 1) (mfderiv 𝓘(ℝ,ℝ) IC c t 1)) = Real.exp (-δ * t) := by
  intro c
  have d : mfderiv 𝓘(ℝ) IC c t (1 : ℝ) = cylinderAxis (c t) := by
    dsimp only [c]
    erw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id, mfderiv_const, mfderiv_id]
    rfl
  erw [d, conformalCylinderMetric, conformalMetricOfContDiff_inner]
  erw [roundCylinderMetric, cylinderMetric_axis_unit]
  rw [mul_one,show 2 * hornHeightProfile δ (c t).2 = (-δ * t) + (-δ * t) by
    dsimp only [hornHeightProfile,c]; ring, Real.exp_add, ← sq,
    Real.sqrt_sq (Real.exp_pos _).le]

/-- Exact intrinsic distance between any two heights on the same ray. -/
theorem intrinsic_distance_on_axis {δ : ℝ} (hδ : 0 < δ) (p : Sphere 2) (u v : ℝ) :
    riemannianEDistOf (conformalCylinderMetric δ) (p,u) (p,v) =
      ENNReal.ofReal |radialCoordinate δ (p,u) - radialCoordinate δ (p,v)| := by
  apply le_antisymm _ (radial_change_le_distance hδ _ _)
  wlog huv : u ≤ v generalizing u v
  · rw [riemannianEDistOf_comm,abs_sub_comm]
    exact this v u (le_of_not_ge huv)
  let c := fun s : ℝ => (p,s)
  have hc : ContMDiff 𝓘(ℝ) IC 1 c := contMDiff_const.prodMk contMDiff_id
  have h := riemannianEDistOf_le_arcLength (conformalCylinderMetric δ) huv hc.contMDiffOn
  have hlen : Variation.arcLength (conformalCylinderMetric δ) c u v =
      radialCoordinate δ (p,u) - radialCoordinate δ (p,v) := by
    rw [Variation.arcLength]
    calc _ = ∫ t in u..v, Real.exp (-δ*t) := intervalIntegral.integral_congr
            (fun t _ => axial_speed δ p t)
         _ = _ := ?_
    have hs : ∀ t ∈ uIcc u v, HasDerivAt (fun w : ℝ => -(Real.exp (-δ*w)/δ))
        (Real.exp (-δ*t)) t := by
      intro t _
      have h := (radial_deriv hδ t).neg
      rw [neg_neg] at h
      exact h
    have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-δ*t)) MeasureTheory.volume u v :=
      (by fun_prop : Continuous (fun t : ℝ => Real.exp (-δ*t))).intervalIntegrable _ _
    simpa only [radialCoordinate, neg_sub_neg] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hs hint
  rw [hlen] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))

/-- The genuine scalar curvature in squared radial units is independent of height. -/
theorem scalar_in_radial_units {δ : ℝ} (hδ : 0 < δ) (x : Cylinder) :
    metricScalarAt (conformalCylinderMetric δ) x * (radialCoordinate δ x)^2 = δ⁻¹ ^ 2 - 2 := by
  rw [metricScalarAt_conformalCylinderMetric, radialCoordinate, div_pow, sq (Real.exp _),
    ← Real.exp_add]
  have he : Real.exp (2*δ*x.2) * Real.exp (-δ*x.2 + -δ*x.2) = 1 := by
    rw [← Real.exp_add, show 2*δ*x.2+(-δ*x.2 + -δ*x.2) = 0 by ring,Real.exp_zero]
  calc _ = (Real.exp (2*δ*x.2) * Real.exp (-δ*x.2 + -δ*x.2)) * (1-2*δ ^ 2)/δ ^ 2 := by ring
    _ = _ := by rw [he]; field_simp [hδ.ne']

/-- Arbitrarily high scalar curvature occurs inside the open ball whose
radius is the remaining radial length. Each witness lies on the same ray. -/
theorem unbounded_scalar_in_vertex_radius {δ : ℝ} (hδ : 0 < δ) (hround : δ ^ 2 < 1 / 2)
    (x : Cylinder) (C : ℝ) :
    ∃ v : ℝ, x.2 < v ∧ (x.1,v) ∈ riemannianBallOf (conformalCylinderMetric δ) x
      (radialCoordinate δ x) ∧ C < metricScalarAt (conformalCylinderMetric δ) (x.1,v) := by
  obtain ⟨y, hy⟩ := exists_metricScalarAt_conformalCylinderMetric_gt hδ hround C
  let v := max (x.2 + 1) y.2
  have hv : x.2 < v := (by linarith : x.2 < x.2 + 1).trans_le (le_max_left _ _)
  have hρv : 0 < radialCoordinate δ (x.1,v) := div_pos (Real.exp_pos _) hδ
  have hρx : 0 < radialCoordinate δ x := div_pos (Real.exp_pos _) hδ
  have horder : radialCoordinate δ (x.1,v) ≤ radialCoordinate δ x := by
    apply div_le_div_of_nonneg_right _ hδ.le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hv.le (neg_nonpos.mpr hδ.le))
  refine ⟨v, hv, ?_, hy.trans_le ?_⟩
  · change riemannianEDistOf (conformalCylinderMetric δ) (x.1,x.2) (x.1,v) < _
    rw [intrinsic_distance_on_axis hδ,abs_of_nonneg (sub_nonneg.mpr horder)]
    exact (ENNReal.ofReal_lt_ofReal_iff hρx).mpr (sub_lt_self _ hρv)
  · rw [metricScalarAt_conformalCylinderMetric,metricScalarAt_conformalCylinderMetric]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

/-- This model violates the intrinsic bounded-scalar consequence of an
ε-neck whenever the advertised protected radius reaches the vertex. -/
theorem high_scalar_inside_neck_aperture {δ eps : ℝ} (hδ : 0 < δ) (hround : δ ^ 2 < 1 / 2)
    (he : 0 < eps) (he1 : eps < 1)
    (hopening : δ⁻¹ ^ 2 - 2 ≤ (1 - eps) / eps ^ 2) (x : Cylinder) :
    ∃ y ∈ riemannianBallOf (conformalCylinderMetric δ) x
      (eps⁻¹ * Real.sqrt (1-eps) / Real.sqrt (metricScalarAt (conformalCylinderMetric δ) x)),
      (1+4323*eps) * metricScalarAt (conformalCylinderMetric δ) x <
        metricScalarAt (conformalCylinderMetric δ) y := by
  let R := metricScalarAt (conformalCylinderMetric δ) x
  let ρ := radialCoordinate δ x
  have hR : 0 < R := metricScalarAt_conformalCylinderMetric_pos hround x
  have hρ : 0 < ρ := div_pos (Real.exp_pos _) hδ
  have hprod : R * ρ^2 = δ⁻¹ ^ 2 - 2 := scalar_in_radial_units hδ x
  have hlen : ρ ≤ eps⁻¹ * Real.sqrt (1-eps) / Real.sqrt R := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hR)).mpr
    have hr : (ρ * Real.sqrt R)^2 ≤ (eps⁻¹ * Real.sqrt (1-eps))^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hR.le, Real.sq_sqrt (sub_pos.mpr he1).le, mul_comm,
        hprod, inv_pow]
      simpa only [div_eq_inv_mul, inv_pow] using hopening
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hr
  obtain ⟨v, _, hin, hhigh⟩ := unbounded_scalar_in_vertex_radius hδ hround x ((1+4323*eps)*R)
  exact ⟨(x.1,v), lt_of_lt_of_le hin (ENNReal.ofReal_le_ofReal hlen), hhigh⟩

/-- The cone with spherical link radius 1/√2 has Rρ² = 2. It fails the
protected-ball test for every allowed neck accuracy. -/
theorem half_cone_fails_every_neck_test {eps : ℝ} (he : 0 < eps) (hs : eps < 1 / 11)
    (x : Cylinder) :
    ∃ y ∈ riemannianBallOf (conformalCylinderMetric (1 / 2)) x
      (eps⁻¹ * Real.sqrt (1-eps) /
        Real.sqrt (metricScalarAt (conformalCylinderMetric (1 / 2)) x)),
      (1+4323*eps) * metricScalarAt (conformalCylinderMetric (1 / 2)) x <
        metricScalarAt (conformalCylinderMetric (1 / 2)) y := by
  apply high_scalar_inside_neck_aperture (by norm_num) (by norm_num) he (by linarith)
  norm_num
  apply (le_div_iff₀ (sq_pos_of_pos he)).mpr
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 11-eps) he.le]

end RicciFlow.Book.RoundConeDistance

/-!
# Compact exhaustion that misses every moving mark on its own row

The open cones ρ > 1/(n+1) eventually contain each fixed compact subset.
Nevertheless the actual point of radius 1/(n+1) is outside row n. Row 2n+1
already contains the whole intrinsic ball of radius 1/(8(n+1)) around it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open RicciFlow.Book.RoundConeDistance
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Book.ConeExhaustion

/-- The distance threshold defining row n of the exhaustion. -/
def threshold (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem threshold_pos (n : ℕ) : 0 < threshold n := by
  dsimp only [threshold]
  positivity

private theorem radial_continuous (δ : ℝ) : Continuous (radialCoordinate δ) := by
  unfold radialCoordinate
  fun_prop

/-- The actual open subset of the conformal round cylinder away from the vertex. -/
def row (δ : ℝ) (n : ℕ) : TopologicalSpace.Opens Cylinder :=
  ⟨{x | threshold n < radialCoordinate δ x}, isOpen_lt continuous_const (radial_continuous δ)⟩

/-- The point has radial coordinate exactly the threshold of row n. -/
def mark (δ : ℝ) (p : Sphere 2) (n : ℕ) : Cylinder :=
  (p, -Real.log (δ * threshold n) / δ)

theorem radius_of_mark {δ : ℝ} (hδ : 0 < δ) (p : Sphere 2) (n : ℕ) :
    radialCoordinate δ (mark δ p n) = threshold n := by
  rw [radialCoordinate,mark]
  dsimp
  rw [show -δ * (-Real.log (δ * threshold n) / δ) = Real.log (δ * threshold n) by
    field_simp, Real.exp_log (mul_pos hδ (threshold_pos n))]
  field_simp

/-- Every fixed compact set lies entirely inside all sufficiently late rows. -/
theorem every_compact_eventually_represented {δ : ℝ} (hδ : 0 < δ)
    (K : Set Cylinder) (hK : IsCompact K) : ∀ᶠ n in atTop, K ⊆ row δ n := by
  rcases K.eq_empty_or_nonempty with h | h
  · simp only [h, empty_subset, eventually_true]
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn h (radial_continuous δ).continuousOn
  have hzpos : 0 < radialCoordinate δ z := div_pos (Real.exp_pos _) hδ
  have ht : Tendsto threshold atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (eventually_lt_nhds hzpos)] with n hn x hx
  exact hn.trans_le (hmin hx)

/-- In spite of compact exhaustion the natural moving mark is never in its
matching-index chart. -/
theorem same_index_misses {δ : ℝ} (hδ : 0 < δ) (p : Sphere 2) (n : ℕ) :
    mark δ p n ∉ row δ n := by
  change ¬threshold n < radialCoordinate δ (mark δ p n)
  rw [radius_of_mark hδ]
  exact lt_irrefl _

/-- Doubling the denominator suffices to carry a whole ambient Riemannian ball
of fixed fractional size around the mark into the later row. -/
theorem later_row_covers_ball {δ : ℝ} (hδ : 0 < δ) (p : Sphere 2) (n : ℕ) :
    riemannianClosedBallOf (conformalCylinderMetric δ) (mark δ p n) (threshold n / 8) ⊆
      row δ (2*n + 1) := by
  intro y hy
  have hb := (radial_change_le_distance hδ (mark δ p n) y).trans hy
  have hr : 0 ≤ threshold n / 8 := div_nonneg (threshold_pos n).le (by norm_num)
  have hrt := (ENNReal.ofReal_le_ofReal_iff hr).mp hb
  rw [radius_of_mark hδ] at hrt
  have half : threshold (2*n+1) = threshold n / 2 := by
    simp only [threshold, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    field_simp
    ring
  change threshold (2*n+1) < radialCoordinate δ y
  rw [half]
  linarith [le_abs_self (threshold n - radialCoordinate δ y), threshold_pos n]

/-- The scalar-times-distance product is exact at every moving physical mark
of the round-cone example. -/
theorem marked_scalar_product {δ : ℝ} (hδ : 0 < δ) (p : Sphere 2) (n : ℕ) :
    metricScalarAt (conformalCylinderMetric δ) (mark δ p n) * (threshold n) ^ 2 = δ⁻¹ ^ 2 - 2 := by
  simpa only [radius_of_mark hδ] using scalar_in_radial_units hδ (mark δ p n)

end RicciFlow.Book.ConeExhaustion
