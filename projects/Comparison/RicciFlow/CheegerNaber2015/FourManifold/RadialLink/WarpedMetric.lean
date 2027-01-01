import RicciFlow.CheegerNaber2015.FourManifold.RadialLink.Map

/-! The metric in the original radial parameterization is the smooth cone metric. -/
noncomputable section
open Set Manifold Filter Function Metric.SplitCone
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open Geometry.Operator
local notation:max "V" n:arg => EuclideanSpace ℝ (Fin n)
variable {Y : Type*} [MetricSpace Y] {b : Y} {S : SmoothRadialRegion b} {a c : ℝ}
local notation "L" => radialUnitLink b
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
namespace RadialDilation
variable (D : RadialDilation S (a ^ 2) (c ^ 2))


/-- The derivative in every unit-link direction is orthogonal to the true radial gradient. -/
theorem orthogonal_angular_derivative (ha : 0 < a) (ha₁ : a < 1) (hc₁ : 1 < c)
    (r : positiveRadius) (hr : a < r.val ∧ r.val < c) (z : radialUnitLink b) :
    letI := S.atlas; letI := S.manifold; letI := S.linkAtlas
    ∀ v : TangentSpace (𝓡 3) z, S.metric.inner (D.coneMap (r,z))
      (gradFun S.metric (radialPotential b) (D.coneMap (r,z)))
      (mfderiv (𝓡 3) (𝓡 4) (fun w => D.coneMap (r,w)) z v) = 0 := by
  let := S.atlas
  let := S.manifold
  let := S.linkAtlas
  intro v
  let F := fun w : L => D.coneMap (r,w)
  have hF : ContMDiff (𝓡 3) (𝓡 4) ∞ F := D.smooth_coneMap.comp (contMDiff_const.prodMk contMDiff_id)
  have he : radialPotential b ∘ F = fun _ => r.val ^ 2 :=
    funext (D.potential_coneMap ha ha₁ hc₁ r hr)
  have hd := mfderiv_comp z (S.smooth.mdifferentiable (by simp) (F z))
    (hF.mdifferentiable (by simp) z)
  rw [he,mfderiv_const] at hd
  exact (inner_gradFun _ _ _ _).trans (congrArg (fun A : V 3 →L[ℝ] ℝ => A v) hd.symm)

/-- The spatial differential at radius r multiplies the unit-link metric by r². -/
theorem angular_metric_identity (ha : 0 < a) (ha₁ : a < 1) (hc₁ : 1 < c)
    (r : positiveRadius) (hr : a < r.val ∧ r.val < c) (z : radialUnitLink b) :
    letI := S.atlas; letI := S.manifold; letI := S.linkAtlas; letI := S.linkManifold
    ∀ v w : TangentSpace (𝓡 3) z, S.metric.inner (D.coneMap (r,z))
      (mfderiv (𝓡 3) (𝓡 4) (fun y => D.coneMap (r,y)) z v)
      (mfderiv (𝓡 3) (𝓡 4) (fun y => D.coneMap (r,y)) z w) =
        r.val ^ 2 * S.linkMetric.inner z v w := by
  let := S.atlas
  let := S.manifold
  let := S.linkAtlas
  let := S.linkManifold
  intro v w
  rw [D.angular_derivative_coneMap,D.angular_derivative_coneMap]
  have h := D.pairing z.val (Real.log r.val) (by rw [z.property]; constructor <;> nlinarith)
    (by rw [z.property,mul_one,exp_twice_log (show 0 < r.val from r.property)]
        constructor <;> nlinarith [hr.1,hr.2])
    (mfderiv (𝓡 3) (𝓡 4) (Subtype.val : L → _) z v)
    (mfderiv (𝓡 3) (𝓡 4) (Subtype.val : L → _) z w)
  rw [exp_twice_log (show 0 < r.val from r.property)] at h
  rw [SmoothRadialRegion.linkMetric,SmoothRiemannianMetric.pullbackOfImmersion_inner]
  exact h

/-- On the entire buffered radial band the smooth parameterization pulls the original metric
back to the exact smooth warped metric dr²+r²g on the true unit level. -/
theorem coneMap_isometric_differential (ha : 0 < a) (ha₁ : a < 1) (hc₁ : 1 < c)
    (r : positiveRadius) (hr : a < r.val ∧ r.val < c) (z : radialUnitLink b) :
    letI := S.atlas; letI := S.manifold; letI := S.linkAtlas; letI := S.linkManifold
    ∀ v w : TangentSpace J (r,z), S.metric.inner (D.coneMap (r,z))
      (mfderiv J (𝓡 4) D.coneMap (r,z) v) (mfderiv J (𝓡 4) D.coneMap (r,z) w) =
      (smoothConeMetric S.linkMetric).inner (r,z) v w := by
  let := S.atlas
  let := S.manifold
  let := S.linkAtlas
  let := S.linkManifold
  intro v w
  let x := D.coneMap (r,z)
  let N := gradFun S.metric (radialPotential b) x
  let T := mfderiv (𝓡 3) (𝓡 4) (fun y => D.coneMap (r,y)) z
  have hd (u : TangentSpace J (r,z)) :
      mfderiv J (𝓡 4) D.coneMap (r,z) u = (u.1 / (2 * r.val)) • N + T u.2 :=
    (mfderiv_prod_eq_add_apply (D.smooth_coneMap.mdifferentiable (by simp) (r,z))).trans
      (congrArg (· + T u.2) (D.radial_derivative_coneMap ha ha₁ hc₁ r hr z u.1))
  have hn : S.metric.inner x N N = 4 * r.val ^ 2 :=
    (S.gradient_eq x).trans (congrArg (4 * ·) (D.potential_coneMap ha ha₁ hc₁ r hr z))
  have ho (u : TangentSpace (𝓡 3) z) : S.metric.inner x N (T u) = 0 :=
    D.orthogonal_angular_derivative ha ha₁ hc₁ r hr z u
  have ho' (u : TangentSpace (𝓡 3) z) : S.metric.inner x (T u) N = 0 :=
    (S.metric.symm x ..).trans (ho u)
  have ht := D.angular_metric_identity ha ha₁ hc₁ r hr z v.2 w.2
  change S.metric.inner x (T v.2) (T w.2) = _ at ht
  rw [hd v,hd w,smoothConeMetric_inner]
  change S.metric.inner x (_ + _) (_ + _) = _
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,hn,ho w.2,ho' v.2,ht]
  field_simp [(show 0 < r.val from r.property).ne']
  ring

end RadialDilation
end DifferentialGeometry.FourManifold
