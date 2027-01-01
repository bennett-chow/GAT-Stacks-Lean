import RicciFlow.CheegerNaber2015.FourManifold.FixedRound.Model
import RicciFlow.CheegerNaber2015.FourManifold.QuotientCone.Cover

/-! Exact marked smooth quotient parameters on any buffered shell of the original pointed limit. -/
noncomputable section
open Set Manifold Function Metric.SplitCone
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {Y : Type*} [MetricSpace Y] {b : Y} {a c : ℝ}
namespace RoundRadialModel
variable (M : RoundRadialModel b) (D : RadialDilation M.region (a ^ 2) (c ^ 2))

/-- Smooth quotient-polar parameters with ambient target the original punctured ball.
Only the restriction to the marked annulus is used outside purely smooth statements. -/
def parameters (p : positiveRadius × M.quotient.Q) : puncturedFourBall b :=
  letI := M.region.linkAtlas
  D.coneMap (p.1,M.angular.symm p.2)

theorem smooth_parameters :
    letI := M.region.atlas
    ContMDiff J (𝓡 4) ∞ (M.parameters D) := by
  let := M.region.atlas
  let := M.region.linkAtlas
  exact D.smooth_coneMap.comp (contMDiff_fst.prodMk (M.angular.symm.contMDiff.comp contMDiff_snd))

/-- The genuine whole marked shell is smoothly diffeomorphic to the product with the
same spherical quotient used by the parameter map. -/
def shellParameters (ha : 0 < a) (ha₁ : a < 1) (hc₁ : 1 < c) :
    letI := M.region.atlas
    (radialInterval a c × M.quotient.Q) ≃ₘ⟮J, 𝓡 4⟯ radialShell b a c :=
  letI := M.region.atlas
  letI := M.region.linkAtlas
  ((Diffeomorph.refl 𝓘(ℝ) (radialInterval a c) ∞).prodCongr M.angular.symm).trans
    (D.shellDiffeomorph ha ha₁ hc₁)

/-- Original marked distance of each smooth quotient parameter equals its polar radius. -/
theorem radius_parameters (ha : 0 < a) (ha₁ : a < 1) (hc₁ : 1 < c)
    (r : positiveRadius) (hr : a < r.val ∧ r.val < c) (z : M.quotient.Q) :
    markedRadius b (M.parameters D (r,z)) = r.val :=
  letI := M.region.linkAtlas
  D.radius_flow_unit ha ha₁ hc₁ ⟨r.val,hr⟩ (M.angular.symm z)

/-- The smooth whole-shell diffeomorphism is the same polar map evaluated at the actual radius. -/
theorem shellParameters_apply (ha : 0 < a) (ha₁ : a < 1) (hc₁ : 1 < c)
    (r : radialInterval a c) (z : M.quotient.Q) :
    letI := M.region.atlas
    ((M.shellParameters D ha ha₁ hc₁ (r,z)).val) =
      M.parameters D (⟨r.val,ha.trans r.property.1⟩,z) := rfl

/-- The true limit metric pulls back to the canonical cone metric of the actual round quotient. -/
theorem parameters_isometric_differential (ha : 0 < a) (ha₁ : a < 1) (hc₁ : 1 < c)
    (p : positiveRadius × M.quotient.Q) (hp : a < p.1.val ∧ p.1.val < c) :
    letI := M.region.atlas; letI := M.region.manifold
    ∀ v w : TangentSpace J p, M.region.metric.inner (M.parameters D p)
      (mfderiv J (𝓡 4) (M.parameters D) p v) (mfderiv J (𝓡 4) (M.parameters D) p w) =
        (smoothConeMetric M.quotient.gQuot).inner p v w := by
  let := M.region.atlas
  let := M.region.manifold
  let := M.region.linkAtlas
  let := M.region.linkManifold
  let T := Prod.map (id : positiveRadius → positiveRadius) M.angular.symm
  have hT : ContMDiff J J ∞ T := contMDiff_fst.prodMk (M.angular.symm.contMDiff.comp contMDiff_snd)
  have hd (v : TangentSpace J p) : mfderiv J J T p v =
      (v.1,mfderiv (𝓡 3) (𝓡 3) M.angular.symm p.2 v.2) := by
    change mfderiv J J (Prod.map id M.angular.symm) p v = _
    rw [mfderiv_prodMap mdifferentiableAt_id
      (M.angular.symm.mdifferentiable (by simp) _),mfderiv_id]
    rfl
  intro v w
  change M.region.metric.inner (D.coneMap (T p)) (mfderiv J (𝓡 4) (D.coneMap ∘ T) p v)
    (mfderiv J (𝓡 4) (D.coneMap ∘ T) p w) = _
  rw [mfderiv_comp p (D.smooth_coneMap.mdifferentiable (by simp) _)
    (hT.mdifferentiable (by simp) p)]
  change M.region.metric.inner (D.coneMap (T p)) (mfderiv J (𝓡 4) D.coneMap (T p) _)
    (mfderiv J (𝓡 4) D.coneMap (T p) _) = _
  refine (D.coneMap_isometric_differential ha ha₁ hc₁ p.1 hp (M.angular.symm p.2)
    (mfderiv J J T p v) (mfderiv J J T p w)).trans ?_
  rw [smoothConeMetric_inner,smoothConeMetric_inner,hd,hd]
  change v.1 * w.1 + p.1.val ^ 2 * M.region.linkMetric.inner (M.angular.symm p.2)
      (mfderiv _ _ M.angular.symm p.2 v.2) (mfderiv _ _ M.angular.symm p.2 w.2) = _
  have hm : Diffeomorph.pullbackMetricCross M.region.linkMetric M.angular.symm = M.quotient.gQuot :=
    Diffeomorph.pullbackMetricCross_symm_eq_iff.mp M.angularMetric
  have he := congrArg (fun g : SmoothRiemannianMetric (𝓡 3) M.quotient.Q => g.inner p.2 v.2 w.2) hm
  have hQ := (Diffeomorph.pullbackMetricCross_inner M.region.linkMetric M.angular.symm
    p.2 (v.2 : TangentSpace (𝓡 3) p.2) (w.2 : TangentSpace (𝓡 3) p.2)).symm.trans he
  exact congrArg (v.1 * w.1 + p.1.val ^ 2 * ·) hQ

end RoundRadialModel
end DifferentialGeometry.FourManifold
