import RicciFlow.CheegerNaber2015.FourManifold.RadialLink.Projection
import RicciFlow.CheegerNaber2015.FourManifold.Cone.Metric
import DifferentialGeometry.Topology.Manifold.OpenSubtypeDifferential

/-! The spatial and radial differentials of the true marked angular parameterization. -/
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

/-- The smooth map on the entire positive cone that is the true radial parameterization
on the indicated annulus. Its time map at radius one fixes the unit link pointwise. -/
def coneMap (p : positiveRadius × L) : puncturedFourBall b := D.flow (Real.log p.1.val) p.2.val

theorem smooth_coneMap : letI := S.atlas; letI := S.linkAtlas;
    ContMDiff J (𝓡 4) ∞ D.coneMap := by
  let := S.atlas
  let := S.linkAtlas
  have hlog : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun r : positiveRadius => Real.log r.val) :=
    fun r => (Real.contDiffAt_log.mpr r.property.ne').contMDiffAt.comp r (contMDiff_subtype_val r)
  exact D.smooth.comp ((hlog.comp contMDiff_fst).prodMk (S.linkImmersion.1.comp contMDiff_snd))

/-- The marked squared-distance function pulls back to the square of the true radial coordinate. -/
theorem potential_coneMap (ha : 0 < a) (ha₁ : a < 1) (hc₁ : 1 < c) (r : positiveRadius)
    (hr : a < r.val ∧ r.val < c) (z : L) : radialPotential b (D.coneMap (r,z)) = r.val ^ 2 := by
  have h := D.radius_flow_unit ha ha₁ hc₁ (⟨r.val,hr⟩ : radialInterval a c) z
  exact congrArg (· ^ 2) h

/-- The radial differential is the radial half-gradient divided by the actual radius. -/
theorem radial_derivative_coneMap (ha : 0 < a) (ha₁ : a < 1) (hc₁ : 1 < c) (r : positiveRadius)
    (hr : a < r.val ∧ r.val < c) (z : L) (u : ℝ) :
    letI := S.atlas; letI := S.manifold
    mfderiv 𝓘(ℝ) (𝓡 4) (fun t => D.coneMap (t,z)) r u =
      (u / (2 * r.val)) • gradFun S.metric (radialPotential b) (D.coneMap (r,z)) := by
  let := S.atlas
  let := S.manifold
  have hpot := D.potential_coneMap ha ha₁ hc₁ r hr z
  have hvel := D.velocity z.val (Real.log r.val) (by
    change radialPotential b (D.coneMap (r,z)) ∈ Icc _ _
    rw [hpot]; constructor <;> nlinarith [hr.1,hr.2])
  have hdlog := (hasMFDerivAt_iff_hasFDerivAt.mpr (Real.hasDerivAt_log r.property.ne').hasFDerivAt)
    |>.comp r (hasMFDerivAt_subtype_val (I := 𝓘(ℝ)) positiveRadius r)
  have hp := hvel.comp r hdlog
  have h := congrArg (fun A : ℝ →L[ℝ] V 4 => A u) hp.mfderiv
  change mfderiv 𝓘(ℝ) (𝓡 4) (fun t => D.coneMap (t,z)) r u =
    (u * r.val⁻¹) • ((1 / 2 : ℝ) • gradFun S.metric _ _) at h
  rw [h,smul_smul]
  congr 1
  field_simp [(show 0 < r.val from r.property).ne']

/-- The angular derivative of the cone parameterization is precisely the spatial derivative
of the time map applied to the unit-level tangent vector. -/
theorem angular_derivative_coneMap (r : positiveRadius) (z : L) :
    letI := S.atlas; letI := S.linkAtlas
    ∀ u : TangentSpace (𝓡 3) z, mfderiv (𝓡 3) (𝓡 4) (fun w => D.coneMap (r,w)) z u =
      mfderiv (𝓡 4) (𝓡 4) (D.flow (Real.log r.val)) z.val
        (mfderiv (𝓡 3) (𝓡 4) (Subtype.val : L → _) z u) := by
  let := S.atlas
  let := S.linkAtlas
  intro u
  change mfderiv (𝓡 3) (𝓡 4) (D.flow (Real.log r.val) ∘ Subtype.val) z u = _
  rw [mfderiv_comp z ((D.flow _).mdifferentiable (by simp) _) (S.linkImmersion.1.mdifferentiable
    (by simp) _)]
  rfl

end RadialDilation
end DifferentialGeometry.FourManifold
