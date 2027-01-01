import IndexTheory.Integration.NondegenerateSphereIntegral
import DifferentialGeometry.Topology.LocalDegree.Determinant

/-! # The normalized sphere integral is the independent homological local index -/
noncomputable section
open Set Metric Manifold Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.LocalDegree
namespace IndexTheory
private local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3+1) := ⟨by simp⟩

/-- A nondegenerate zero is isolated, and the integral of the canonical
normalized field on every sufficiently small sphere equals its independently
defined singular-homology local degree. -/
theorem exists_sphere_integral_eq_localDegree
    {f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {s : Set (EuclideanSpace ℝ (Fin 4))}
    (hzero : f 0 = 0) (hs : IsOpen s) (h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ s)
    (hfs : ContDiffOn ℝ ∞ f s)
    (hdet : LinearMap.det (fderiv ℝ f 0).toLinearMap ≠ 0)
    (q : SmoothRiemannianMetric (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ h : isolatedZero f 0, ∃ R > 0,
      ∃ (hR : closedBall (0 : EuclideanSpace ℝ (Fin 4)) R ⊆ s)
        (hn : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) R, y ≠ 0 → f y ≠ 0),
      ∀ ρ : Ioc (0 : ℝ) R,
        integralTopForm q (sphereOrientation 3 (by decide))
          (DifferentialForm.pullback (smoothSphereMap (n := 3) (m := 3) hs hfs hR hn ρ)
            (smoothSphereMap (n := 3) (m := 3) hs hfs hR hn ρ).contMDiff
            ((1 / (2 * Real.pi ^ 2)) • DifferentialForm.pullback
              (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
              contMDiff_coe_sphere
              (DifferentialForm.radial (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.continuousDet))) =
        (euclideanLocalDegree f 0 h : ℝ) := by
  have hd : DifferentiableAt ℝ f 0 := (hfs.contDiffAt (hs.mem_nhds h0)).differentiableAt (by simp)
  have hi := isolatedZero_of_det_fderiv_ne_zero (hs.mem_nhds h0) hfs.continuousOn hzero hd hdet
  let A := (fderiv ℝ f 0).toContinuousLinearEquivOfDetNeZero hdet
  obtain ⟨R,hRpos,hR,hn,hint⟩ := exists_sphere_integral_eq_sign_det A hzero hd.hasFDerivAt hs h0 hfs q
  refine ⟨hi,R,hRpos,hR,hn,?_⟩
  intro ρ
  rw [hint ρ,euclideanLocalDegree_eq_sign_det_fderiv hi hd hdet]
  change (SignType.sign (LinearMap.det (fderiv ℝ f 0).toLinearMap) : ℝ) = _
  generalize SignType.sign (LinearMap.det (fderiv ℝ f 0).toLinearMap) = a
  cases a <;> norm_num

end IndexTheory
