import IndexTheory.Topology.DerivativeSphereHomotopy
import IndexTheory.Topology.SphereMapSmooth
import IndexTheory.Integration.OpenCylinderHomotopy
import IndexTheory.Integration.LinearSphereIntegral
import IndexTheory.Tensor.TopFormClosed

/-! # Sphere integrals near a nondegenerate zero

The canonical normalized field on every sufficiently small sphere has integral
sign(det Df(0)) against the normalized radial form. The proof uses the actual
smooth derivative homotopy and Stokes on its closed cylinder.
-/
noncomputable section
open Set Metric Manifold Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.LocalDegree
namespace IndexTheory
private local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3+1) := ⟨by simp⟩

/-- The normalized field integral near an isolated nondegenerate zero equals
the sign of its derivative. The returned radius isolates the zero, and the
map is the canonical sphere map already used by local degree. -/
theorem exists_sphere_integral_eq_sign_det
    {f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {s : Set (EuclideanSpace ℝ (Fin 4))}
    (A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (hzero : f 0 = 0) (hf : HasFDerivAt f (A : _ →L[ℝ] _) 0)
    (hs : IsOpen s) (h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ s)
    (hfs : ContDiffOn ℝ ∞ f s)
    (q : SmoothRiemannianMetric (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ R > 0, ∃ (hR : closedBall (0 : EuclideanSpace ℝ (Fin 4)) R ⊆ s)
      (hn : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) R, y ≠ 0 → f y ≠ 0),
      ∀ ρ : Ioc (0 : ℝ) R,
        integralTopForm q (sphereOrientation 3 (by decide))
          (DifferentialForm.pullback (smoothSphereMap (n := 3) (m := 3) hs hfs hR hn ρ)
            (smoothSphereMap (n := 3) (m := 3) hs hfs hR hn ρ).contMDiff
            ((1 / (2 * Real.pi ^ 2)) • DifferentialForm.pullback
              (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
              contMDiff_coe_sphere
              (DifferentialForm.radial (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.continuousDet))) =
        (SignType.sign (LinearMap.det A.toLinearMap) : ℝ) := by
  obtain ⟨r, hr, hrs, hn, hh⟩ := Analysis.exists_smooth_sphere_derivative_homotopy
    (n := 3) (m := 3) A hzero hf hs h0 hfs
  have hsmall : closedBall (0 : EuclideanSpace ℝ (Fin 4)) (r/2) ⊆ ball 0 r :=
    closedBall_subset_ball (by linarith)
  have hR := hsmall.trans hrs
  have hnonzero : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) (r/2),
      y ≠ 0 → f y ≠ 0 := fun y hy hy0 => hn y ⟨hsmall hy,hy0⟩
  refine ⟨r/2, by linarith, hR, hnonzero, ?_⟩
  intro ρ
  obtain ⟨h,U,_,hU,hH,_,h₀,h₁⟩ := hh ρ ρ.property.1 (by linarith [ρ.property.2])
  let f₀ : C^∞⟮𝓡 3, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1;
      𝓡 3, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1⟯ :=
    ⟨linearSphereDiffeomorph (n := 3) (m := 3) A,
      (linearSphereDiffeomorph (n := 3) (m := 3) A).contMDiff⟩
  let f₁ := smoothSphereMap (n := 3) (m := 3) hs hfs hR hnonzero ρ
  let η : DifferentialForm (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 :=
    (1 / (2 * Real.pi ^ 2)) • DifferentialForm.pullback
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      contMDiff_coe_sphere
      (DifferentialForm.radial (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.continuousDet)
  have hz : DifferentialForm.exteriorDerivative η = 0 :=
    DifferentialForm.exteriorDerivative_eq_zero_of_finrank η (by simp)
  have heq := integralTopForm_pullback_eq_of_open_cylinder q
    (sphereOrientation 3 (by decide)) η hz f₀ f₁ hU hH (fun x => by
      apply Subtype.ext
      exact (h₀ x).trans (linearSphereMap_apply A x).symm) (fun x => by
      apply Subtype.ext
      simpa only [f₁,smoothSphereMap_apply,zero_add] using h₁ x)
  exact heq.trans (integral_normalizedLinearMap_radial_four A q)

end IndexTheory
