import IndexTheory.Geometry.PositiveBallFrame
import IndexTheory.Residue.NondegenerateManifoldResidue

/-! # The local residue at a nondegenerate zero, with coordinates produced -/
noncomputable section
open Bundle Manifold Set Metric Module TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent

namespace IndexTheory.Residue
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private local instance : Fact (finrank ℝ E4 = 3+1) := ⟨by simp⟩
variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- A nondegenerate zero of the actual smooth field admits positive coordinate
balls on which its normalized angular residue equals the intrinsic index.
The chart and metric frame are produced; nonvanishing holds on the entire
punctured small ball. -/
theorem exists_residue_ball_of_nondegenerate_zero
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (Z : (x : M) → TangentSpace (𝓡 4) x)
    (hZ : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 4) M)))
    (p : M) (hz : Z p = 0)
    (hdet : LinearMap.det
      (DifferentialGeometry.VectorField.linearizationAtZero (hZ.mdifferentiableAt (by simp)) hz).toLinearMap ≠ 0)
    (σ : SmoothRiemannianMetric (𝓡 3) S3) :
    ∃ hi : DifferentialGeometry.VectorField.HasContinuousIsolatedZero (𝓡 4) Z p,
    ∃ (ρ : ℝ) (hρ : 0 < ρ), ∃ V : Opens M,
    ∃ Φ : (⟨ball (0 : E4) ρ,isOpen_ball⟩ : Opens E4) ≃ₘ⟮𝓡 4,𝓡 4⟯ V,
      (Φ ⟨0,mem_ball_self hρ⟩).val = p ∧
      Φ.preservesOrientation
        ((ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
          (by simp)).restrictOpen ⟨ball (0 : E4) ρ,isOpen_ball⟩) (o.restrictOpen V) ∧
    let U : Opens E4 := ⟨ball (0 : E4) ρ,isOpen_ball⟩
    let q : C^∞⟮𝓡 4, U; 𝓡 4, M⟯ :=
      ⟨(Subtype.val : V → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
    ∃ R > 0, ∃ hR : R < ρ,
      (∀ y : U, ‖y.val‖ ≤ R → y.val ≠ 0 → Z (q y) ≠ 0) ∧
      ∀ r : Ioc (0 : ℝ) R,
      ∃ hne : ∀ x : S3, Z (q (boundaryCoordinates r.property.1 (r.property.2.trans_lt hR) x)) ≠ 0,
    let top := normalizeAlong g (q.comp (boundaryCoordinates r.property.1 (r.property.2.trans_lt hR)))
      (fun x => Z (q (boundaryCoordinates r.property.1 (r.property.2.trans_lt hR) x)))
      (hZ.comp (q.comp (boundaryCoordinates r.property.1 (r.property.2.trans_lt hR))).contMDiff) hne
    integralTopForm σ (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback top top.contMDiff (AngularForm.four g o)) +
    integralTopFormOn g o (EulerForm.four g o)
      (q '' ((Subtype.val : U → E4) ⁻¹' closedBall (0 : E4) r.val)) =
    (DifferentialGeometry.VectorField.index (𝓡 4) Z p hi : ℝ) := by
  obtain ⟨ρ,hρ,V,Φ,hcenter,hΦ,b,hb,hs,ho⟩ := exists_positive_ball_chart_frame (by decide) g o p
  subst p
  let U : Opens E4 := ⟨ball (0 : E4) ρ,isOpen_ball⟩
  let q : C^∞⟮𝓡 4, U; 𝓡 4, M⟯ :=
    ⟨(Subtype.val : V → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
  have hz' : Z (Φ ⟨0,mem_ball_self hρ⟩).val = 0 := hz
  have hd' : LinearMap.det
      (DifferentialGeometry.VectorField.linearizationAtZero (hZ.mdifferentiableAt (by simp)) hz').toLinearMap ≠ 0 := by
    exact hdet
  obtain ⟨hi,R,hRpos,hRρ,hres⟩ := exists_field_residue_eq_index hρ g o V Φ hΦ b hb hs
    (ho ⟨0,mem_ball_self hρ⟩) Z hZ hz' hd' σ
  have hip : DifferentialGeometry.VectorField.HasContinuousIsolatedZero (𝓡 4) Z (Φ ⟨0,mem_ball_self hρ⟩).val := hi
  refine ⟨hip,ρ,hρ,V,Φ,rfl,hΦ,R,hRpos,hRρ,?_,?_⟩
  · intro y hy hyn
    have hynorm : 0 < ‖y.val‖ := norm_pos_iff.mpr hyn
    let r : Ioc (0 : ℝ) R := ⟨‖y.val‖,hynorm,hy⟩
    let x : S3 := ⟨‖y.val‖⁻¹ • y.val,by
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hynorm),
        inv_mul_cancel₀ hynorm.ne']⟩
    obtain ⟨hne,_⟩ := hres r
    have he : boundaryCoordinates r.property.1 (r.property.2.trans_lt hRρ) x = y := by
      apply Subtype.ext
      change ‖y.val‖ • (‖y.val‖⁻¹ • y.val) = y.val
      rw [smul_smul,mul_inv_cancel₀ hynorm.ne',one_smul]
    have hnex := hne x
    change Z (q (boundaryCoordinates r.property.1 (r.property.2.trans_lt hRρ) x)) ≠ 0 at hnex
    rw [he] at hnex
    exact hnex
  · intro r
    obtain ⟨hne,hr⟩ := hres r
    refine ⟨hne,?_⟩
    exact hr

end IndexTheory.Residue
