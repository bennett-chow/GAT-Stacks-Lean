import CylinderOrientation
import UnitArea
import IndexTheory.Topology.DerivativeSphereHomotopy
import IndexTheory.Topology.SphereMapSmooth
import IndexTheory.Integration.OpenCylinderHomotopy
import IndexTheory.Integration.LinearSphereIntegral
import IndexTheory.Tensor.TopFormClosed
import IndexTheory.Integration.NondegenerateSphereIntegral
import DifferentialGeometry.Topology.LocalDegree.Determinant
import IndexTheory.Geometry.MetricFrameLinearization
import IndexTheory.Topology.ModelOrientation
import DifferentialGeometry.Topology.VectorField.IndexLinearization
set_option maxHeartbeats 1600000

/-! Generalization of the corresponding IndexTheory arguments in the pinned Forms source. -/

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
variable {n : ℕ} [NeZero n]
private local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩

/-- The normalized field integral near an isolated nondegenerate zero equals
the sign of its derivative. The returned radius isolates the zero, and the
map is the canonical sphere map already used by local degree. -/
theorem exists_sphere_integral_eq_sign_det_general
    {f : EuclideanSpace ℝ (Fin (n+1)) → EuclideanSpace ℝ (Fin (n+1))}
    {s : Set (EuclideanSpace ℝ (Fin (n+1)))}
    (A : EuclideanSpace ℝ (Fin (n+1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n+1)))
    (hzero : f 0 = 0) (hf : HasFDerivAt f (A : _ →L[ℝ] _) 0)
    (hs : IsOpen s) (h0 : (0 : EuclideanSpace ℝ (Fin (n+1))) ∈ s)
    (hfs : ContDiffOn ℝ ∞ f s)
    (q : SmoothRiemannianMetric (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) :
    ∃ R > 0, ∃ (hR : closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) R ⊆ s)
      (hn : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) R, y ≠ 0 → f y ≠ 0),
      ∀ ρ : Ioc (0 : ℝ) R,
        integralTopForm q (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
          (DifferentialForm.pullback (smoothSphereMap (n := n) (m := n) hs hfs hR hn ρ)
            (smoothSphereMap (n := n) (m := n) hs hfs hR hn ρ).contMDiff
            ((1 / (sphereArea n)) • DifferentialForm.pullback
              (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 → EuclideanSpace ℝ (Fin (n+1)))
              contMDiff_coe_sphere
              (DifferentialForm.radial (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.continuousDet))) =
        (SignType.sign (LinearMap.det A.toLinearMap) : ℝ) := by
  obtain ⟨r, hr, hrs, hn, hh⟩ := Analysis.exists_smooth_sphere_derivative_homotopy
    (n := n) (m := n) A hzero hf hs h0 hfs
  have hsmall : closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) (r/2) ⊆ ball 0 r :=
    closedBall_subset_ball (by linarith)
  have hR := hsmall.trans hrs
  have hnonzero : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) (r/2),
      y ≠ 0 → f y ≠ 0 := fun y hy hy0 => hn y ⟨hsmall hy,hy0⟩
  refine ⟨r/2, by linarith, hR, hnonzero, ?_⟩
  intro ρ
  obtain ⟨h,U,_,hU,hH,_,h₀,h₁⟩ := hh ρ ρ.property.1 (by linarith [ρ.property.2])
  let f₀ : C^∞⟮𝓡 n, sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1;
      𝓡 n, sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1⟯ :=
    ⟨linearSphereDiffeomorph (n := n) (m := n) A,
      (linearSphereDiffeomorph (n := n) (m := n) A).contMDiff⟩
  let f₁ := smoothSphereMap (n := n) (m := n) hs hfs hR hnonzero ρ
  let η : DifferentialForm (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) n :=
    (1 / (sphereArea n)) • DifferentialForm.pullback
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 → EuclideanSpace ℝ (Fin (n+1)))
      contMDiff_coe_sphere
      (DifferentialForm.radial (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.continuousDet)
  have hz : DifferentialForm.exteriorDerivative η = 0 :=
    DifferentialForm.exteriorDerivative_eq_zero_of_finrank η (by simp)
  have heq := integralTopForm_pullback_eq_of_open_cylinder_general q
    (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n))) η hz f₀ f₁ hU hH (fun x => by
      apply Subtype.ext
      exact (h₀ x).trans (linearSphereMap_apply A x).symm) (fun x => by
      apply Subtype.ext
      simpa only [f₁,smoothSphereMap_apply,zero_add] using h₁ x)
  exact heq.trans (integral_normalizedLinearMap_radial_general A q)

end IndexTheory
end

/-! # The normalized sphere integral is the independent homological local index -/
noncomputable section
open Set Metric Manifold Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.LocalDegree
namespace IndexTheory
variable {n : ℕ} [NeZero n]
private local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩

/-- A nondegenerate zero is isolated, and the integral of the canonical
normalized field on every sufficiently small sphere equals its independently
defined singular-homology local degree. -/
theorem exists_sphere_integral_eq_localDegree_general
    {f : EuclideanSpace ℝ (Fin (n+1)) → EuclideanSpace ℝ (Fin (n+1))}
    {s : Set (EuclideanSpace ℝ (Fin (n+1)))}
    (hzero : f 0 = 0) (hs : IsOpen s) (h0 : (0 : EuclideanSpace ℝ (Fin (n+1))) ∈ s)
    (hfs : ContDiffOn ℝ ∞ f s)
    (hdet : LinearMap.det (fderiv ℝ f 0).toLinearMap ≠ 0)
    (q : SmoothRiemannianMetric (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) :
    ∃ h : isolatedZero f 0, ∃ R > 0,
      ∃ (hR : closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) R ⊆ s)
        (hn : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) R, y ≠ 0 → f y ≠ 0),
      ∀ ρ : Ioc (0 : ℝ) R,
        integralTopForm q (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
          (DifferentialForm.pullback (smoothSphereMap (n := n) (m := n) hs hfs hR hn ρ)
            (smoothSphereMap (n := n) (m := n) hs hfs hR hn ρ).contMDiff
            ((1 / (sphereArea n)) • DifferentialForm.pullback
              (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 → EuclideanSpace ℝ (Fin (n+1)))
              contMDiff_coe_sphere
              (DifferentialForm.radial (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.continuousDet))) =
        (euclideanLocalDegree f 0 h : ℝ) := by
  have hd : DifferentiableAt ℝ f 0 := (hfs.contDiffAt (hs.mem_nhds h0)).differentiableAt (by simp)
  have hi := isolatedZero_of_det_fderiv_ne_zero (hs.mem_nhds h0) hfs.continuousOn hzero hd hdet
  let A := (fderiv ℝ f 0).toContinuousLinearEquivOfDetNeZero hdet
  obtain ⟨R,hRpos,hR,hn,hint⟩ := exists_sphere_integral_eq_sign_det_general A hzero hd.hasFDerivAt hs h0 hfs q
  refine ⟨hi,R,hRpos,hR,hn,?_⟩
  intro ρ
  rw [hint ρ,euclideanLocalDegree_eq_sign_det_fderiv hi hd hdet]
  change (SignType.sign (LinearMap.det (fderiv ℝ f 0).toLinearMap) : ℝ) = _
  generalize SignType.sign (LinearMap.det (fderiv ℝ f 0).toLinearMap) = a
  cases a <;> norm_num

end IndexTheory
end

/-! # The actual orthonormal-component degree equals the manifold index -/
noncomputable section
open Bundle Manifold Set Module Filter
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.LocalDegree

namespace DifferentialGeometry.MetricUnitTangent
variable {n : ℕ} [NeZero n]
local notation "EN" => EuclideanSpace ℝ (Fin (n+1))

omit [NeZero n] in
private theorem basisEquiv_eq_sum (b : Basis (Fin (n+1)) ℝ EN) :
    ((EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.equiv b (Equiv.refl _)).toContinuousLinearEquiv.toContinuousLinearMap =
      ∑ i, (PiLp.proj 2 (fun _ : Fin (n+1) => ℝ) i).smulRight (b i) := by
  let B := ((EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.equiv b (Equiv.refl _)).toContinuousLinearEquiv
  apply ContinuousLinearMap.ext
  intro v
  change B v = _
  simp only [sum_apply,ContinuousLinearMap.smulRight_apply]
  change B v = ∑ i, v i • b i
  calc
    B v = B (∑ i, v i • (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis i) :=
      congrArg B ((EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.sum_repr v).symm
    _ = ∑ i, v i • b i := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul]
      congr 1
      change (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.equiv b (Equiv.refl _)
        ((EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis i) = b i
      simp only [Basis.equiv_apply,Equiv.refl_apply]


omit [NeZero n] in
private theorem orientation_map_comp (A B : EN ≃ₗ[ℝ] EN) (o : Orientation ℝ EN (Fin (n+1))) :
    Orientation.map (Fin (n+1)) (A.trans B) o =
      Orientation.map (Fin (n+1)) B (Orientation.map (Fin (n+1)) A o) := by
  induction o using Module.Ray.ind with
  | h v hv => rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M] [IsManifold (𝓡 (n+1)) ∞ M]

omit [NeZero n] in
/-- In a positive coordinate parametrization and positive smooth orthonormal
frame, the actual component map of a nondegenerate field has the same
homological local degree as the independently defined manifold vector-field
index. The component nondegeneracy is derived from the intrinsic linearization. -/
theorem exists_frameCoordinates_localDegree_eq_index_general
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (U : TopologicalSpace.Opens EN) (O : TopologicalSpace.Opens M)
    (Φ : U ≃ₘ⟮𝓡 (n+1),𝓡 (n+1)⟯ O)
    (hΦ : Φ.preservesOrientation
      ((ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation
        (by simp)).restrictOpen U) (o.restrictOpen O))
    (b : (y : U) → Basis (Fin (n+1)) ℝ (TangentSpace (𝓡 (n+1)) (Φ y).val))
    (hb : ∀ y i j, g.inner (Φ y).val (b y i) (b y j) = if i=j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 (n+1)) (𝓡 (n+1)).tangent ∞
      (fun y => (⟨(Φ y).val,b y i⟩ : TangentBundle (𝓡 (n+1)) M)))
    (a : U) (ho : (b a).orientation = o.orientation (Φ a).val)
    (Z : (x : M) → TangentSpace (𝓡 (n+1)) x)
    (hZ : ContMDiff (𝓡 (n+1)) (𝓡 (n+1)).tangent ∞ (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 (n+1)) M)))
    (hz : Z (Φ a).val = 0)
    (hdet : LinearMap.det
      (VectorField.linearizationAtZero (hZ.mdifferentiableAt (by simp)) hz).toLinearMap ≠ 0) :
    let f := Function.extend (Subtype.val : U → EN)
      (frameCoordinates b (fun y => Z (Φ y).val)) (fun _ => 0)
    ∃ hi : VectorField.HasContinuousIsolatedZero (𝓡 (n+1)) Z (Φ a).val,
    ∃ hf : isolatedZero f a.val,
      LinearMap.det (fderiv ℝ f a.val).toLinearMap ≠ 0 ∧
      euclideanLocalDegree f a.val hf = VectorField.index (𝓡 (n+1)) Z (Φ a).val hi := by
  let q : C^∞⟮𝓡 (n+1), U; 𝓡 (n+1), M⟯ :=
    ⟨(Subtype.val : O → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
  let c := frameCoordinates b (fun y => Z (Φ y).val)
  let f : EN → EN := Function.extend (Subtype.val : U → EN) c (fun _ => 0)
  let e := (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis
  let B : EN ≃L[ℝ] EN := (e.equiv (b a) (Equiv.refl _)).toContinuousLinearEquiv
  let Q : EN ≃L[ℝ] EN := Φ.mfderivToContinuousLinearEquiv (by simp) a
  let L : EN →L[ℝ] EN := VectorField.linearizationAtZero (hZ.mdifferentiableAt (by simp)) hz
  let A : EN ≃L[ℝ] EN := Q.trans B.symm
  have hq : mfderiv (𝓡 (n+1)) (𝓡 (n+1)) q a = Q.toContinuousLinearMap := by
    rw [show (q : U → M) = (Subtype.val : O → M) ∘ Φ from rfl,
      mfderiv_comp a ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (Φ.contMDiff.mdifferentiableAt (by simp)),mfderiv_subtype_val]
    exact ContinuousLinearMap.id_comp _
  have hd := frameCoordinates_fderiv_at_zero g U q b hb hs Z hZ a hz
  erw [← basisEquiv_eq_sum (b a)] at hd
  rw [hq] at hd
  have hdf : fderiv ℝ f a.val = B.symm.toContinuousLinearMap ∘L L ∘L Q.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    have hv := congrArg (fun K : EN →L[ℝ] EN => B.symm (K v)) hd
    change B.symm (B (fderiv ℝ f a.val v)) = B.symm (L (Q v)) at hv
    rw [ContinuousLinearEquiv.symm_apply_apply] at hv
    exact hv
  have hBbasis : e.map B.toLinearEquiv = b a := by
    ext i : 1
    change e.equiv (b a) (Equiv.refl _) (e i) = b a i
    simp only [Basis.equiv_apply,Equiv.refl_apply]
  have hBo : Orientation.map (Fin (n+1)) B.toLinearEquiv e.orientation = (b a).orientation := by
    rw [← Basis.orientation_map,hBbasis]
    rfl
  have hQo : Orientation.map (Fin (n+1)) Q.toLinearEquiv e.orientation = (b a).orientation :=
    (hΦ a).trans ho.symm
  have hAo : Orientation.map (Fin (n+1)) A.toLinearEquiv e.orientation = e.orientation := by
    change Orientation.map (Fin (n+1)) (Q.toLinearEquiv.trans B.symm.toLinearEquiv) e.orientation = _
    rw [orientation_map_comp,hQo,← hBo]
    exact (Orientation.map (Fin (n+1)) B.toLinearEquiv).symm_apply_apply e.orientation
  have hApos : 0 < LinearMap.det A.toLinearMap :=
    (Orientation.map_eq_iff_det_pos e.orientation A.toLinearEquiv (by simp)).mp hAo
  have hdfdet : LinearMap.det (fderiv ℝ f a.val).toLinearMap =
      LinearMap.det A.toLinearMap * LinearMap.det L.toLinearMap := by
    rw [hdf]
    change LinearMap.det (B.symm.toLinearMap.comp (L.toLinearMap.comp Q.toLinearMap)) =
      LinearMap.det (B.symm.toLinearMap.comp Q.toLinearMap) * LinearMap.det L.toLinearMap
    rw [LinearMap.det_comp,LinearMap.det_comp,LinearMap.det_comp]
    ring
  have hdne : LinearMap.det (fderiv ℝ f a.val).toLinearMap ≠ 0 := by
    rw [hdfdet]
    exact mul_ne_zero hApos.ne' hdet
  have hc := contMDiff_frameCoordinates g q b hb hs (fun y => Z (q y)) (hZ.comp q.contMDiff)
  have hf : ContDiffOn ℝ ∞ f U := by
    intro x hx
    have hcx : ContMDiffAt (𝓡 (n+1)) (𝓡 (n+1)) ∞ (f ∘ (Subtype.val : U → EN)) ⟨x,hx⟩ := by
      rw [show f ∘ (Subtype.val : U → EN) = c from Function.extend_comp Subtype.val_injective _ _]
      exact hc ⟨x,hx⟩
    exact (contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp hcx)).contDiffWithinAt
  have hf0 : f a.val = 0 := by
    rw [show f a.val = c a from congrFun (Function.extend_comp Subtype.val_injective c (fun _ => 0)) a]
    simp [c,frameCoordinates,hz]
  have hfd := (hf.contDiffAt (U.isOpen.mem_nhds a.property)).differentiableAt (by simp)
  have hfi := isolatedZero_of_det_fderiv_ne_zero (U.isOpen.mem_nhds a.property)
    hf.continuousOn hf0 hfd hdne
  have hi := VectorField.hasContinuousIsolatedZero_of_det_linearizationAtZero_ne_zero (𝓡 (n+1))
    ⟨univ,Filter.univ_mem,hZ.continuous.continuousOn⟩ (hZ.mdifferentiableAt (by simp)) hz hdet
  refine ⟨hi,hfi,hdne,?_⟩
  rw [euclideanLocalDegree_eq_sign_det_fderiv hfi hfd hdne,
    VectorField.index_eq_sign_det_linearizationAtZero (𝓡 (n+1)) hi (hZ.mdifferentiableAt (by simp)) hdet,
    hdfdet,sign_mul]
  simp only [sign_pos hApos,one_mul]
  rfl

end DifferentialGeometry.MetricUnitTangent
end
