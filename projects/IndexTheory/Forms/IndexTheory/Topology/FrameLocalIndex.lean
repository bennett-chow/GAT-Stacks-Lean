import IndexTheory.Geometry.MetricFrameLinearization
import IndexTheory.Topology.ModelOrientation
import DifferentialGeometry.Topology.VectorField.IndexLinearization

/-! # The actual orthonormal-component degree equals the manifold index -/
noncomputable section
open Bundle Manifold Set Module Filter
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.LocalDegree

namespace DifferentialGeometry.MetricUnitTangent
local notation "E4" => EuclideanSpace ℝ (Fin 4)

private theorem basisEquiv_eq_sum (b : Basis (Fin 4) ℝ E4) :
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv b (Equiv.refl _)).toContinuousLinearEquiv.toContinuousLinearMap =
      ∑ i, (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i).smulRight (b i) := by
  let B := ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv b (Equiv.refl _)).toContinuousLinearEquiv
  apply ContinuousLinearMap.ext
  intro v
  change B v = _
  simp only [sum_apply,ContinuousLinearMap.smulRight_apply]
  change B v = ∑ i, v i • b i
  calc
    B v = B (∑ i, v i • (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i) :=
      congrArg B ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.sum_repr v).symm
    _ = ∑ i, v i • b i := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul]
      congr 1
      change (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv b (Equiv.refl _)
        ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i) = b i
      simp only [Basis.equiv_apply,Equiv.refl_apply]


private theorem orientation_map_comp (A B : E4 ≃ₗ[ℝ] E4) (o : Orientation ℝ E4 (Fin 4)) :
    Orientation.map (Fin 4) (A.trans B) o =
      Orientation.map (Fin 4) B (Orientation.map (Fin 4) A o) := by
  induction o using Module.Ray.ind with
  | h v hv => rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]

/-- In a positive coordinate parametrization and positive smooth orthonormal
frame, the actual component map of a nondegenerate field has the same
homological local degree as the independently defined manifold vector-field
index. The component nondegeneracy is derived from the intrinsic linearization. -/
theorem exists_frameCoordinates_localDegree_eq_index
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (U : TopologicalSpace.Opens E4) (O : TopologicalSpace.Opens M)
    (Φ : U ≃ₘ⟮𝓡 4,𝓡 4⟯ O)
    (hΦ : Φ.preservesOrientation
      ((ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
        (by simp)).restrictOpen U) (o.restrictOpen O))
    (b : (y : U) → Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (Φ y).val))
    (hb : ∀ y i j, g.inner (Φ y).val (b y i) (b y j) = if i=j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨(Φ y).val,b y i⟩ : TangentBundle (𝓡 4) M)))
    (a : U) (ho : (b a).orientation = o.orientation (Φ a).val)
    (Z : (x : M) → TangentSpace (𝓡 4) x)
    (hZ : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 4) M)))
    (hz : Z (Φ a).val = 0)
    (hdet : LinearMap.det
      (VectorField.linearizationAtZero (hZ.mdifferentiableAt (by simp)) hz).toLinearMap ≠ 0) :
    let f := Function.extend (Subtype.val : U → E4)
      (frameCoordinates b (fun y => Z (Φ y).val)) (fun _ => 0)
    ∃ hi : VectorField.HasContinuousIsolatedZero (𝓡 4) Z (Φ a).val,
    ∃ hf : isolatedZero f a.val,
      LinearMap.det (fderiv ℝ f a.val).toLinearMap ≠ 0 ∧
      euclideanLocalDegree f a.val hf = VectorField.index (𝓡 4) Z (Φ a).val hi := by
  let q : C^∞⟮𝓡 4, U; 𝓡 4, M⟯ :=
    ⟨(Subtype.val : O → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
  let c := frameCoordinates b (fun y => Z (Φ y).val)
  let f : E4 → E4 := Function.extend (Subtype.val : U → E4) c (fun _ => 0)
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let B : E4 ≃L[ℝ] E4 := (e.equiv (b a) (Equiv.refl _)).toContinuousLinearEquiv
  let Q : E4 ≃L[ℝ] E4 := Φ.mfderivToContinuousLinearEquiv (by simp) a
  let L : E4 →L[ℝ] E4 := VectorField.linearizationAtZero (hZ.mdifferentiableAt (by simp)) hz
  let A : E4 ≃L[ℝ] E4 := Q.trans B.symm
  have hq : mfderiv (𝓡 4) (𝓡 4) q a = Q.toContinuousLinearMap := by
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
    have hv := congrArg (fun K : E4 →L[ℝ] E4 => B.symm (K v)) hd
    change B.symm (B (fderiv ℝ f a.val v)) = B.symm (L (Q v)) at hv
    rw [ContinuousLinearEquiv.symm_apply_apply] at hv
    exact hv
  have hBbasis : e.map B.toLinearEquiv = b a := by
    ext i : 1
    change e.equiv (b a) (Equiv.refl _) (e i) = b a i
    simp only [Basis.equiv_apply,Equiv.refl_apply]
  have hBo : Orientation.map (Fin 4) B.toLinearEquiv e.orientation = (b a).orientation := by
    rw [← Basis.orientation_map,hBbasis]
    rfl
  have hQo : Orientation.map (Fin 4) Q.toLinearEquiv e.orientation = (b a).orientation :=
    (hΦ a).trans ho.symm
  have hAo : Orientation.map (Fin 4) A.toLinearEquiv e.orientation = e.orientation := by
    change Orientation.map (Fin 4) (Q.toLinearEquiv.trans B.symm.toLinearEquiv) e.orientation = _
    rw [orientation_map_comp,hQo,← hBo]
    exact (Orientation.map (Fin 4) B.toLinearEquiv).symm_apply_apply e.orientation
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
    have hcx : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (f ∘ (Subtype.val : U → E4)) ⟨x,hx⟩ := by
      rw [show f ∘ (Subtype.val : U → E4) = c from Function.extend_comp Subtype.val_injective _ _]
      exact hc ⟨x,hx⟩
    exact (contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp hcx)).contDiffWithinAt
  have hf0 : f a.val = 0 := by
    rw [show f a.val = c a from congrFun (Function.extend_comp Subtype.val_injective c (fun _ => 0)) a]
    simp [c,frameCoordinates,hz]
  have hfd := (hf.contDiffAt (U.isOpen.mem_nhds a.property)).differentiableAt (by simp)
  have hfi := isolatedZero_of_det_fderiv_ne_zero (U.isOpen.mem_nhds a.property)
    hf.continuousOn hf0 hfd hdne
  have hi := VectorField.hasContinuousIsolatedZero_of_det_linearizationAtZero_ne_zero (𝓡 4)
    ⟨univ,Filter.univ_mem,hZ.continuous.continuousOn⟩ (hZ.mdifferentiableAt (by simp)) hz hdet
  refine ⟨hi,hfi,hdne,?_⟩
  rw [euclideanLocalDegree_eq_sign_det_fderiv hfi hfd hdne,
    VectorField.index_eq_sign_det_linearizationAtZero (𝓡 4) hi (hZ.mdifferentiableAt (by simp)) hdet,
    hdfdet,sign_mul]
  simp only [sign_pos hApos,one_mul]
  rfl

end DifferentialGeometry.MetricUnitTangent
