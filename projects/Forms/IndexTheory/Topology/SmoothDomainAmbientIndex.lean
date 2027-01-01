import IndexTheory.Topology.SmoothDomainAmbientField
import DifferentialGeometry.Topology.VectorField.InteriorIndexLinearization

/-! # Interior index and nondegeneracy of the actual ambient extension -/
noncomputable section
open Bundle Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M]
  {K : Set M} (C : SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K)

omit [T2Space M] in
/-- An actual smooth ambient germ of a domain field has the same determinant
of its intrinsic linearization. The germ uses the literal domain inclusion. -/
theorem det_linearization_ambient_field_germ :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ (V : (x : K) → TangentSpace (𝓡∂ (n+1)) x)
      (hV : ContMDiff (𝓡∂ (n+1)) (𝓡∂ (n+1)).tangent ∞
        (fun x => (⟨x,V x⟩ : TangentBundle (𝓡∂ (n+1)) K)))
      (Z : (x : M) → TangentSpace (𝓡 (n+1)) x)
      (hZ : ContMDiff (𝓡 (n+1)) (𝓡 (n+1)).tangent ∞
        (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 (n+1)) M)))
      (p : K) (_ : p.val ∈ interior K) (hz : V p = 0)
      (hz' : Z p.val = 0),
      (∀ᶠ x in 𝓝 p, Z x.val =
        mfderiv (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → M) x (V x)) →
      LinearMap.det (VectorField.linearizationAtZero (hZ.mdifferentiableAt (by simp)) hz').toLinearMap =
      LinearMap.det (VectorField.linearizationAtZero (hV.mdifferentiableAt (by simp)) hz).toLinearMap := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro V hV Z hZ p hp hz hz' heq
  have hrelated : tangentMap (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → M) ∘
      (fun x => (⟨x,V x⟩ : TangentBundle (𝓡∂ (n+1)) K)) =ᶠ[𝓝 p]
      (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 (n+1)) M)) ∘ Subtype.val := by
    filter_upwards [heq] with x hx
    exact congrArg (fun v => (⟨x.val,v⟩ : TangentBundle (𝓡 (n+1)) M)) hx.symm
  have hL := VectorField.linearizationAtZero_intertwining_of_eventuallyEq
    (C.contMDiff_subtype_val.contMDiffAt.of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
    (hV.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp)) hz hz' hrelated
  have hi : (mfderiv (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → M) p).IsInvertible :=
    VectorField.isInvertible_mfderiv_partialDiffeomorph
      (C.interiorPartialDiffeomorph p) (by simp) hp
  obtain ⟨e,he⟩ := hi
  have hconj : VectorField.linearizationAtZero (hZ.mdifferentiableAt (by simp)) hz' =
      e.toContinuousLinearMap ∘L VectorField.linearizationAtZero
        (hV.mdifferentiableAt (by simp)) hz ∘L e.symm.toContinuousLinearMap := by
    ext v
    have hv := congrArg (fun L => L (e.symm v)) hL
    change mfderiv (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → M) p
        (VectorField.linearizationAtZero (hV.mdifferentiableAt (by simp)) hz (e.symm v)) =
      VectorField.linearizationAtZero (hZ.mdifferentiableAt (by simp)) hz'
        (mfderiv (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → M) p (e.symm v)) at hv
    change e.toContinuousLinearMap = mfderiv (𝓡∂ (n+1)) (𝓡 (n+1))
      (Subtype.val : K → M) p at he
    rw [← he] at hv
    change e (VectorField.linearizationAtZero (hV.mdifferentiableAt (by simp)) hz (e.symm v)) =
      VectorField.linearizationAtZero (hZ.mdifferentiableAt (by simp)) hz' (e (e.symm v)) at hv
    rw [e.apply_symm_apply] at hv
    exact hv.symm
  rw [hconj]
  exact LinearMap.det_conj _ e.toLinearEquiv

/-- A nondegenerate interior zero of a smooth domain field admits a globally
smooth ambient realization with the same intrinsic linearization determinant
and the same independently defined vector-field index. The ambient germ
explicitly identifies this field with the given domain field. -/
theorem exists_nondegenerate_ambient_field_germ :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ (V : (x : K) → TangentSpace (𝓡∂ (n+1)) x)
      (hV : ContMDiff (𝓡∂ (n+1)) (𝓡∂ (n+1)).tangent ∞
        (fun x => (⟨x,V x⟩ : TangentBundle (𝓡∂ (n+1)) K)))
      (p : K) (_ : p.val ∈ interior K) (hz : V p = 0),
      LinearMap.det (VectorField.linearizationAtZero (hV.mdifferentiableAt (by simp)) hz).toLinearMap ≠ 0 →
    ∃ hi : VectorField.HasContinuousIsolatedZero (𝓡∂ (n+1)) V p,
    ∃ (Z : (x : M) → TangentSpace (𝓡 (n+1)) x),
    ∃ hZ : ContMDiff (𝓡 (n+1)) (𝓡 (n+1)).tangent ∞
        (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 (n+1)) M)),
    ∃ hz' : Z p.val = 0,
      LinearMap.det (VectorField.linearizationAtZero (hZ.mdifferentiableAt (by simp)) hz').toLinearMap ≠ 0 ∧
      (∀ᶠ x in 𝓝 p.val, ∀ hx : x ∈ K, Z x =
        mfderiv (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → M) ⟨x,hx⟩ (V ⟨x,hx⟩)) ∧
    ∃ hiZ : VectorField.HasContinuousIsolatedZero (𝓡 (n+1)) Z p.val,
    ∃ hiP : (𝓡∂ (n+1)).IsInteriorPoint p,
      VectorField.index (𝓡 (n+1)) Z p.val hiZ =
        VectorField.interiorIndex (𝓡∂ (n+1)) V p hi hiP := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro V hV p hp hz hdet
  have hiP : (𝓡∂ (n+1)).IsInteriorPoint p :=
    ((C.isLocalDiffeomorphAt_subtype_val hp).isInteriorPoint_iff (by simp)).mpr
      BoundarylessManifold.isInteriorPoint
  have hi := VectorField.hasContinuousIsolatedZero_of_isInteriorPoint_det_ne_zero
    (𝓡∂ (n+1)) hiP ⟨univ,Filter.univ_mem,hV.continuous.continuousOn⟩
    (hV.mdifferentiableAt (by simp)) hz hdet
  obtain ⟨Z,hZ,hgerm⟩ := C.exists_smooth_ambient_field_germ V hV p hp
  have hdomain : ∀ᶠ x in 𝓝 p, Z x.val =
      mfderiv (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → M) x (V x) := by
    filter_upwards [C.contMDiff_subtype_val.continuous.continuousAt.eventually hgerm] with x hx
    exact hx x.property
  have hz' : Z p.val = 0 := by
    rw [hdomain.self_of_nhds,hz,map_zero]
  have heq := C.det_linearization_ambient_field_germ V hV Z hZ p hp hz hz' hdomain
  have hdZ : LinearMap.det (VectorField.linearizationAtZero
      (hZ.mdifferentiableAt (by simp)) hz').toLinearMap ≠ 0 := by
    rw [heq]
    exact hdet
  have hiZ := VectorField.hasContinuousIsolatedZero_of_det_linearizationAtZero_ne_zero
    (𝓡 (n+1)) ⟨univ,Filter.univ_mem,hZ.continuous.continuousOn⟩
    (hZ.mdifferentiableAt (by simp)) hz' hdZ
  refine ⟨hi,Z,hZ,hz',hdZ,hgerm,hiZ,hiP,?_⟩
  rw [VectorField.index_eq_sign_det_linearizationAtZero (𝓡 (n+1)) hiZ
      (hZ.mdifferentiableAt (by simp)) hdZ,
    VectorField.interiorIndex_eq_sign_det_linearizationAtZero (𝓡∂ (n+1)) hiP hi
      (hV.mdifferentiableAt (by simp)) hdet,heq]

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
