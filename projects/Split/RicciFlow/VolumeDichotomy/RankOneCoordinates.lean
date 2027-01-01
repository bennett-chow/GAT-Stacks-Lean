import RicciFlow.VolumeDichotomy.RankOneFrame

/-! # Local analyticity in an arbitrary orthonormal frame -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Filter
open scoped Topology Matrix.Norms.Frobenius ContDiff
namespace RicciFlow.VolumeDichotomy

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
private abbrev Vect := Fin 3 → ℝ

private theorem project_line_change (U : Mat) (hU : Uᵀ * U = 1) (v : Vect) :
    lineProjectionMatrix (U *ᵥ v) = U * lineProjectionMatrix v * Uᵀ := by
  have form (y : Vect) :
      lineProjectionMatrix y = (y ⬝ᵥ y)⁻¹ • vecMulVec y y := by
    ext i j
    simp [lineProjectionMatrix, dotProduct, div_eq_mul_inv, sq, mul_comm, vecMulVec_apply]
  have hnorm : (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = v ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hU, one_mulVec]
  rw [form, form, hnorm, Matrix.mul_smul, Matrix.smul_mul,
    mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

private theorem simple_change {A : Mat} {l : ℝ} {v : Vect} (hv : IsSimpleTopLine A l v)
    (U : Mat) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) :
    IsSimpleTopLine (U * A * Uᵀ) l (U *ᵥ v) := by
  have undo (y : Vect) : Uᵀ *ᵥ (U *ᵥ y) = y := by rw [mulVec_mulVec, hU, one_mulVec]
  have redo (y : Vect) : U *ᵥ (Uᵀ *ᵥ y) = y := by rw [mulVec_mulVec, hU', one_mulVec]
  constructor
  · intro hz
    exact hv.nonzero (by rw [← undo v, hz, mulVec_zero])
  · rw [← mulVec_mulVec, undo, ← mulVec_mulVec, hv.eigen, mulVec_smul]
  · intro μ hμ y hy he
    have he' : A *ᵥ (Uᵀ *ᵥ y) = μ • (Uᵀ *ᵥ y) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec] at he
      have h := congrArg (fun z : Vect => Uᵀ *ᵥ z) he
      simpa only [undo, mulVec_smul] using h
    obtain ⟨rfl, c, hc⟩ := hv.maximal_simple μ hμ (Uᵀ *ᵥ y)
      (fun hz => hy (by rw [← redo y, hz, mulVec_zero])) he'
    refine ⟨rfl, c, ?_⟩
    rw [← redo y, hc, mulVec_smul]

/-- Orthogonal change of coordinates conjugates the actual spectral projection.
Both orientations and the complement of the simple-top locus are included. -/
theorem topLineProjection_conjugate (U A : Mat) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) :
    topLineProjection (U * A * Uᵀ) = U * topLineProjection A * Uᵀ := by
  classical
  by_cases h : ∃ l v, IsSimpleTopLine A l v
  · obtain ⟨l, v, hv⟩ := h
    rw [(simple_change hv U hU hU').projection_eq, hv.projection_eq, project_line_change U hU]
  have h' : ¬ ∃ l v, IsSimpleTopLine (U * A * Uᵀ) l v := by
    rintro ⟨l, v, hv⟩
    have hsimple := simple_change hv Uᵀ (by simpa using hU') (by simpa using hU)
    simp only [transpose_transpose, Matrix.mul_assoc, hU, Matrix.mul_one] at hsimple
    have he : Uᵀ * (U * A) = A := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
    exact h ⟨l, _, by simpa only [he] using hsimple⟩
  simp [topLineProjection, h, h']

private def conjugation (U : Mat) : Mat →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => U * A * Uᵀ
      map_add' := fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by simp }

/-- A positive semidefinite rank-one matrix lies in the open simple-top
analytic domain in *any* orthonormal frame. -/
theorem posSemidef_rankOne_mem_simpleTopProjectionDomain {A : Mat}
    (hA : A.PosSemidef) (hr : A.rank = 1) : A ∈ simpleTopProjectionDomain := by
  obtain ⟨b, a, ha, hd, -⟩ := exists_fixed_frame_of_rankOne_limit hA hr
    (B := fun _ => A) tendsto_const_nhds
  let U : Mat := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix b.toBasis
  have hU : Uᵀ * U = 1 := by
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).toMatrix_orthonormalBasis_conjTranspose_mul_self b
  have hU' : U * Uᵀ = 1 := by
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).toMatrix_orthonormalBasis_self_mul_conjTranspose b
  have hinv : ∀ B : Mat, conjugation U (conjugation Uᵀ B) = B := by
    intro B
    change U * (Uᵀ * B * Uᵀᵀ) * Uᵀ = B
    rw [transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU', Matrix.one_mul,
      Matrix.mul_assoc, hU', Matrix.mul_one]
  have hcenter : conjugation Uᵀ A = rankOneDiagonal a := by
    rw [← hd]
    ext i j
    change (Uᵀ * A * Uᵀᵀ) i j = _
    rw [transpose_transpose]
    simp only [sectionMatrixInBasis, Matrix.of_apply, Matrix.mul_apply,
      Matrix.transpose_apply, U, EuclideanSpace.basisFun_toBasis, Module.Basis.toMatrix_apply]
    simp [Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    ring
  have hN := isOpen_interior.mem_nhds (rankOneDiagonal_mem_simpleTopProjectionDomain ha)
  rw [← hcenter] at hN
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [((conjugation Uᵀ).continuous.continuousAt (x := A)).eventually hN] with B hB
  obtain ⟨hs, l, v, hv⟩ := interior_subset hB
  have ht := (conjugation U).contDiff.contDiffAt.comp B
    (hs.comp B (conjugation Uᵀ).contDiff.contDiffAt)
  have hmap : (conjugation U ∘ topLineProjection ∘ conjugation Uᵀ) = topLineProjection := by
    funext Z
    change U * topLineProjection (conjugation Uᵀ Z) * Uᵀ = _
    rw [← topLineProjection_conjugate U _ hU hU']
    exact congrArg topLineProjection (hinv Z)
  have hsimple := simple_change hv U hU hU'
  change IsSimpleTopLine (conjugation U (conjugation Uᵀ B)) l _ at hsimple
  rw [hinv] at hsimple
  refine ⟨?_, l, _, hsimple⟩
  rw [← hmap]
  exact ht

end RicciFlow.VolumeDichotomy
