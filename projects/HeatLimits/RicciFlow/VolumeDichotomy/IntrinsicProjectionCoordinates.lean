/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.HorizontalHodgeRicci
import RicciFlow.VolumeDichotomy.RankOneCoordinates
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! Coordinate covariance of the actual top-line projection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold Matrix DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff BigOperators Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private theorem projection_pairing_orthogonal
    (U A : Matrix (Fin 3) (Fin 3) ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (v w : Fin 3 → ℝ) :
    (U *ᵥ v) ⬝ᵥ (topLineProjection (U * A * Uᵀ) *ᵥ (U *ᵥ w)) =
      v ⬝ᵥ (topLineProjection A *ᵥ w) := by
  have hdot (v w : Fin 3 → ℝ) : (U *ᵥ v) ⬝ᵥ (U *ᵥ w) = v ⬝ᵥ w := by
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,hU,one_mulVec]
  rw [topLineProjection_conjugate U A hU hU']
  rw [← mulVec_mulVec, mulVec_mulVec w Uᵀ U,hU,one_mulVec,← mulVec_mulVec]
  exact hdot v _

private theorem bilinear_matrix_frame_change
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Y Z : Fin 3 → V) (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hZ : ∀ i, Z i = ∑ k, U i k • Y k) (i j : Fin 3) :
    C (Z i) (Z j) = (U * Matrix.of (fun a b => C (Y a) (Y b)) * Uᵀ) i j := by
  rw [hZ i,hZ j]
  simp [Matrix.mul_apply,Fin.sum_univ_three,LinearMap.add_apply,LinearMap.smul_apply]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
private theorem exists_basis_of_orthonormal_four
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ E = 4)
    (v : Fin 4 → TangentSpace I x)
    (hv : ∀ i j, g.inner x (v i) (v j) = if i = j then 1 else 0) :
    ∃ b : Module.Basis (Fin 4) ℝ (TangentSpace I x), ∀ i, b i = v i := by
  classical
  let e : TangentSpace I x ≃ₗ[ℝ] (Fin 4 → ℝ) := {
    toFun := fun w i => g.inner x (v i) w
    invFun := fun c => ∑ i, c i • v i
    left_inv := fun w => (expand_orthonormal g x
      (by change 4 = Module.finrank ℝ E; exact hdim.symm) v hv w).symm
    right_inv := fun c => by
      funext i
      change g.inner x (v i) (∑ j, c j • v j) = c i
      simp only [map_sum,map_smul,smul_eq_mul,hv]
      simp
    map_add' := fun u w => by funext i; exact map_add (g.inner x (v i)) u w
    map_smul' := fun a w => by
      funext i
      exact map_smul (g.inner x (v i)) a w }
  refine ⟨Module.Basis.ofEquivFun e,?_⟩
  intro i
  rw [Module.Basis.coe_ofEquivFun]
  change (∑ j : Fin 4, (Pi.single i (1 : ℝ) : Fin 4 → ℝ) j • v j) = v i
  simp

/-- The actual ambient bilinear form represented by the horizontal Hodge
matrix in every adapted orthonormal four-frame. -/
def intrinsicHorizontalCurvatureForm
    (g : SmoothRiemannianMetric I M) (x : M) (n : TangentSpace I x) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ where
  toFun u := {
    toFun := fun w => (metricScalarAt g x / 2 - ricciTensor g x n n) * g.inner x u w -
      ricciTensor g x u w + g.inner x (riemannOp (LeviCivita g) x n u w) n
    map_add' := by intro v w; simp only [map_add,_root_.add_apply]; ring
    map_smul' := by
      intro a w
      simp only [map_smul,_root_.smul_apply,RingHom.id_apply,smul_eq_mul]
      ring }
  map_add' := by
    intro u v
    ext w
    change (metricScalarAt g x / 2 - ricciTensor g x n n) * g.inner x (u+v) w -
        ricciTensor g x (u+v) w + g.inner x (riemannOp (LeviCivita g) x n (u+v) w) n =
      ((metricScalarAt g x / 2 - ricciTensor g x n n) * g.inner x u w -
        ricciTensor g x u w + g.inner x (riemannOp (LeviCivita g) x n u w) n) +
      ((metricScalarAt g x / 2 - ricciTensor g x n n) * g.inner x v w -
        ricciTensor g x v w + g.inner x (riemannOp (LeviCivita g) x n v w) n)
    simp only [map_add,_root_.add_apply]
    ring
  map_smul' := by
    intro a u
    ext w
    change (metricScalarAt g x / 2 - ricciTensor g x n n) * g.inner x (a • u) w -
        ricciTensor g x (a • u) w + g.inner x (riemannOp (LeviCivita g) x n (a • u) w) n =
      a * ((metricScalarAt g x / 2 - ricciTensor g x n n) * g.inner x u w -
        ricciTensor g x u w + g.inner x (riemannOp (LeviCivita g) x n u w) n)
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    ring

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Evaluation of the intrinsic horizontal curvature form in the actual
ambient curvature tensor convention. -/
theorem intrinsicHorizontalCurvatureForm_apply
    (g : SmoothRiemannianMetric I M) (x : M) (n u w : TangentSpace I x) :
    intrinsicHorizontalCurvatureForm g x n u w =
      (metricScalarAt g x / 2 - ricciTensor g x n n) * g.inner x u w - ricciTensor g x u w +
        metricRm04 g x ![n,u,w,n] := by
  change _ + g.inner x (riemannOp (LeviCivita g) x n u w) n = _
  congr 1
  calc
    _ = g.inner x n (riemannOp (LeviCivita g) x n u w) := g.symm x _ _
    _ = metricRm04StandardAt g x n u w n :=
      (metricRm04StandardAt_eq_inner_riemannOp g x n u w n).symm
    _ = metricRm04 g x ![n,u,w,n] := by
      rw [metricRm04StandardAt_apply,metricRm04_apply]
      congr 1
      funext i
      fin_cases i <;> rfl

private theorem intrinsicHorizontalCurvatureForm_basis
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (i j : Fin 3) :
    intrinsicHorizontalCurvatureForm g x (b 0) (b i.succ) (b j.succ) =
      pointwiseHorizontalHodgeMatrix g x (fun k => b k.succ) i j := by
  rw [intrinsicHorizontalCurvatureForm_apply,hb]
  simpa only [Fin.succ_inj] using
    (pointwiseHorizontalHodgeMatrix_eq_horizontalRicci g x b hb i j).symm

private theorem projection_pairing_sum
    (A : Matrix (Fin 3) (Fin 3) ℝ) (u w : Fin 3 → ℝ) :
    (∑ i, ∑ j, topLineProjection A i j * (u i * w j)) = u ⬝ᵥ (topLineProjection A *ᵥ w) := by
  simp [dotProduct,Matrix.mulVec,Fin.sum_univ_three]
  ring

/-- The lowered top spectral projection is independent of an arbitrary
orthonormal horizontal frame, for either orientation. Both four-bases have
the same normal vector, and no simple-spectrum premise is needed for covariance. -/
theorem horizontalHodge_top_projection_pairing_eq
    (g : SmoothRiemannianMetric I M) (x : M)
    (b c : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hc : ∀ i j, g.inner x (c i) (c j) = if i = j then 1 else 0)
    (hn : b 0 = c 0) (u w : TangentSpace I x) :
    (∑ i, ∑ j, topLineProjection
      (pointwiseHorizontalHodgeMatrix g x (fun k => b k.succ)) i j *
        (g.inner x (b i.succ) u * g.inner x (b j.succ) w)) =
    ∑ i, ∑ j, topLineProjection
      (pointwiseHorizontalHodgeMatrix g x (fun k => c k.succ)) i j *
        (g.inner x (c i.succ) u * g.inner x (c j.succ) w) := by
  classical
  let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => g.inner x (b j.succ) (c i.succ)
  let A := pointwiseHorizontalHodgeMatrix g x (fun k => b k.succ)
  let B := pointwiseHorizontalHodgeMatrix g x (fun k => c k.succ)
  have hc0 (i : Fin 3) : g.inner x (b 0) (c i.succ) = 0 := by
    rw [hn,hc]
    exact ite_eq_right (Ne.symm (Fin.succ_ne_zero i))
  have hZ (i : Fin 3) : c i.succ = ∑ k : Fin 3, U i k • b k.succ := by
    have he := expand_orthonormal g x (Module.finrank_eq_card_basis b).symm b hb (c i.succ)
    simpa only [Fin.sum_univ_succ,hc0 i,zero_smul,zero_add,U,Matrix.of_apply] using he
  have hGram (i j : Fin 3) : g.inner x (c i.succ) (c j.succ) =
      ∑ k : Fin 3, U i k * U j k := by
    rw [hZ i,hZ j]
    simp [map_smul,_root_.add_apply,_root_.smul_apply,hb,Fin.sum_univ_three]
  have hU' : U * Uᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply]
    exact (hGram i j).symm.trans (by simpa only [Fin.succ_inj] using hc i.succ j.succ)
  have hU : Uᵀ * U = 1 := (mul_eq_one_comm).mp hU'
  let C := intrinsicHorizontalCurvatureForm g x (b 0)
  have hCA : Matrix.of (fun i j => C (b i.succ) (b j.succ)) = A := by
    ext i j
    exact intrinsicHorizontalCurvatureForm_basis g x b hb i j
  have hCB (i j : Fin 3) : C (c i.succ) (c j.succ) = B i j := by
    dsimp only [C]
    rw [hn]
    exact intrinsicHorizontalCurvatureForm_basis g x c hc i j
  have hmat : B = U * A * Uᵀ := by
    ext i j
    rw [← hCB i j,bilinear_matrix_frame_change C _ _ U hZ,hCA]
  have hcoords (v : TangentSpace I x) :
      (fun i : Fin 3 => g.inner x (c i.succ) v) =
        U *ᵥ (fun j : Fin 3 => g.inner x (b j.succ) v) := by
    funext i
    rw [hZ i]
    simp [Matrix.mulVec,dotProduct,map_smul,_root_.add_apply,_root_.smul_apply,
      Fin.sum_univ_three]
  have hp := projection_pairing_orthogonal U A hU hU'
    (fun i => g.inner x (b i.succ) u) (fun i => g.inner x (b i.succ) w)
  rw [← hmat,← hcoords u,← hcoords w] at hp
  exact (projection_pairing_sum A _ _).trans (hp.symm.trans (projection_pairing_sum B _ _).symm)

/-- Frame covariance for four actual orthonormal vectors in dimension four.
The ambient dimension hypothesis supplies spanning; no orientation is specified. -/
theorem horizontalHodge_top_projection_pairing_eq_of_orthonormal_four
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ E = 4)
    (b c : Fin 4 → TangentSpace I x)
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hc : ∀ i j, g.inner x (c i) (c j) = if i = j then 1 else 0)
    (hn : b 0 = c 0) (u w : TangentSpace I x) :
    (∑ i, ∑ j, topLineProjection
      (pointwiseHorizontalHodgeMatrix g x (fun k => b k.succ)) i j *
        (g.inner x (b i.succ) u * g.inner x (b j.succ) w)) =
    ∑ i, ∑ j, topLineProjection
      (pointwiseHorizontalHodgeMatrix g x (fun k => c k.succ)) i j *
        (g.inner x (c i.succ) u * g.inner x (c j.succ) w) := by
  obtain ⟨b',hb'⟩ := exists_basis_of_orthonormal_four g x hdim b hb
  obtain ⟨c',hc'⟩ := exists_basis_of_orthonormal_four g x hdim c hc
  have hbn : ∀ i j, g.inner x (b' i) (b' j) = if i = j then 1 else 0 := by
    simpa only [hb'] using hb
  have hcn : ∀ i j, g.inner x (c' i) (c' j) = if i = j then 1 else 0 := by
    simpa only [hc'] using hc
  have hn' : b' 0 = c' 0 := (hb' 0).trans (hn.trans (hc' 0).symm)
  simpa only [pointwiseHorizontalHodgeMatrix,hb',hc'] using
    horizontalHodge_top_projection_pairing_eq g x b' c' hbn hcn hn' u w

end RicciFlow.VolumeDichotomy
