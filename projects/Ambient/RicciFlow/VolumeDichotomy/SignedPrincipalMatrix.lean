/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedIntrinsicSpectrum
import RicciFlow.VolumeDichotomy.SignedLowerBlockFrame
import RicciFlow.VolumeDichotomy.SignedEigenpairGerm

/-! # Reading the intrinsic curvature excess in any locally smooth horizontal frame -/

noncomputable section
open Set Matrix DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Any two actual orthonormal horizontal frames with the same normal give conjugate
curvature matrices. The orthogonal change can reverse orientation. -/
theorem exists_horizontal_hodge_frame_change (g : SmoothRiemannianMetric I M) (x : M)
    (b c : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hc : ∀ i j, g.inner x (c i) (c j) = if i = j then 1 else 0) (hn : b 0 = c 0) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℝ, Uᵀ*U = 1 ∧ U*Uᵀ = 1 ∧
      pointwiseHorizontalHodgeMatrix g x (fun k => c k.succ) =
        U*pointwiseHorizontalHodgeMatrix g x (fun k => b k.succ)*Uᵀ := by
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
    exact intrinsicHorizontalCurvatureForm_eq_hodge_in_basis g x b hb i j
  have hCB (i j : Fin 3) : C (c i.succ) (c j.succ) = B i j := by
    dsimp only [C]
    rw [hn]
    exact intrinsicHorizontalCurvatureForm_eq_hodge_in_basis g x c hc i j
  have hmat : B = U * A * Uᵀ := by
    ext i j
    rw [← hCB i j,← hCA,hZ i,hZ j]
    simp [Matrix.mul_apply,Fin.sum_univ_three,LinearMap.add_apply,LinearMap.smul_apply]
    ring
  exact ⟨U,hU,hU',hmat⟩

/-- In an arbitrary adapted frame, the top trace, complementary trace, and
regularized lower gap have the intrinsic ordered values. This identification
requires no smooth lower eigenvectors even at a double lower eigenvalue. -/
theorem signedPrincipalSpectrum_local_matrix (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (x : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (ε : ℝ) :
    let μ := signedPrincipalSpectrum g x (b 0)
    let A := pointwiseHorizontalHodgeMatrix g x (fun k => b k.succ)
    μ 2 < μ 0 →
      Matrix.trace (A*topLineProjection A) = μ 0 ∧
      Matrix.trace A - Matrix.trace (A*topLineProjection A) = μ 1+μ 2 ∧
      regularizedLowerBlockGap ε A = Real.sqrt ((μ 2-μ 1)^2+ε^2) := by
  intro μ A hz
  obtain ⟨c,hc,hON,hd,hu,_⟩ := exists_frame_for_signedPrincipalSpectrum g hdim x (b 0)
    (by simpa using hb 0 0)
  obtain ⟨U,hU,hU',hh⟩ := exists_horizontal_hodge_frame_change g x b c hb hON hc.symm
  have hd' : U*A*Uᵀ = Matrix.diagonal μ := hh.symm.trans hd
  have ht (B : Matrix (Fin 3) (Fin 3) ℝ) : (U*B*Uᵀ).trace = B.trace := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hU,Matrix.one_mul]
  have hA : A.trace = μ 0+μ 1+μ 2 := by
    rw [← ht A,hd',Matrix.trace_diagonal,Fin.sum_univ_three]
  have htop : Matrix.trace (A*topLineProjection A) = μ 0 := by
    have hcross : (U*A*Uᵀ)*topLineProjection (U*A*Uᵀ) = U*(A*topLineProjection A)*Uᵀ := by
      rw [topLineProjection_conjugate U A hU hU']
      calc
        _ = U*A*(Uᵀ*U)*topLineProjection A*Uᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU]; simp only [Matrix.mul_one,Matrix.mul_assoc]
    rw [← ht _,← hcross,hd',topLineProjection_diagonal_simple_top μ 0 (by
      intro i hi
      fin_cases i
      · exact False.elim (hi rfl)
      · exact hu.trans_lt hz
      · exact hz)]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨htop,by linarith only [hA,htop],?_⟩
  rw [← regularizedLowerBlockGap_conjugate U A ε hU hU',hd']
  exact regularizedLowerBlockGap_eq_ordered μ hu hz ε

end RicciFlow.VolumeDichotomy
