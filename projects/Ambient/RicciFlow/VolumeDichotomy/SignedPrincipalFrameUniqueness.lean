/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPrincipalFrame
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Algebra.Polynomial.Roots

/-! # Frame independence of the actual three ordered horizontal eigenvalues -/
noncomputable section
open Set Matrix Polynomial DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Zero extension of the actual horizontal curvature operator to the tangent space.
The choices here depend only on the unit normal and Riemannian metric at the point. -/
def signedHorizontalEndomorphism (g : SmoothRiemannianMetric I M) (x : M)
    (n : TangentSpace I x) : Module.End ℝ (TangentSpace I x) :=
  let D := sectionalPointMetricData g x
  let P := (LinearMap.id : Module.End ℝ (TangentSpace I x)) - (D.flat n).smulRight n
  D.sharp.toLinearMap.comp ((intrinsicHorizontalCurvatureForm g x n).compl₁₂ P P)

/-- Every adapted principal frame diagonalizes the same extended endomorphism, with a
single additional radial zero even when a horizontal eigenvalue itself vanishes. -/
theorem signedHorizontalEndomorphism_toMatrix
    (g : SmoothRiemannianMetric I M) (x : M) (n : TangentSpace I x)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (μ : Fin 3 → ℝ)
    (hn : b 0 = n) (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hd : pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ) :
    LinearMap.toMatrix b b (signedHorizontalEndomorphism g x n) =
      Matrix.diagonal (Fin.cons 0 μ) := by
  classical
  subst n
  let D := sectionalPointMetricData g x
  let P := (LinearMap.id : Module.End ℝ (TangentSpace I x)) - (D.flat (b 0)).smulRight (b 0)
  let C := intrinsicHorizontalCurvatureForm g x (b 0)
  have hPr (v : TangentSpace I x) : P v = v - g.inner x (b 0) v • b 0 := rfl
  have hP0 : P (b 0) = 0 := by simp [hPr,hON]
  have hPi (i : Fin 3) : P (b i.succ) = b i.succ := by simp [hPr,hON,(Fin.succ_ne_zero i).symm]
  have hcoord (v : TangentSpace I x) (i : Fin 4) : b.repr v i = D.inner v (b i) := by
    change b.repr v i = g.inner x v (b i)
    have hh := congrArg (fun z => g.inner x z (b i)) (b.sum_repr v)
    simpa only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul,
      hON,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using hh
  ext i j
  rw [LinearMap.toMatrix_apply,hcoord]
  change D.flat (D.flat.symm ((C.compl₁₂ P P) (b j))) (b i) = _
  rw [LinearEquiv.apply_symm_apply]
  change C (P (b j)) (P (b i)) = _
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [hP0,map_zero]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp [(Fin.succ_ne_zero j).symm]
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [hP0,map_zero]
      simp
    · rw [hPi,hPi]
      have he := intrinsicHorizontalCurvatureForm_eq_hodge_in_basis g x b hON j i
      rw [hd] at he
      by_cases h : i = j
      · subst j
        simpa [C] using he
      · simpa [C,Matrix.diagonal_apply,h,Ne.symm h] using he

private theorem signed_diagonal_roots (μ : Fin 3 → ℝ) :
    (Matrix.diagonal (Fin.cons 0 μ)).charpoly.roots =
      (0 ::ₘ μ 0 ::ₘ μ 1 ::ₘ μ 2 ::ₘ 0) := by
  rw [Matrix.charpoly_diagonal,Fin.prod_univ_succ,Fin.prod_univ_three]
  have h : μ 0 ::ₘ μ 1 ::ₘ 0 ::ₘ {μ 2} = 0 ::ₘ μ 0 ::ₘ μ 1 ::ₘ {μ 2} := by
    rw [Multiset.cons_swap (μ 1) 0,Multiset.cons_swap (μ 0) 0]
  have h₂ : @Fin.cons 3 (fun _ => ℝ) 0 μ (2 : Fin 4) = μ 1 := rfl
  have h₃ : @Fin.cons 3 (fun _ => ℝ) 0 μ (3 : Fin 4) = μ 2 := rfl
  simpa [Polynomial.roots_mul,Polynomial.X_sub_C_ne_zero,h₂,h₃] using h


/-- All three ordered eigenvalues coincide on overlaps of adapted principal frames.
This includes horizontal zero eigenvalues and both types of multiplicity. -/
theorem signed_principal_frame_eigenvalues_eq
    (g : SmoothRiemannianMetric I M) (x : M) (n : TangentSpace I x)
    (b c : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (μ ν : Fin 3 → ℝ)
    (hb : b 0 = n) (hc : c 0 = n)
    (hB : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hC : ∀ i j, g.inner x (c i) (c j) = if i = j then 1 else 0)
    (hm : pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ)
    (hn : pointwiseHorizontalHodgeMatrix g x (fun i => c i.succ) = Matrix.diagonal ν)
    (hm₁ : μ 1 ≤ μ 2) (hm₂ : μ 2 ≤ μ 0) (hn₁ : ν 1 ≤ ν 2) (hn₂ : ν 2 ≤ ν 0) : μ = ν := by
  let A := signedHorizontalEndomorphism g x n
  have hchar := (LinearMap.charpoly_toMatrix A b).trans (LinearMap.charpoly_toMatrix A c).symm
  change (LinearMap.toMatrix b b (signedHorizontalEndomorphism g x n)).charpoly =
    (LinearMap.toMatrix c c (signedHorizontalEndomorphism g x n)).charpoly at hchar
  rw [signedHorizontalEndomorphism_toMatrix g x n b μ hb hB hm,
    signedHorizontalEndomorphism_toMatrix g x n c ν hc hC hn] at hchar
  have hr := congrArg Polynomial.roots hchar
  simp only [signed_diagonal_roots,Multiset.cons_inj_right] at hr
  have hmem (r : ℝ) : (r = μ 0 ∨ r = μ 1 ∨ r = μ 2) ↔
      (r = ν 0 ∨ r = ν 1 ∨ r = ν 2) := by
    have hh := congrArg (fun s : Multiset ℝ => r ∈ s) hr
    simpa using Iff.of_eq hh
  have htop : μ 0 = ν 0 := by
    rcases (hmem (μ 0)).mp (Or.inl rfl) with h | h | h <;>
      rcases (hmem (ν 0)).mpr (Or.inl rfl) with k | k | k <;> linarith
  have hlow : μ 1 = ν 1 := by
    rcases (hmem (μ 1)).mp (Or.inr (Or.inl rfl)) with h | h | h <;>
      rcases (hmem (ν 1)).mpr (Or.inr (Or.inl rfl)) with k | k | k <;> linarith
  have hsum := congrArg Multiset.sum hr
  simp only [Multiset.sum_cons,Multiset.sum_zero,add_zero] at hsum
  funext i
  fin_cases i
  · exact htop
  · exact hlow
  · change μ 2 = ν 2
    linarith only [hsum,htop,hlow]

end RicciFlow.VolumeDichotomy
