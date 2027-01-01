/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedCurvatureEigenline
import RicciFlow.VolumeDichotomy.RankOneCoordinates

/-! # Smooth simple eigenpairs without an ordering restriction

A fixed Lagrange polynomial turns any isolated principal eigenvalue into a
positive rank-one spectral center. Its actual simple top line is preserved by
the original matrix, because that matrix commutes with the polynomial.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Filter Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

private def spectralSelector (μ : Fin 3 → ℝ) (i j k : Fin 3) (A : Mat) : Mat :=
  ((μ k - μ i) * (μ k - μ j))⁻¹ • ((A - μ i • 1) * (A - μ j • 1))

private theorem spectralSelector_smooth (μ : Fin 3 → ℝ) (i j k : Fin 3) :
    ContDiff ℝ ∞ (spectralSelector μ i j k) :=
  ((contDiff_id.sub contDiff_const).mul (contDiff_id.sub contDiff_const)).const_smul _

private theorem spectralSelector_commute (μ : Fin 3 → ℝ) (i j k : Fin 3) (A : Mat) :
    Commute A (spectralSelector μ i j k A) := by
  have hi : Commute A (A - μ i • 1) :=
    (Commute.refl A).sub_right ((Commute.one_right A).smul_right (μ i))
  have hj : Commute A (A - μ j • 1) :=
    (Commute.refl A).sub_right ((Commute.one_right A).smul_right (μ j))
  exact (hi.mul_right hj).smul_right _

private theorem spectralSelector_diagonal (μ : Fin 3 → ℝ) (i j k : Fin 3)
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hμi : μ k ≠ μ i) (hμj : μ k ≠ μ j) :
    spectralSelector μ i j k (Matrix.diagonal μ) =
      Matrix.diagonal (fun l => if l = k then 1 else 0) := by
  have hcover (l : Fin 3) : l = i ∨ l = j ∨ l = k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all
  have hsub (a : Fin 3) : (Matrix.diagonal μ - μ a • (1 : Mat)) =
      Matrix.diagonal (fun l => μ l - μ a) := by
    ext l m
    by_cases hlm : l = m <;>
      simp [hlm]
  unfold spectralSelector
  rw [hsub i, hsub j, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  congr 1
  funext l
  change ((μ k - μ i) * (μ k - μ j))⁻¹ * ((μ l - μ i) * (μ l - μ j)) =
    if l = k then 1 else 0
  rcases hcover l with rfl | rfl | rfl
  · simp [hki.symm]
  · simp [hkj.symm]
  · rw [ite_eq_left rfl]
    exact inv_mul_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hμi) (sub_ne_zero.mpr hμj))

private theorem coordinateProjector_mem_domain (k : Fin 3) :
    Matrix.diagonal (fun l : Fin 3 => if l = k then (1 : ℝ) else 0) ∈
      simpleTopProjectionDomain := by
  apply posSemidef_rankOne_mem_simpleTopProjectionDomain
  · exact Matrix.PosSemidef.diagonal (fun l => by split_ifs <;> norm_num)
  · simp [Matrix.rank_diagonal]

private theorem projection_trace_one {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Matrix.trace (lineProjectionMatrix v) = 1 := by
  have hn : (∑ i, v i ^ 2) ≠ 0 := by
    intro h
    apply hv
    funext i
    exact ((Finset.sum_sq_eq_zero_iff Finset.univ v).mp h) i (Finset.mem_univ i)
  simp only [Matrix.trace, Matrix.diag, lineProjectionMatrix, Matrix.of_apply,
    ← pow_two, ← Finset.sum_div]
  exact div_self hn

private theorem simpleTop_trace_eigenvalue {B : Mat} {l : ℝ} {v : Fin 3 → ℝ}
    (hB : IsSimpleTopLine B l v) : Matrix.trace (B * topLineProjection B) = l := by
  have hprod : B * topLineProjection B = l • topLineProjection B := by
    rw [hB.projection_eq]
    ext i j
    change (∑ k, B i k * (v k * v j / ∑ a, v a ^ 2)) =
      l * (v i * v j / ∑ a, v a ^ 2)
    calc
      _ = (∑ k, B i k * v k) * v j / (∑ a, v a ^ 2) := by
        rw [Finset.sum_mul, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by
        have hi := congrFun hB.eigen i
        change (∑ k, B i k * v k) = l * v i at hi
        rw [hi]
        ring
  rw [hprod, Matrix.trace_smul, hB.projection_eq, projection_trace_one hB.nonzero]
  simp

/-- A commuting matrix preserves a simple real eigenspace. The induced
scalar can be zero; invertibility of the original matrix is unnecessary. -/
theorem exists_eigenvalue_of_commute_simple_top
    {A B : Mat} {l : ℝ} {v : Fin 3 → ℝ} (hB : IsSimpleTopLine B l v)
    (hcomm : Commute A B) : ∃ w : ℝ, A *ᵥ v = w • v := by
  by_cases hz : A *ᵥ v = 0
  · exact ⟨0, by simpa using hz⟩
  have he : B *ᵥ (A *ᵥ v) = l • (A *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, ← hcomm.eq, ← Matrix.mulVec_mulVec, hB.eigen,
      Matrix.mulVec_smul]
  obtain ⟨-, w, hw⟩ := hB.maximal_simple l le_rfl (A *ᵥ v) hz he
  exact ⟨w, hw⟩

private theorem simpleTop_of_eigenvector {B : Mat} {l : ℝ} {v q : Fin 3 → ℝ}
    (hB : IsSimpleTopLine B l q) (hv : v ≠ 0) (he : B *ᵥ v = l • v) :
    IsSimpleTopLine B l v := by
  obtain ⟨-, d, hd⟩ := hB.maximal_simple l le_rfl v hv he
  have hd0 : d ≠ 0 := by intro h; exact hv (by simpa [h] using hd)
  refine ⟨hv, he, ?_⟩
  intro μ hμ y hy hye
  obtain ⟨hm, c, hc⟩ := hB.maximal_simple μ hμ y hy hye
  refine ⟨hm, c / d, ?_⟩
  rw [hd, smul_smul, div_mul_cancel₀ _ hd0]
  exact hc

private def lowerEigenEntry (i j : Fin 3) : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem exists_smooth_eigenpair_of_selector
    {A : ℝ → Mat} {t : ℝ} {μ : Fin 3 → ℝ} (i j k : Fin 3)
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hμi : μ k ≠ μ i) (hμj : μ k ≠ μ j)
    (hA : ContDiffAt ℝ ∞ A t) (hdiag : A t = Matrix.diagonal μ) :
    ∃ (v : ℝ → Fin 3 → ℝ) (w : ℝ → ℝ),
      (∀ a, ContDiffAt ℝ ∞ (fun s => v s a) t) ∧ ContDiffAt ℝ ∞ w t ∧
      v t = (fun a => if a = k then 1 else 0) ∧ w t = μ k ∧
      ∀ᶠ s in 𝓝 t, v s ≠ 0 ∧ A s *ᵥ v s = w s • v s := by
  let B := fun s => spectralSelector μ i j k (A s)
  let ν := fun a : Fin 3 => if a = k then (1 : ℝ) else 0
  have hB : ContDiffAt ℝ ∞ B t :=
    (spectralSelector_smooth μ i j k).contDiffAt.comp t hA
  have hB0 : B t = Matrix.diagonal ν := by
    rw [show B t = spectralSelector μ i j k (A t) from rfl, hdiag]
    exact spectralSelector_diagonal μ i j k hij hki hkj hμi hμj
  have hBdom : B t ∈ simpleTopProjectionDomain := by
    rw [hB0]
    exact coordinateProjector_mem_domain k
  have hgap : ∀ a, a ≠ k → ν a < ν k := by
    intro a ha
    simp [ν, ha]
  obtain ⟨v,l,hv,hl,hv0,_,he⟩ := exists_smooth_eigenpair_germ k hB hB0 hgap hBdom
  let w := fun s => (∑ a, A s k a * v s a) / v s k
  have hw : ContDiffAt ℝ ∞ w t := by
    apply ContDiffAt.div
    · apply ContDiffAt.sum
      intro a _
      exact ((lowerEigenEntry k a).contDiff.contDiffAt.comp t hA).mul (hv a)
    · exact hv k
    · simp [hv0]
  have hw0 : w t = μ k := by
    simp [w, hdiag, hv0, Matrix.diagonal_apply, mul_ite]
  have hnear : ∀ᶠ s in 𝓝 t, B s ∈ simpleTopProjectionDomain :=
    hB.continuousAt.eventually (isOpen_interior.mem_nhds hBdom)
  have hnearv : ∀ᶠ s in 𝓝 t, v s k ≠ 0 :=
    (hv k).continuousAt.eventually_ne (by simp [hv0])
  refine ⟨v,w,hv,hw,hv0,hw0,?_⟩
  filter_upwards [he, hnear, hnearv] with s hs hds hvs
  obtain ⟨ell,q,hq⟩ := (interior_subset hds).2
  have hlval : l s = ell := hs.1.trans (simpleTop_trace_eigenvalue hq)
  have hBv : IsSimpleTopLine (B s) ell (v s) :=
    simpleTop_of_eigenvector hq hs.2.1 (by simpa [hlval] using hs.2.2)
  obtain ⟨a,ha⟩ := exists_eigenvalue_of_commute_simple_top hBv
    (spectralSelector_commute μ i j k (A s))
  have hwval : w s = a := by
    have hk := congrFun ha k
    change (∑ b, A s k b * v s b) = a * v s k at hk
    change (∑ b, A s k b * v s b) / v s k = a
    rw [hk, mul_div_cancel_right₀ _ hvs]
  exact ⟨hs.2.1, by rw [hwval]; exact ha⟩

/-- Every isolated principal eigenvalue admits a genuine smooth local
eigenpair, including either lower eigenvalue and including eigenvalue zero.
The other two eigenvalues need not be distinct from each other. -/
theorem exists_smooth_simple_eigenpair_germ
    {A : ℝ → Mat} {t : ℝ} {μ : Fin 3 → ℝ} (k : Fin 3)
    (hA : ContDiffAt ℝ ∞ A t) (hdiag : A t = Matrix.diagonal μ)
    (hsimple : ∀ j, j ≠ k → μ j ≠ μ k) :
    ∃ (v : ℝ → Fin 3 → ℝ) (w : ℝ → ℝ),
      (∀ j, ContDiffAt ℝ ∞ (fun s => v s j) t) ∧ ContDiffAt ℝ ∞ w t ∧
      v t = (fun j => if j = k then 1 else 0) ∧ w t = μ k ∧
      ∀ᶠ s in 𝓝 t, v s ≠ 0 ∧ A s *ᵥ v s = w s • v s := by
  fin_cases k
  · exact exists_smooth_eigenpair_of_selector 1 2 0 (by decide) (by decide) (by decide)
      (hsimple 1 (by decide)).symm (hsimple 2 (by decide)).symm hA hdiag
  · exact exists_smooth_eigenpair_of_selector 0 2 1 (by decide) (by decide) (by decide)
      (hsimple 0 (by decide)).symm (hsimple 2 (by decide)).symm hA hdiag
  · exact exists_smooth_eigenpair_of_selector 0 1 2 (by decide) (by decide) (by decide)
      (hsimple 0 (by decide)).symm (hsimple 1 (by decide)).symm hA hdiag

/-- The standard second-variation formula is available for every simple slot,
including lower slots. All eigenpair germs are conclusions, not input data. -/
theorem exists_smooth_simple_eigenvalue_second_variation
    {A : ℝ → Mat} {t : ℝ} {μ : Fin 3 → ℝ} (k : Fin 3)
    (hA : ContDiffAt ℝ ∞ A t) (hdiag : A t = Matrix.diagonal μ)
    (hsimple : ∀ j, j ≠ k → μ j ≠ μ k)
    (hsym : ∀ s i j, A s i j = A s j i) :
    ∃ (v : ℝ → Fin 3 → ℝ) (w : ℝ → ℝ),
      (∀ j, ContDiffAt ℝ ∞ (fun s => v s j) t) ∧ ContDiffAt ℝ ∞ w t ∧
      v t = (fun j => if j = k then 1 else 0) ∧ w t = μ k ∧
      (∀ᶠ s in 𝓝 t, v s ≠ 0 ∧ A s *ᵥ v s = w s • v s) ∧
      iteratedDeriv 2 w t = iteratedDeriv 2 (fun s => A s k k) t +
        2 * ∑ j ∈ Finset.univ.erase k, (deriv (fun s => A s j k) t)^2 / (μ k - μ j) := by
  obtain ⟨v,w,hv,hw,hv0,hw0,he⟩ :=
    exists_smooth_simple_eigenpair_germ k hA hdiag hsimple
  have ha (i j : Fin 3) : ContDiffAt ℝ ∞ (fun s => A s i j) t :=
    (lowerEigenEntry i j).contDiff.contDiffAt.comp t hA
  have hall : ∀ᶠ s in 𝓝 t, ∀ i, ∑ j, A s i j * v s j = w s * v s i :=
    he.mono fun s hs i => congrFun hs.2 i
  have hrot := eigenline_rotation_gap k
    (fun i j => ((ha i j).differentiableAt (by simp)).hasDerivAt)
    (fun j => ((hv j).differentiableAt (by simp)).hasDerivAt)
    (hw.differentiableAt (by simp)).hasDerivAt hall hdiag hv0 hw0
  have hsecond := eigenvalue_second_derivative_at_principal_frame k
    (fun i j => (ha i j).of_le (by simp)) (fun j => (hv j).of_le (by simp))
    (hw.of_le (by simp)) hsym hall hdiag hv0 hw0
  have hsum : (∑ j ∈ Finset.univ.erase k,
      (μ k - μ j) * (deriv (fun s => v s j) t)^2) =
      ∑ j ∈ Finset.univ.erase k, (deriv (fun s => A s j k) t)^2 / (μ k - μ j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjk := (Finset.mem_erase.mp hj).1
    rw [← hrot j hjk]
    field_simp [sub_ne_zero.mpr (hsimple j hjk).symm]
  rw [hsum] at hsecond
  exact ⟨v,w,hv,hw,hv0,hw0,he,hsecond⟩

open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Genuine curvature eigenvalue germs and their second variation, for an
arbitrary isolated slot of the actual horizontal curvature operator. -/
theorem horizontal_simple_eigenvalue_second_variation
    (g : SmoothRiemannianMetric I M)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M))
    (c : ℝ → M) (t : ℝ) (hc : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c t)
    (μ : Fin 3 → ℝ) (k : Fin 3)
    (hdiag : horizontalHodgeSectionalMatrix g Y (c t) = Matrix.diagonal μ)
    (hsimple : ∀ j, j ≠ k → μ j ≠ μ k) :
    let A := fun s => horizontalHodgeSectionalMatrix g Y (c s)
    ∃ (v : ℝ → Fin 3 → ℝ) (w : ℝ → ℝ),
      (∀ j, ContDiffAt ℝ ∞ (fun s => v s j) t) ∧ ContDiffAt ℝ ∞ w t ∧
      v t = (fun j => if j = k then 1 else 0) ∧ w t = μ k ∧
      (∀ᶠ s in 𝓝 t, v s ≠ 0 ∧ A s *ᵥ v s = w s • v s) ∧
      iteratedDeriv 2 w t = iteratedDeriv 2 (fun s => A s k k) t +
        2 * ∑ j ∈ Finset.univ.erase k, (deriv (fun s => A s j k) t)^2 / (μ k - μ j) := by
  intro A
  have hmatMD : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Mat) ∞ A t :=
    (horizontalHodgeSectionalMatrix_contMDiffAt g Y (c t)).comp t hc
  have hmat : ContDiffAt ℝ ∞ A t := contMDiffAt_iff_contDiffAt.mp hmatMD
  apply exists_smooth_simple_eigenvalue_second_variation k hmat hdiag hsimple
  intro s i j
  exact (pointwiseHorizontalHodgeMatrix_isHermitian g (c s)
    (fun a => Y a (c s))).apply j i

end RicciFlow.VolumeDichotomy
