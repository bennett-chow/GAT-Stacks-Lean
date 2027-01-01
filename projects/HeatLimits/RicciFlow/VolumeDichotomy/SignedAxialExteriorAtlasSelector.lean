/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopField
import RicciFlow.VolumeDichotomy.SignedLowerEigenpairGerm

/-! # Smooth manifold eigenfields from an actual isolated top value

A fixed polynomial selector has a positive rank-one center. Thus no membership
of the original curvature matrix in an auxiliary analytic domain is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set Matrix DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology BigOperators Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
private local instance : ChartedSpace Mat Mat := chartedSpaceSelf _
private def exteriorSelector (μ : Fin 3 → ℝ) (A : Mat) : Mat :=
  ((μ 0-μ 1)*(μ 0-μ 2))⁻¹ • ((A-μ 1 • 1)*(A-μ 2 • 1))
private theorem exteriorSelector_smooth (μ : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (exteriorSelector μ) :=
  ((contDiff_id.sub contDiff_const).mul (contDiff_id.sub contDiff_const)).const_smul _
private def exteriorSelectorEntry (i j : Fin 3) : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
private theorem exteriorSelector_commute (μ : Fin 3 → ℝ) (A : Mat) :
    Commute A (exteriorSelector μ A) := by
  have h1 : Commute A (A-μ 1 • 1) :=
    (Commute.refl A).sub_right ((Commute.one_right A).smul_right (μ 1))
  have h2 : Commute A (A-μ 2 • 1) :=
    (Commute.refl A).sub_right ((Commute.one_right A).smul_right (μ 2))
  exact (h1.mul_right h2).smul_right _
private theorem exteriorSelector_diagonal (μ : Fin 3 → ℝ)
    (h1 : μ 0 ≠ μ 1) (h2 : μ 0 ≠ μ 2) :
    exteriorSelector μ (Matrix.diagonal μ) = Matrix.diagonal ![1, 0, 0] := by
  have hs (a : Fin 3) : Matrix.diagonal μ - μ a • (1 : Mat) =
      Matrix.diagonal (fun i => μ i-μ a) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  unfold exteriorSelector
  rw [hs 1, hs 2, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  congr 1
  funext i
  fin_cases i
  · exact inv_mul_cancel₀ (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2))
  · simp
  · simp
private theorem exterior_simpleTop_trace {B : Mat} {l : ℝ} {v : Fin 3 → ℝ}
    (hB : IsSimpleTopLine B l v) : Matrix.trace (B*topLineProjection B) = l := by
  have hn : (∑ i, v i^2) ≠ 0 := by
    intro h
    apply hB.nonzero
    funext i
    exact ((Finset.sum_sq_eq_zero_iff Finset.univ v).mp h) i (Finset.mem_univ i)
  have ht : (lineProjectionMatrix v).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, lineProjectionMatrix, Matrix.of_apply,
      ← pow_two, ← Finset.sum_div]
    exact div_self hn
  have hm : B*topLineProjection B = l • topLineProjection B := by
    rw [hB.projection_eq]
    ext i j
    change (∑ k, B i k*(v k*v j/∑ a, v a^2)) = l*(v i*v j/∑ a, v a^2)
    calc
      _ = (∑ k, B i k*v k)*v j/(∑ a, v a^2) := by
        rw [Finset.sum_mul, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by
        have h := congrFun hB.eigen i
        change (∑ k, B i k*v k) = l*v i at h
        rw [h]
        ring
  rw [hm, Matrix.trace_smul, hB.projection_eq, ht]
  simp
private theorem exterior_simpleTop_of_eigenvector {B : Mat} {l : ℝ} {q v : Fin 3 → ℝ}
    (hB : IsSimpleTopLine B l q) (hv : v ≠ 0) (he : B *ᵥ v = l • v) :
    IsSimpleTopLine B l v := by
  obtain ⟨_, d, hd⟩ := hB.maximal_simple l le_rfl v hv he
  have hd0 : d ≠ 0 := by intro h; exact hv (by simpa [h] using hd)
  refine ⟨hv, he, ?_⟩
  intro a ha z hz hze
  obtain ⟨hm, c, hc⟩ := hB.maximal_simple a ha z hz hze
  refine ⟨hm, c/d, ?_⟩
  rw [hd, smul_smul, div_mul_cancel₀ _ hd0]
  exact hc

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A smooth unit eigenfield and eigenvalue germ are constructed at every
simple top diagonal center. The lower eigenvalues need not be distinct. -/
theorem exists_smooth_manifold_isolated_top_coefficients (A : M → Mat)
    (hA : ContMDiff I 𝓘(ℝ, Mat) ∞ A) (x : M) (μ : Fin 3 → ℝ)
    (hd : A x = Matrix.diagonal μ) (h1 : μ 1 < μ 0) (h2 : μ 2 < μ 0) :
    ∃ (u : Fin 3 → C^∞⟮I, M; ℝ⟯) (w : C^∞⟮I, M; ℝ⟯),
      (∀ j, u j x = if j = 0 then 1 else 0) ∧ w x = μ 0 ∧
      ∀ᶠ y in 𝓝 x, (∑ j, (u j y)^2) = 1 ∧
        A y *ᵥ (fun j => u j y) = w y • (fun j => u j y) := by
  let B := fun y => exteriorSelector μ (A y)
  have hB : ContMDiff I 𝓘(ℝ, Mat) ∞ B :=
    (exteriorSelector_smooth μ).contMDiff.comp hA
  have hB0 : B x = Matrix.diagonal ![1, 0, 0] := by
    change exteriorSelector μ (A x) = _
    rw [hd]
    exact exteriorSelector_diagonal μ h1.ne' h2.ne'
  have hdom : B x ∈ simpleTopProjectionDomain := by
    rw [hB0]
    exact rankOneDiagonal_mem_simpleTopProjectionDomain (by norm_num : (0 : ℝ) < 1)
  obtain ⟨u, hu0, he⟩ := exists_smooth_manifold_unit_top_coefficients B hB x ![1, 0, 0] 0 hB0
    (by intro j hj; fin_cases j <;> simp_all) hdom
  let raw := fun y => (∑ j, A y 0 j*u j y)/u 0 y
  let U := {y | u 0 y ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage (u 0).contMDiff.continuous
  have hx : x ∈ U := by simp [U, hu0]
  have hnum : ContMDiff I 𝓘(ℝ) ∞ (fun y => ∑ j, A y 0 j*u j y) := by
    apply ContMDiff.sum
    intro j _
    have hentry : ContMDiff I 𝓘(ℝ) ∞ (fun y => A y 0 j) :=
      (exteriorSelectorEntry 0 j).contDiff.contMDiff.comp hA
    exact hentry.mul (u j).contMDiff
  have hraw : ContMDiffOn I 𝓘(ℝ) ∞ raw U := by
    intro y hy
    exact ((hnum y).div₀ ((u 0).contMDiff y) hy).contMDiffWithinAt
  obtain ⟨w, hw, hew⟩ := exists_smooth_germ hU hx hraw
  refine ⟨u, ⟨w, hw⟩, hu0, ?_, ?_⟩
  · change w x = μ 0
    rw [hew.self_of_nhds]
    simp [raw, hd, hu0, Matrix.diagonal_apply, mul_ite]
  filter_upwards [he, hew, hU.mem_nhds hx,
    hB.continuous.continuousAt.eventually (isOpen_interior.mem_nhds hdom)] with y hy hwy huy hBy
  obtain ⟨l, q, hq⟩ := (interior_subset hBy).2
  have hn : (fun j => u j y) ≠ 0 := by
    intro hz
    have h := congrFun hz 0
    exact huy h
  have huB := exterior_simpleTop_of_eigenvector hq hn
    (by rw [← exterior_simpleTop_trace hq]; exact hy.2)
  obtain ⟨a, ha⟩ := exists_eigenvalue_of_commute_simple_top huB (exteriorSelector_commute μ (A y))
  have hwval : w y = a := by
    rw [hwy]
    have h := congrFun ha 0
    change (∑ j, A y 0 j*u j y) = a*u 0 y at h
    change (∑ j, A y 0 j*u j y)/u 0 y = a
    rw [h, mul_div_cancel_right₀ _ huy]
  exact ⟨hy.1, by change A y *ᵥ (fun j => u j y) = w y • _; rw [hwval]; exact ha⟩

end RicciFlow.VolumeDichotomy
