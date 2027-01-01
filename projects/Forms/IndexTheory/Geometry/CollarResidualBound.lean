import IndexTheory.Geometry.CollarCommutatorMinus
import IndexTheory.Geometry.CollarWeightedContinuity
import IndexTheory.Geometry.CollarCylinderH4

/-! # Uniform bounds for both actual collar residuals

The positive residual proof is received from OSO's existing `hr1.lean` draft;
the adjoint estimate uses the same cutoff argument and the actual adjoint kernel.
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory

namespace Collar

section CollarRBound

open SpectralEta

/-- A continuous function vanishing off `[a, b]` is bounded. -/
private theorem exists_abs_le_of_support_Icc {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (h0 : ∀ u, u ∉ Icc a b → f u = 0) : ∃ B, 0 ≤ B ∧ ∀ u, |f u| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hf.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun u => ?_⟩
  by_cases hu : u ∈ Icc a b
  · exact (Real.norm_eq_abs (f u) ▸ hB u hu).trans (le_max_left _ _)
  · rw [h0 u hu, abs_zero]
    exact le_max_right _ _

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
/-- **The collar error kernel is exponentially small on `K × K`** (ParametrixHyp.hR, collar part):
`R_t(x, y) = (Φ(y) (Ψ″(x) K̃_t + 2Ψ′(x) ∂_uK̃_t)(x, y)) ∘ Pr_y` with `Ψ′, Ψ″` vanishing on
`0 ≤ u < a`, `Φ` vanishing for `u > c₀`, `a − c₀ ≥ δ > 0`, and `‖Pr_y‖ ≤ B_P` on `K`. -/
theorem exists_norm_collarR_le {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    {K : Set M} (hK : IsCompact K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : Continuous ϕ) (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0)
    (hϕε : ∀ u, u < -ε → ϕ u = 0) {δ a c₀ : ℝ} (hδ : 0 < δ) (hac : δ ≤ a - c₀)
    (hψa : ∀ u, 0 ≤ u → u < a → deriv ψ u = 0 ∧ deriv (deriv ψ) u = 0)
    (hϕc : ∀ v, c₀ < v → ϕ v = 0)
    {Pr : M → Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n} {BP : ℝ}
    (hPr : ∀ y ∈ K, ‖Pr y‖ ≤ BP) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x ∈ K, ∀ y ∈ K,
      ‖(neckWeight c ϕ y • (neckWeight c (deriv (deriv ψ)) x •
          cylKernel4 WY WM h oY c c.symm t x y +
        neckWeight c (fun u => 2 * deriv ψ u) x •
          cylKernel4Du WY WM h oY c c.symm t x y)).comp (Pr y)‖ ≤
        D * Real.exp (-(δ ^ 2 / 16) / t) := by
  classical
  set A := (univ : Set Y) ×ˢ Icc (-R / 2) ε
  set C := K ∩ c '' A
  have hC : IsCompact C := hK.inter_right (isCompact_image_window c hwS).isClosed
  have hCT : C ⊆ c.target := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hx.2
    exact c.toPartialEquiv.map_source (hwS hp)
  have hCs : ∀ z ∈ C, (c.symm z).2 ≤ 0 := by
    intro z hz
    obtain ⟨p, hp, hpz⟩ := hz.2
    have hσ : c.symm z = p := by rw [← hpz]; exact c.toPartialEquiv.left_inv (hwS hp)
    rw [hσ]
    exact hKs p (hwS hp) (hpz ▸ hz.1) hp.2.1 hp.2.2
  -- the cut-off derivatives
  set O : Set ℝ := Ioi (R / 2) ∪ Iio (-ε)
  have hO : IsOpen O := isOpen_Ioi.union isOpen_Iio
  have h0 : ∀ u ∈ O, ψ u = 0 := fun u hu => hu.elim (hψ0 u) (hψε u)
  have h1 : ∀ u ∈ O, deriv ψ u = 0 := fun u hu => deriv_eq_zero_of_eqOn_zero hO h0 hu
  have h2 : ∀ u ∈ O, deriv (deriv ψ) u = 0 := fun u hu => deriv_eq_zero_of_eqOn_zero hO h1 hu
  have hout : ∀ u, u ∉ Icc (-ε) (R / 2) → u ∈ O := by
    intro u hu
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with hu | hu
    · exact Or.inr hu
    · exact Or.inl hu
  obtain ⟨B1, hB1, hb1⟩ := exists_abs_le_of_support_Icc (hψ.continuous_deriv (by simp))
    fun u hu => h1 u (hout u hu)
  obtain ⟨B2, hB2, hb2⟩ := exists_abs_le_of_support_Icc
    ((hψ.iterate_deriv 2).continuous) fun u hu => h2 u (hout u hu)
  obtain ⟨Bφ, hBφ, hbφ⟩ := exists_abs_le_of_support_Icc hϕ fun u hu => by
    rcases hout u hu with hu | hu
    · exact hϕ0 u hu
    · exact hϕε u hu
  set ψ' : ℝ → ℝ := fun u => if 0 ≤ u then deriv ψ u else 0
  set ψ'' : ℝ → ℝ := fun u => if 0 ≤ u then deriv (deriv ψ) u else 0
  set φ' : ℝ → ℝ := fun v => if 0 ≤ v then ϕ v else 0
  have hψ'b : ∀ u, |ψ' u| ≤ max B1 B2 := fun u => by
    simp only [ψ']
    split_ifs
    · exact (hb1 u).trans (le_max_left _ _)
    · rw [abs_zero]; positivity
  have hψ''b : ∀ u, |ψ'' u| ≤ max B1 B2 := fun u => by
    simp only [ψ'']
    split_ifs
    · have := hb2 u
      simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero,
        Function.id_def] at this
      exact this.trans (le_max_right _ _)
    · rw [abs_zero]; positivity
  have hφ'b : ∀ v, |φ' v| ≤ Bφ := fun v => by
    simp only [φ']
    split_ifs
    · exact hbφ v
    · rw [abs_zero]; exact hBφ
  have hsupp : ∀ u, u < a → ψ' u = 0 ∧ ψ'' u = 0 := fun u hu => by
    simp only [ψ', ψ'']
    split_ifs with hu0
    · exact hψa u hu0 hu
    · exact ⟨rfl, rfl⟩
  have hφsupp : ∀ v, c₀ < v → φ' v = 0 := fun v hv => by
    simp only [φ']
    split_ifs
    · exact hϕc v hv
    · rfl
  obtain ⟨D, hD0, hD⟩ := exists_norm_collarCommutator_le WY WM h oY c c.symm c.open_source
    c.contMDiffOn c.open_target c.symm.contMDiffOn (fun z hz => c.toPartialEquiv.map_target hz)
    hC hCT hCs hδ hac hψ'b hψ''b hφ'b hsupp hφsupp (le_max_of_le_left hB1) hBφ
  refine ⟨D * max BP 0, by positivity, fun t ht ht1 x hx y hy => ?_⟩
  have hE := (Real.exp_pos (-(δ ^ 2 / 16) / t)).le
  -- off the window one of the weights vanishes
  by_cases hxA : x ∈ c '' A
  · by_cases hyA : y ∈ c '' A
    · have hxC : x ∈ C := ⟨hx, hxA⟩
      have hyC : y ∈ C := ⟨hy, hyA⟩
      have hwx : ∀ F : ℝ → ℝ, neckWeight c F x = F (-(c.symm x).2) := fun F => by
        simp only [neckWeight, hCT hxC, ↓reduceIte]
      have hy0 : 0 ≤ -(c.symm y).2 := by linarith [hCs y hyC]
      have hwy : neckWeight c ϕ y = φ' (-(c.symm y).2) := by
        simp only [neckWeight, hCT hyC, ↓reduceIte, φ', hy0]
      have hx0 : 0 ≤ -(c.symm x).2 := by linarith [hCs x hxC]
      have e1 : neckWeight c (deriv (deriv ψ)) x = ψ'' (-(c.symm x).2) := by
        rw [hwx]; simp only [ψ'', hx0, ↓reduceIte]
      have e2 : neckWeight c (fun u => 2 * deriv ψ u) x = 2 * ψ' (-(c.symm x).2) := by
        rw [hwx]; simp only [ψ', hx0, ↓reduceIte]
      rw [hwy, e1, e2]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc _ ≤ (D * Real.exp (-(δ ^ 2 / 16) / t)) * max BP 0 :=
            mul_le_mul (hD t ht ht1 x hxC y hyC) ((hPr y hy).trans (le_max_left _ _))
              (norm_nonneg _) (by positivity)
        _ = D * max BP 0 * Real.exp (-(δ ^ 2 / 16) / t) := by ring
    · rw [neckWeight_eq_zero_of_not_mem c hϕ0 hϕε hyA, zero_smul, ContinuousLinearMap.zero_comp,
        norm_zero]
      positivity
  · have hz1 : neckWeight c (deriv (deriv ψ)) x = 0 :=
      neckWeight_eq_zero_of_not_mem c (fun u hu => h2 u (Or.inl hu))
        (fun u hu => h2 u (Or.inr hu)) hxA
    have hz2 : neckWeight c (fun u => 2 * deriv ψ u) x = 0 :=
      neckWeight_eq_zero_of_not_mem c (fun u hu => by simp [h1 u (Or.inl hu)])
        (fun u hu => by simp [h1 u (Or.inr hu)]) hxA
    rw [hz1, hz2, zero_smul, zero_smul, add_zero, smul_zero, ContinuousLinearMap.zero_comp,
      norm_zero]
    positivity

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
/-- **The collar error kernel is exponentially small on `K × K`** (ParametrixHyp.hR, collar part):
`R_t(x, y) = (Φ(y) (Ψ″(x) K̃_t + 2Ψ′(x) ∂_uK̃_t)(x, y)) ∘ Pr_y` with `Ψ′, Ψ″` vanishing on
`0 ≤ u < a`, `Φ` vanishing for `u > c₀`, `a − c₀ ≥ δ > 0`, and `‖Pr_y‖ ≤ B_P` on `K`. -/
theorem exists_norm_collarRMinus_le {R ε : ℝ} (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    {K : Set M} (hK : IsCompact K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : Continuous ϕ) (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0)
    (hϕε : ∀ u, u < -ε → ϕ u = 0) {δ a c₀ : ℝ} (hδ : 0 < δ) (hac : δ ≤ a - c₀)
    (hψa : ∀ u, 0 ≤ u → u < a → deriv ψ u = 0 ∧ deriv (deriv ψ) u = 0)
    (hϕc : ∀ v, c₀ < v → ϕ v = 0)
    {Pr : M → Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n} {BP : ℝ}
    (hPr : ∀ y ∈ K, ‖Pr y‖ ≤ BP) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x ∈ K, ∀ y ∈ K,
      ‖(neckWeight c ϕ y • (neckWeight c (deriv (deriv ψ)) x •
          cylKernel4Minus WY WM h oY c c.symm t x y +
        neckWeight c (fun u => 2 * deriv ψ u) x •
          cylKernel4MinusDu WY WM h oY c c.symm t x y)).comp (Pr y)‖ ≤
        D * Real.exp (-(δ ^ 2 / 16) / t) := by
  classical
  set A := (univ : Set Y) ×ˢ Icc (-R / 2) ε
  set C := K ∩ c '' A
  have hC : IsCompact C := hK.inter_right (isCompact_image_window c hwS).isClosed
  have hCT : C ⊆ c.target := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hx.2
    exact c.toPartialEquiv.map_source (hwS hp)
  have hCs : ∀ z ∈ C, (c.symm z).2 ≤ 0 := by
    intro z hz
    obtain ⟨p, hp, hpz⟩ := hz.2
    have hσ : c.symm z = p := by rw [← hpz]; exact c.toPartialEquiv.left_inv (hwS hp)
    rw [hσ]
    exact hKs p (hwS hp) (hpz ▸ hz.1) hp.2.1 hp.2.2
  -- the cut-off derivatives
  set O : Set ℝ := Ioi (R / 2) ∪ Iio (-ε)
  have hO : IsOpen O := isOpen_Ioi.union isOpen_Iio
  have h0 : ∀ u ∈ O, ψ u = 0 := fun u hu => hu.elim (hψ0 u) (hψε u)
  have h1 : ∀ u ∈ O, deriv ψ u = 0 := fun u hu => deriv_eq_zero_of_eqOn_zero hO h0 hu
  have h2 : ∀ u ∈ O, deriv (deriv ψ) u = 0 := fun u hu => deriv_eq_zero_of_eqOn_zero hO h1 hu
  have hout : ∀ u, u ∉ Icc (-ε) (R / 2) → u ∈ O := by
    intro u hu
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with hu | hu
    · exact Or.inr hu
    · exact Or.inl hu
  obtain ⟨B1, hB1, hb1⟩ := exists_abs_le_of_support_Icc (hψ.continuous_deriv (by simp))
    fun u hu => h1 u (hout u hu)
  obtain ⟨B2, hB2, hb2⟩ := exists_abs_le_of_support_Icc
    ((hψ.iterate_deriv 2).continuous) fun u hu => h2 u (hout u hu)
  obtain ⟨Bφ, hBφ, hbφ⟩ := exists_abs_le_of_support_Icc hϕ fun u hu => by
    rcases hout u hu with hu | hu
    · exact hϕ0 u hu
    · exact hϕε u hu
  set ψ' : ℝ → ℝ := fun u => if 0 ≤ u then deriv ψ u else 0
  set ψ'' : ℝ → ℝ := fun u => if 0 ≤ u then deriv (deriv ψ) u else 0
  set φ' : ℝ → ℝ := fun v => if 0 ≤ v then ϕ v else 0
  have hψ'b : ∀ u, |ψ' u| ≤ max B1 B2 := fun u => by
    simp only [ψ']
    split_ifs
    · exact (hb1 u).trans (le_max_left _ _)
    · rw [abs_zero]; positivity
  have hψ''b : ∀ u, |ψ'' u| ≤ max B1 B2 := fun u => by
    simp only [ψ'']
    split_ifs
    · have := hb2 u
      simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero,
        Function.id_def] at this
      exact this.trans (le_max_right _ _)
    · rw [abs_zero]; positivity
  have hφ'b : ∀ v, |φ' v| ≤ Bφ := fun v => by
    simp only [φ']
    split_ifs
    · exact hbφ v
    · rw [abs_zero]; exact hBφ
  have hsupp : ∀ u, u < a → ψ' u = 0 ∧ ψ'' u = 0 := fun u hu => by
    simp only [ψ', ψ'']
    split_ifs with hu0
    · exact hψa u hu0 hu
    · exact ⟨rfl, rfl⟩
  have hφsupp : ∀ v, c₀ < v → φ' v = 0 := fun v hv => by
    simp only [φ']
    split_ifs
    · exact hϕc v hv
    · rfl
  obtain ⟨D, hD0, hD⟩ := exists_norm_collarCommutatorMinus_le WY WM h oY c c.symm c.open_source
    c.contMDiffOn c.open_target c.symm.contMDiffOn (fun z hz => c.toPartialEquiv.map_target hz)
    hC hCT hCs hδ hac hψ'b hψ''b hφ'b hsupp hφsupp (le_max_of_le_left hB1) hBφ
  refine ⟨D * max BP 0, by positivity, fun t ht ht1 x hx y hy => ?_⟩
  have hE := (Real.exp_pos (-(δ ^ 2 / 16) / t)).le
  -- off the window one of the weights vanishes
  by_cases hxA : x ∈ c '' A
  · by_cases hyA : y ∈ c '' A
    · have hxC : x ∈ C := ⟨hx, hxA⟩
      have hyC : y ∈ C := ⟨hy, hyA⟩
      have hwx : ∀ F : ℝ → ℝ, neckWeight c F x = F (-(c.symm x).2) := fun F => by
        simp only [neckWeight, hCT hxC, ↓reduceIte]
      have hy0 : 0 ≤ -(c.symm y).2 := by linarith [hCs y hyC]
      have hwy : neckWeight c ϕ y = φ' (-(c.symm y).2) := by
        simp only [neckWeight, hCT hyC, ↓reduceIte, φ', hy0]
      have hx0 : 0 ≤ -(c.symm x).2 := by linarith [hCs x hxC]
      have e1 : neckWeight c (deriv (deriv ψ)) x = ψ'' (-(c.symm x).2) := by
        rw [hwx]; simp only [ψ'', hx0, ↓reduceIte]
      have e2 : neckWeight c (fun u => 2 * deriv ψ u) x = 2 * ψ' (-(c.symm x).2) := by
        rw [hwx]; simp only [ψ', hx0, ↓reduceIte]
      rw [hwy, e1, e2]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc _ ≤ (D * Real.exp (-(δ ^ 2 / 16) / t)) * max BP 0 :=
            mul_le_mul (hD t ht ht1 x hxC y hyC) ((hPr y hy).trans (le_max_left _ _))
              (norm_nonneg _) (by positivity)
        _ = D * max BP 0 * Real.exp (-(δ ^ 2 / 16) / t) := by ring
    · rw [neckWeight_eq_zero_of_not_mem c hϕ0 hϕε hyA, zero_smul, ContinuousLinearMap.zero_comp,
        norm_zero]
      positivity
  · have hz1 : neckWeight c (deriv (deriv ψ)) x = 0 :=
      neckWeight_eq_zero_of_not_mem c (fun u hu => h2 u (Or.inl hu))
        (fun u hu => h2 u (Or.inr hu)) hxA
    have hz2 : neckWeight c (fun u => 2 * deriv ψ u) x = 0 :=
      neckWeight_eq_zero_of_not_mem c (fun u hu => by simp [h1 u (Or.inl hu)])
        (fun u hu => by simp [h1 u (Or.inr hu)]) hxA
    rw [hz1, hz2, zero_smul, zero_smul, add_zero, smul_zero, ContinuousLinearMap.zero_comp,
      norm_zero]
    positivity

end CollarRBound

end Collar

end IndexTheory
