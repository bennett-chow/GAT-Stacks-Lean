import Continuation.DiracLinearODE.OpenExistence
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Actual linear ODE existence and uniqueness on closed intervals, including endpoints. -/
noncomputable section

open Set
open scoped Topology NNReal ContDiff

namespace DifferentialGeometry.Analysis.ODE.Flow

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem exists_linear_ode_solution_on_Icc [CompleteSpace G]
    {A : ℝ → G →L[ℝ] G} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hA : ContinuousOn A (Icc a b)) (z₀ : G) :
    ∃ Z : ℝ → G, Z t₀ = z₀ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt Z (A t (Z t)) (Icc a b) t := by
  let B : ℝ → G →L[ℝ] G := fun t => A (projIcc a b (ht₀.1.trans ht₀.2) t)
  have hB : Continuous B :=
    (continuousOn_iff_continuous_domRestrict.mp hA).comp continuous_projIcc
  have ht₀' : t₀ ∈ Ioo (a - 1) (b + 1) := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  obtain ⟨Z, hZ₀, hZ⟩ := ODE.exists_linearODE_solution_on_Ioo ht₀' hB.continuousOn z₀
  refine ⟨Z, hZ₀, ?_⟩
  intro t ht
  have ht' : t ∈ Ioo (a - 1) (b + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa only [B, projIcc_of_mem _ ht] using (hZ t ht').hasDerivWithinAt (s := Icc a b)

theorem linear_ode_unique_on_Icc
    {A : ℝ → G →L[ℝ] G} {a b t₀ : ℝ} {Z W : ℝ → G}
    (ht₀ : t₀ ∈ Icc a b) (hA : ContinuousOn A (Icc a b))
    (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (A t (Z t)) (Icc a b) t)
    (hW : ∀ t ∈ Icc a b, HasDerivWithinAt W (A t (W t)) (Icc a b) t)
    (hinit : Z t₀ = W t₀) : EqOn Z W (Icc a b) := by
  obtain ⟨q, _, hq⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, ht₀⟩ hA.norm
  let K : ℝ≥0 := ⟨‖A q‖, norm_nonneg _⟩
  have hLip (t : ℝ) (ht : t ∈ Icc a b) : LipschitzOnWith K (A t) univ :=
    ((A t).lipschitzWith_of_opNorm_le (K := K) (hq ht)).lipschitzOnWith
  have hZcont : ContinuousOn Z (Icc a b) := fun t ht => (hZ t ht).continuousWithinAt
  have hWcont : ContinuousOn W (Icc a b) := fun t ht => (hW t ht).continuousWithinAt
  rw [← Icc_union_Icc_eq_Icc ht₀.1 ht₀.2]
  refine EqOn.union ?_ ?_
  · have hsub : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
    exact ODE_solution_unique_of_mem_Icc_left
      (v := fun t z => A t z) (s := fun _ => univ)
      (fun t ht => hLip t (hsub (Ioc_subset_Icc_self ht)))
      (hZcont.mono hsub)
      (fun t ht => (hZ t (hsub (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2.trans ht₀.2⟩))
      (fun _ _ => mem_univ _) (hWcont.mono hsub)
      (fun t ht => (hW t (hsub (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2.trans ht₀.2⟩))
      (fun _ _ => mem_univ _) hinit
  · have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
    exact ODE_solution_unique_of_mem_Icc_right
      (v := fun t z => A t z) (s := fun _ => univ)
      (fun t ht => hLip t (hsub (Ico_subset_Icc_self ht)))
      (hZcont.mono hsub)
      (fun t ht => (hZ t (hsub (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀.1.trans ht.1, ht.2⟩))
      (fun _ _ => mem_univ _) (hWcont.mono hsub)
      (fun t ht => (hW t (hsub (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀.1.trans ht.1, ht.2⟩))
      (fun _ _ => mem_univ _) hinit


/-- Continuous finite-dimensional coefficients give invertible fundamental operators,
including the initial and final points of a closed interval. -/
theorem exists_linear_ode_fundamental_on_Icc [FiniteDimensional ℝ G]
    {A : ℝ → G →L[ℝ] G} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hA : ContinuousOn A (Icc a b)) :
    ∃ Φ : ℝ → G →L[ℝ] G, Φ t₀ = ContinuousLinearMap.id ℝ G ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt Φ ((A t).comp (Φ t)) (Icc a b) t) ∧
      ∀ t ∈ Icc a b, (Φ t).IsInvertible := by
  let : CompleteSpace G := FiniteDimensional.complete ℝ G
  let B : ℝ → (G →L[ℝ] G) →L[ℝ] (G →L[ℝ] G) :=
    fun t => ContinuousLinearMap.compL ℝ G G G (A t)
  have hB : ContinuousOn B (Icc a b) :=
    (ContinuousLinearMap.compL ℝ G G G).continuous.comp_continuousOn hA
  obtain ⟨Φ, hΦ₀, hΦ⟩ := exists_linear_ode_solution_on_Icc ht₀ hB
    (ContinuousLinearMap.id ℝ G)
  change ∀ t ∈ Icc a b, HasDerivWithinAt Φ ((A t).comp (Φ t)) (Icc a b) t at hΦ
  refine ⟨Φ, hΦ₀, hΦ, ?_⟩
  intro t ht
  have hval (v : G) (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivWithinAt (fun q => Φ q v) (A r (Φ r v)) (Icc a b) r := by
    simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
      (hΦ r hr).clm_apply (hasDerivWithinAt_const r (Icc a b) v)
  have hinj : Function.Injective (Φ t) := by
    intro v w hvw
    have h := linear_ode_unique_on_Icc ht hA (hval v) (hval w) hvw ht₀
    simpa only [hΦ₀, ContinuousLinearMap.id_apply] using h
  have hsurj := LinearMap.surjective_of_injective (f := (Φ t).toLinearMap) hinj
  refine ⟨(LinearEquiv.ofBijective (Φ t).toLinearMap
    ⟨hinj, hsurj⟩).toContinuousLinearEquiv, ?_⟩
  ext v
  rfl

end DifferentialGeometry.Analysis.ODE.Flow
