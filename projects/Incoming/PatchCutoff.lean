/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu initial current.
-/
import PatchInputs

/-! # A compact lift of a complementary test through a holomorphic map -/

noncomputable section
open Set Filter Function
open scoped ContDiff Topology
namespace MMPCheck.Projective

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G] {m : ℕ}

/-- Multiply a pulled-back form by a cutoff equal to one on K. Outside
the holomorphic domain it is locally zero. The factorization uses the
complex derivative only where the cutoff can be nonzero. -/
theorem compact_lift {K B : Set G} {D : Set E} (hk : IsCompact K)
    (ho : IsOpen B) (hkb : K ⊆ B) (hd : IsOpen D)
    (H : G → E) (hH : ContDiffOn ℂ ω H B) (hm : MapsTo H B D)
    (τ : E → E [⋀^Fin m]→L[ℝ] ℝ) (ht : ContDiffOn ℝ ∞ τ D)
    (hj : ∀ z ∈ D, ∀ v : Fin m → E, τ z (fun i => Complex.I • v i) = τ z v) :
    ∃ (ρ : G → ℝ) (η : G → G [⋀^Fin m]→L[ℝ] ℝ), (∀ z ∈ K, ρ z = 1) ∧
      (∀ z, η z = ρ z • testPullback H τ z) ∧
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (tsupport η ⊆ B) ∧
      ∀ z, ∃ (L : G →L[ℂ] E) (ξ : E [⋀^Fin m]→L[ℝ] ℝ),
        (∀ v : Fin m → E, ξ (fun i => Complex.I • v i) = ξ v) ∧
        ∀ v : Fin m → G, η z v = ξ (L ∘ v) := by
  obtain ⟨S, hs, hks, hsb⟩ := exists_compact_between hk ho hkb
  obtain ⟨ρ, hρ, _, supp, one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hk.isClosed hks
  let η := fun z => ρ z • testPullback H τ z
  have hη : tsupport η ⊆ S := by
    apply closure_minimal _ hs.isClosed
    intro z hz
    have h : z ∈ support ρ := fun h => hz (by simp [η, h])
    rw [supp] at h
    exact interior_subset h
  refine ⟨ρ, η, fun z hz => (one z).mp hz, fun _ => rfl, ?_,
    hs.of_isClosed_subset (isClosed_tsupport _) hη, hη.trans hsb, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ S
    · have h := hsb hz
      exact hρ.contDiffAt.smul (testPullback_smooth
        ((hH.contDiffAt (ho.mem_nhds h)).of_le (by simp))
        (ht.contDiffAt (hd.mem_nhds (hm h))))
    have eq : η =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hs.isClosed.isOpen_compl.mem_nhds hz] with y hy
      exact notMem_support.mp fun a => hy (hη (subset_closure a))
    exact contDiffAt_const.congr_of_eventuallyEq eq
  intro z
  by_cases hz : z ∈ B
  · have d := (hH.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    refine ⟨fderiv ℂ H z, ρ z • τ (H z), ?_, ?_⟩
    · intro v
      exact congrArg (ρ z • ·) (hj _ (hm hz) v)
    intro v
    unfold η testPullback
    rw [d.fderiv_restrictScalars ℝ]
    rfl
  have he : η z = 0 := notMem_support.mp fun a => hz (hsb (hη (subset_closure a)))
  exact ⟨0, 0, fun _ => rfl, fun v => by rw [he]; rfl⟩

end MMPCheck.Projective
end
