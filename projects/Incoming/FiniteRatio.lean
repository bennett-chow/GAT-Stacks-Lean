/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu singular ambient inputs.
-/
import FiniteRatioInputs

/-! # Ambient embeddings tested with the finite tuple of ratios

Strict positivity stays on the original local embedding. The redundant
projective coordinate appears only in the real smoothness argument.
-/

noncomputable section
open Filter Topology
open scoped ContDiff
namespace MMPCheck.Projective.FiniteRatioInput

variable {Y β ι : Type*} [TopologicalSpace Y] [Fintype β] [DecidableEq β]
    [Fintype ι] {w : Y → β → ℂ} {y : Y} {b : β}

/-- A return of the finite tuple suffices to lift all holomorphic germs. -/
theorem of_return (hw : RatioPatches w) (hb : w y b ≠ 0)
    (C : Y → ι → ℂ) (hc : ∀ i, ProjectiveGerm w y (fun t => C t i))
    (G : (ι → ℂ) → {i // i ≠ b} → ℂ)
    (hg : ContDiffAt ℂ ω G (C y))
    (he : ∀ᶠ t in 𝓝 y, affineRatios b (w t) = G (C t)) :
    AmbientEmbedding w y C := by
  refine ⟨hc, ?_⟩
  intro φ hφ
  obtain ⟨A, hA, h⟩ := projective_germ_in_patch hw hb hφ
  rw [he.self_of_nhds] at hA
  refine ⟨A ∘ G, hA.comp _ hg, ?_⟩
  filter_upwards [h, he] with t ht hgt
  rw [ht, hgt, Function.comp_apply]

/-- Extra equations may supply the missing transverse derivatives at a
singular point. Their values vanish along the variety. -/
theorem of_paired_jet {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [FiniteDimensional ℂ K] (hw : RatioPatches w) (hb : w y b ≠ 0)
    (C : Y → ι → ℂ)
    (R : ({i // i ≠ b} → ℂ) → (ι → ℂ) × K)
    (hR : ContDiffAt ℂ ω R (affineRatios b (w y)))
    (hJ : Function.Injective (fderiv ℂ R (affineRatios b (w y))))
    (he : ∀ᶠ t in 𝓝 y, R (affineRatios b (w t)) = (C t, 0)) :
    AmbientEmbedding w y C := by
  have hc (i) : ProjectiveGerm w y (fun t => C t i) := by
    refine ⟨b, hb, fun z => (R z).1 i, contDiffAt_pi.mp hR.fst i, ?_⟩
    filter_upwards [he] with t ht
    rw [ht]
  obtain ⟨H, hH, hi⟩ := holomorphic_left_inverse R _ (hR.of_le le_top) hJ
  let S : (ι → ℂ) → (ι → ℂ) × K := fun c => (c, 0)
  have hS : ContDiffAt ℂ ∞ S (C y) := contDiffAt_id.prodMk contDiffAt_const
  rw [he.self_of_nhds] at hH
  change ContDiffAt ℂ ∞ H (S (C y)) at hH
  have hg : ContDiffAt ℂ ∞ (H ∘ S) (C y) := hH.comp (C y) hS
  refine of_return hw hb C hc (H ∘ S)
    (contDiffAt_pi.mpr fun i => analytic_germ_of_complex_smooth (contDiffAt_pi.mp hg i)) ?_
  filter_upwards [he, (ratio_continuousAt hw hb).eventually hi] with t ht h
  change H (R (affineRatios b (w t))) = affineRatios b (w t) at h
  rw [ht] at h
  exact h.symm

/-- For a smooth weight there is no need for a return map or rank condition. -/
theorem smooth_forward {d : ℕ} {u : Y → Fin (d + 1) → ℂ} {b : Fin (d + 1)}
    (hu : RatioPatches u) (hb : u y b ≠ 0)
    (C : Y → ι → ℂ) (hc : ∀ i, ProjectiveGerm u y (fun t => C t i))
    (P : (ι → ℂ) → ℝ) (p : Y → ℝ)
    (hs : ∀ᶠ x in 𝓝 (C y), ContDiffAt ℝ ∞ P x)
    (hp : ∀ᶠ t in 𝓝 y, P (C t) = p t) : AmbientSmoothGerm u y p := by
  let Z := fun t => affineRatios b (u t)
  let W := fun t i => (u t b)⁻¹ * u t i
  let D := fun (z : Fin (d + 1) → ℂ) (j : {i // i ≠ b}) => z j.val
  have hD : ContDiff ℂ ω D := contDiff_pi.mpr fun j => contDiff_apply ℂ ℂ j.val
  have hw (i) : ProjectiveGerm u y (fun t => W t i) := by
    by_cases hi : i = b
    · subst i
      refine ⟨b, hb, fun _ => 1, contDiffAt_const, ?_⟩
      filter_upwards [(hu b).1.eventually_mem hb] with t ht
      exact inv_mul_cancel₀ (show u t b ≠ 0 from ht)
    · exact ⟨b, hb, fun z => z ⟨i, hi⟩, contDiffAt_apply ℂ ℂ (⟨i, hi⟩ : {j // j ≠ b}) _,
        Eventually.of_forall fun _ => rfl⟩
  have hem := of_return hu hb W hw D hD.contDiffAt (Eventually.of_forall fun _ => rfl)
  obtain ⟨F, hF, he⟩ := ambient_lift_pi (y := y) Z C fun i =>
    projective_germ_in_patch hu hb (hc i)
  let L := F ∘ D
  have hL : ContDiffAt ℂ ω L (W y) := hF.comp (W y) hD.contDiffAt
  have eq : C y = L (W y) := he.self_of_nhds
  rw [eq] at hs
  refine ⟨d+1, W, P ∘ L, hem, ?_, ?_⟩
  · filter_upwards [hL.eventually (by simp), hL.continuousAt.eventually hs] with x hx hpx
    exact hpx.comp x ((hx.of_le le_top).restrict_scalars ℝ)
  filter_upwards [he, hp] with t ht hpt
  rw [ht] at hpt
  exact hpt

/-- Test the embedding in both directions on the same patch. -/
theorem embedding_iff (hw : RatioPatches w) (hb : w y b ≠ 0) (C : Y → ι → ℂ) :
    AmbientEmbedding w y C ↔ TwoMaps w y b C := by
  refine ⟨embedding_lifts hw hb, ?_⟩
  rintro ⟨F, G, hF, hG, h⟩
  refine of_return hw hb C (fun i => ?_) G hG (h.mono fun _ ht => ht.2)
  refine ⟨b, hb, fun z => F z i, contDiffAt_pi.mp hF i, ?_⟩
  exact h.mono fun _ ht => congrFun ht.1 i

/-- Local tests on an arbitrary projective embedding. Both implications
preserve the functions, patch domains and the original strictly positive lifts. -/
theorem finite_tests (Y ι : Type*) [TopologicalSpace Y] : FiniteTests Y ι := by
  intro d f hf w
  have hw : RatioPatches w := ratio_patches_of_embedding f hf
  constructor
  · intro U P
    constructor
    · rintro ⟨ho, hc, hs, he⟩
      refine ⟨⟨U, P, ho, hc, ?_, ?_⟩, rfl, rfl⟩
      · intro i y hy
        obtain ⟨a, ha, m, C, H, lift, pos, eq⟩ := hs i y hy
        exact ⟨m, C, H, (embedding_iff hw ha C).mpr lift, pos, eq⟩
      intro i j y hi hj
      obtain ⟨a, ha, H, hH, e⟩ := he i j y hi hj
      exact ⟨fun t => H (affineRatios a (w t)), ⟨a, ha, H, hH, EventuallyEq.rfl⟩, e⟩
    rintro ⟨A, rfl, rfl⟩
    refine ⟨A.isOpen, A.covers, ?_, ?_⟩
    · intro i y hy
      obtain ⟨a, ha⟩ := Function.ne_iff.mp (f y).rep_nonzero
      obtain ⟨m, C, H, hC, pos, e⟩ := A.strict i y hy
      exact ⟨a, ha, m, C, H, embedding_lifts hw ha hC, pos, e⟩
    intro i j y hi hj
    obtain ⟨g, ⟨a, ha, H, hH, e⟩, hg⟩ := A.overlap i j y hi hj
    refine ⟨a, ha, H, hH, ?_⟩
    filter_upwards [e, hg] with t ht hgt
    rw [hgt, ht]
  intro y a ha
  refine ⟨fun _ C => embedding_iff hw ha C, ?_⟩
  intro p
  let Z := fun t => affineRatios a (w t)
  constructor
  · rintro ⟨m, C, H, hc, hs, he⟩
    obtain ⟨F, _, hF, _, eq⟩ := embedding_lifts hw ha hc
    rw [eq.self_of_nhds.1] at hs
    refine ⟨H ∘ F, ?_, ?_⟩
    · filter_upwards [hF.eventually (by simp), hF.continuousAt.eventually hs] with z hz h
      exact h.comp z ((hz.of_le le_top).restrict_scalars ℝ)
    filter_upwards [eq, he] with t ht h
    exact (congrArg H ht.1.symm).trans h
  rintro ⟨H, hH, h⟩
  exact smooth_forward hw ha Z
    (fun i => ⟨a, ha, fun z => z i, contDiffAt_apply ℂ ℂ i _, EventuallyEq.rfl⟩) H p hH h

end MMPCheck.Projective.FiniteRatioInput
end
