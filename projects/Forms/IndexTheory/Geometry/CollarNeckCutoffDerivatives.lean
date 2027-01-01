import IndexTheory.Geometry.NeckCutoffSupport
import IndexTheory.Geometry.CollarNeckWeight

/-! # Derivative transition zones for the nested collar cutoffs -/
noncomputable section
open Classical Set Function Filter Manifold DifferentialGeometry
open scoped Topology ContDiff Manifold BigOperators
namespace IndexTheory

/-- A single bound controls any prescribed finite collection of derivatives of the neck cutoff. -/
theorem exists_bound_deriv_neckChi {s : ℝ} (hs : 0 < s) (J : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ J, ∀ u : ℝ, |deriv^[j] (neckChi s) u| ≤ B := by
  choose B hB hb using exists_bound_iteratedDeriv_neckChi hs
  refine ⟨∑ j ∈ Finset.range (J+1), B j,Finset.sum_nonneg (fun j _ => hB j),?_⟩
  intro j hj u
  rw [← iteratedDeriv_eq_iterate]
  exact (hb j u).trans (Finset.single_le_sum (fun i _ => hB i) (Finset.mem_range.mpr (by omega)))

namespace Collar
variable {Y M : Type*} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞)

/-- Every positive-order collar-cutoff derivative vanishes away from its transported
transition bands. No geometric side relation is needed for this localization. -/
theorem neckWeight_iterate_deriv_neckChi_eq_zero_off_transition
    {s : ℝ} (hs : 0 < s) {x : M}
    (hx : x ∉ c '' (univ ×ˢ (Icc (-(s / 4)) (-(s / 8)) ∪ Icc (s / 8) (s / 4))))
    {j : ℕ} (hj : 0 < j) : neckWeight c (deriv^[j] (neckChi s)) x = 0 := by
  by_cases ht : x ∈ c.target
  · have hu : -(c.symm x).2 ∉ Icc (-(s / 4)) (-(s / 8)) ∪ Icc (s / 8) (s / 4) := by
      intro hu
      apply hx
      refine ⟨c.symm x,⟨mem_univ _,?_⟩,c.toPartialEquiv.right_inv ht⟩
      rcases hu with hu | hu
      · exact Or.inr ⟨by linarith [hu.2],by linarith [hu.1]⟩
      · exact Or.inl ⟨by linarith [hu.2],by linarith [hu.1]⟩
    have he : ∃ a : ℝ, neckChi s =ᶠ[𝓝 (-(c.symm x).2)] fun _ => a := by
      by_cases hl : -(c.symm x).2 < -(s / 4)
      · exact ⟨0,neckChi_eventually_eq_zero hs (Or.inl hl)⟩
      by_cases hr : s / 4 < -(c.symm x).2
      · exact ⟨0,neckChi_eventually_eq_zero hs (Or.inr hr)⟩
      refine ⟨1,neckChi_eventually_eq_one hs ⟨?_,?_⟩⟩
      · by_contra hn
        exact hu (Or.inl ⟨by linarith,by linarith⟩)
      · by_contra hn
        exact hu (Or.inr ⟨by linarith,by linarith⟩)
    obtain ⟨a,ha⟩ := he
    simp only [neckWeight,ht,↓reduceIte]
    rw [← iteratedDeriv_eq_iterate,ha.iteratedDeriv_eq j]
    simp only [iteratedDeriv_const,Nat.ne_of_gt hj,↓reduceIte]
  · simp only [neckWeight,ht,↓reduceIte]

/-- Derivatives of the outer output cutoff vanish on the transported transition bands
of the middle source cutoff. -/
theorem neckWeight_iterate_deriv_neckChi_eq_zero_on_source_transition
    {ε s : ℝ} (hs : 0 < s) (hsε : s / 2 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) {x : M}
    (hx : x ∈ c '' (univ ×ˢ (Icc (-(s / 16)) (-(s / 32)) ∪ Icc (s / 32) (s / 16))))
    {j : ℕ} (hj : 0 < j) : neckWeight c (deriv^[j] (neckChi s)) x = 0 := by
  obtain ⟨p,hp,rfl⟩ := hx
  have hb : -(s / 16) ≤ p.2 ∧ p.2 ≤ s / 16 := by
    rcases hp.2 with hp | hp
    · exact ⟨hp.1,by linarith [hp.2]⟩
    · exact ⟨by linarith [hp.1],hp.2⟩
  have hpS : p ∈ c.source := hsrc ⟨mem_univ _,by linarith [hb.1],by linarith [hb.2]⟩
  rw [neckWeight_apply_of_mem c _ hpS,← iteratedDeriv_eq_iterate]
  exact iteratedDeriv_neckChi_eq_zero_of_mem_plateau hs
    ⟨by linarith [hb.2],by linarith [hb.1]⟩ hj

end Collar
end IndexTheory
