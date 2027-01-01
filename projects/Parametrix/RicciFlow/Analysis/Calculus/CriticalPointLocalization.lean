/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.CriticalPointMaxima
import RicciFlow.Analysis.Normed.Group.CompactFamilySeparation

/-!
# Localization of a critical branch on a compact search region

Compactness transfers nonvanishing of the base differential away from the
local branch to one common parameter neighborhood. The resulting branch is
the only critical point anywhere in the fixed compact search region. The
parameter space is merely topological. The maximum variant retains a local
quadratic deficit and does not claim a global maximum on the search region.
-/

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff

namespace CriticalPoint

section CompactSeparation

variable {P E F : Type*} [TopologicalSpace P] [TopologicalSpace E]
  [NormedAddCommGroup F]

private theorem exists_uniform_norm_lower_bound (G : P → E → F) {Ω K : Set E}
    (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {p₀ : P}
    (hG : ContinuousOn (Function.uncurry G) (univ ×ˢ Ω))
    (hne : ∀ x ∈ K, G p₀ x ≠ 0) :
    ∃ δ > 0, ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧
      ∀ p ∈ U, ∀ x ∈ K, δ ≤ ‖G p x‖ :=
  hK.exists_uniform_norm_lower_bound G hΩ hKΩ hG hne


end CompactSeparation

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A nondegenerate base critical point isolated in a compact search region
has a continuous branch that remains the only critical point in that entire
region. An actual positive differential margin holds on its outer annulus. -/
theorem exists_continuous_family_on_compact
    (f : P → E → ℝ) {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {a : E} (ha : a ∈ interior K) (p₀ : P)
    (hf : ∀ p, ContDiffOn ℝ 2 (f p) Ω)
    (hdf : ContinuousOn (fun q : P × E => fderiv ℝ (f q.1) q.2) (univ ×ˢ Ω))
    (hH : ContinuousOn (fun q : P × E => fderiv ℝ (fderiv ℝ (f q.1)) q.2)
      (univ ×ˢ Ω))
    (hcrit : fderiv ℝ (f p₀) a = 0)
    (honly : ∀ x ∈ K, fderiv ℝ (f p₀) x = 0 → x = a)
    (A : E ≃L[ℝ] (E →L[ℝ] ℝ))
    (hA : fderiv ℝ (fderiv ℝ (f p₀)) a = A.toContinuousLinearMap) :
    ∃ r > 0, ∃ δ > 0, ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧
      closedBall a (2 * r) ⊆ interior K ∧ ∃ c : P → E,
        ContinuousOn c U ∧ c p₀ = a ∧
        (∀ p ∈ U, c p ∈ ball a (r / 2) ∧ fderiv ℝ (f p) (c p) = 0) ∧
        (∀ p ∈ U, ∀ x ∈ K, fderiv ℝ (f p) x = 0 → x = c p) ∧
        (∀ p ∈ U, ∀ x ∈ K \ ball a r, δ ≤ ‖fderiv ℝ (f p) x‖) ∧
        (∀ p ∈ U, ∀ x ∈ closedBall a (2 * r),
          (fderiv ℝ (fderiv ℝ (f p)) x).IsInvertible) ∧
        (∀ p ∈ U, ∀ x ∈ closedBall a r,
          ‖c p - x‖ ≤ 2 * ‖A.symm (fderiv ℝ (f p) x)‖) := by
  have hiΩ : interior K ⊆ Ω := interior_subset.trans hKΩ
  have hprod : (univ : Set P) ×ˢ interior K ⊆ univ ×ˢ Ω := prod_mono Subset.rfl hiΩ
  obtain ⟨r, hr, U₁, hU₁, hp₁, hball, c, hc, hc₀, hspec, huniq, hinv, hloc⟩ :=
    exists_continuous_family f isOpen_interior ha p₀
      (fun p => (hf p).mono hiΩ) (hdf.mono hprod) (hH.mono hprod) hcrit A hA
  have hne (x : E) (hx : x ∈ K \ ball a r) : fderiv ℝ (f p₀) x ≠ 0 := by
    intro hz
    have hxa := honly x hx.1 hz
    subst x
    exact hx.2 (mem_ball_self hr)
  obtain ⟨δ, hδ, U₂, hU₂, hp₂, hgap⟩ := exists_uniform_norm_lower_bound
    (fun p x => fderiv ℝ (f p) x) hΩ (hK.diff isOpen_ball)
      (fun x hx => hKΩ hx.1) hdf hne
  refine ⟨r, hr, δ, hδ, U₁ ∩ U₂, hU₁.inter hU₂, ⟨hp₁, hp₂⟩,
    hball, c, hc.mono inter_subset_left, hc₀, fun p hp => hspec p hp.1, ?_,
    fun p hp => hgap p hp.2, fun p hp => hinv p hp.1, fun p hp => hloc p hp.1⟩
  intro p hp x hx hzero
  by_cases hxb : x ∈ ball a r
  · exact huniq p hp.1 x (ball_subset_closedBall hxb) hzero
  · have hg := hgap p hp.2 x ⟨hx, hxb⟩
    rw [hzero, norm_zero] at hg
    exact (not_le_of_gt hδ hg).elim

/-- Strict negativity of the actual base Hessian produces the same global
critical-point localization on a compact search region, together with a
uniform local quadratic deficit and a branch of strict local maxima. -/
theorem exists_continuous_maximum_family_on_compact
    (f : P → E → ℝ) {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {a : E} (ha : a ∈ interior K) (p₀ : P)
    (hf : ∀ p, ContDiffOn ℝ 2 (f p) Ω)
    (hdf : ContinuousOn (fun q : P × E => fderiv ℝ (f q.1) q.2) (univ ×ˢ Ω))
    (hH : ContinuousOn (fun q : P × E => fderiv ℝ (fderiv ℝ (f q.1)) q.2)
      (univ ×ˢ Ω))
    (hcrit : fderiv ℝ (f p₀) a = 0)
    (honly : ∀ x ∈ K, fderiv ℝ (f p₀) x = 0 → x = a)
    (hneg : ∀ v : E, v ≠ 0 → (fderiv ℝ (fderiv ℝ (f p₀)) a) v v < 0) :
    ∃ r > 0, ∃ μ > 0, ∃ δ > 0, ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧
      closedBall a (2 * r) ⊆ interior K ∧ ∃ c : P → E,
        ContinuousOn c U ∧ c p₀ = a ∧
        (∀ p ∈ U, c p ∈ ball a (r / 2) ∧ fderiv ℝ (f p) (c p) = 0) ∧
        (∀ p ∈ U, ∀ x ∈ K, fderiv ℝ (f p) x = 0 → x = c p) ∧
        (∀ p ∈ U, ∀ x ∈ K \ ball a r, δ ≤ ‖fderiv ℝ (f p) x‖) ∧
        (∀ p ∈ U, ∀ x ∈ closedBall a (2 * r),
          (fderiv ℝ (fderiv ℝ (f p)) x).IsInvertible ∧
          ∀ v : E, (fderiv ℝ (fderiv ℝ (f p)) x) v v ≤ -(2 * μ) * ‖v‖ ^ 2) ∧
        (∀ p ∈ U, ∀ x ∈ closedBall a r,
          f p x ≤ f p (c p) - μ * ‖x - c p‖ ^ 2) ∧
        (∀ p ∈ U, IsLocalMax (f p) (c p) ∧
          ∀ᶠ x in 𝓝[≠] (c p), f p x < f p (c p)) := by
  have hiΩ : interior K ⊆ Ω := interior_subset.trans hKΩ
  have hprod : (univ : Set P) ×ˢ interior K ⊆ univ ×ˢ Ω := prod_mono Subset.rfl hiΩ
  obtain ⟨r, hr, μ, hμ, U₁, hU₁, hp₁, hball, c, hc, hc₀, hspec, huniq, hinv, hdef, hmax⟩ :=
    exists_continuous_maximum_family f isOpen_interior ha p₀
      (fun p => (hf p).mono hiΩ) (hdf.mono hprod) (hH.mono hprod) hcrit hneg
  have hne (x : E) (hx : x ∈ K \ ball a r) : fderiv ℝ (f p₀) x ≠ 0 := by
    intro hz
    have hxa := honly x hx.1 hz
    subst x
    exact hx.2 (mem_ball_self hr)
  obtain ⟨δ, hδ, U₂, hU₂, hp₂, hgap⟩ := exists_uniform_norm_lower_bound
    (fun p x => fderiv ℝ (f p) x) hΩ (hK.diff isOpen_ball)
      (fun x hx => hKΩ hx.1) hdf hne
  refine ⟨r, hr, μ, hμ, δ, hδ, U₁ ∩ U₂, hU₁.inter hU₂, ⟨hp₁, hp₂⟩,
    hball, c, hc.mono inter_subset_left, hc₀, fun p hp => hspec p hp.1, ?_,
    fun p hp => hgap p hp.2, fun p hp => hinv p hp.1, fun p hp => hdef p hp.1,
    fun p hp => hmax p hp.1⟩
  intro p hp x hx hzero
  by_cases hxb : x ∈ ball a r
  · exact huniq p hp.1 x (ball_subset_closedBall hxb) hzero
  · have hg := hgap p hp.2 x ⟨hx, hxb⟩
    rw [hzero, norm_zero] at hg
    exact (not_le_of_gt hδ hg).elim

end CriticalPoint
