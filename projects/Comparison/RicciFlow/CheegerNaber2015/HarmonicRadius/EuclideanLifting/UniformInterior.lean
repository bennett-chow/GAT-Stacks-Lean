/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.MovingJets
import RicciFlow.CheegerNaber2015.Slicing.HorizontalLift.Gram

/-! # Uniform pointwise first and second splitting errors on the original interior ball -/

noncomputable section
open Set Metric Manifold Filter
open scoped NNReal ContDiff Manifold Topology
namespace DifferentialGeometry.HarmonicRadius
open Geometry.Operator Geometry.Connection Tensor0SBundle

theorem eventually_all_centers_of_subsequence {X : ℕ → Type*} {U : ∀ s, Set (X s)}
    {P : ∀ s, X s → Prop}
    (h : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (x : ∀ s, X (σ s)), (∀ s, x s ∈ U (σ s)) →
      ∀ᶠ s in atTop, P (σ s) (x s)) : ∀ᶠ s in atTop, ∀ x ∈ U s, P s x := by
  by_contra hn
  obtain ⟨σ, hσ, hfail⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at hfail
  choose x hx hbad using hfail
  obtain ⟨s, hs⟩ := (h σ hσ x hx).exists
  exact hbad s hs

variable {n k : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))] {M : ℕ → Type*}
    [∀ s, TopologicalSpace (M s)] [∀ s, ChartedSpace (Coordinates n) (M s)]
    [∀ s, IsManifold (𝓡 n) ∞ (M s)] [∀ s, T2Space (M s)] [∀ s, SigmaCompactSpace (M s)]
    [∀ s, ConnectedSpace (M s)] [∀ s, T2Space (TangentBundle (𝓡 n) (M s))]
    {g : ∀ s, SmoothRiemannianMetric (𝓡 n) (M s)}
    {p : ∀ s, M s} {u : ∀ s, Fin k → M s → ℝ} {ε : ℕ → ℝ} {r : ℝ}

theorem IsInteriorSplittingSequence.eventually_uniform_jets
    (H : IsInteriorSplittingSequence g p u ε r)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ s in atTop, ∀ x ∈ riemannianBallOf (g s) (p s) 4,
      ‖HorizontalLift.gram (g s) (u s) x - HorizontalLift.identity k‖ < η ∧
        HorizontalLift.hessianSum (g s) (u s) x < η := by
  let τ := η / (k + 1)
  have ht : 0 < τ := div_pos hη (by positivity)
  let G s (x : M s) (a b : Fin k) := (g s).inner x (gradFun (g s) (u s a) x)
    (gradFun (g s) (u s b) x) - if a = b then 1 else 0
  let Q s (x : M s) (a : Fin k) := normSq0S (g s) x 2 (hessTensorAt (g s) (u s a) x)
  have hG : ∀ᶠ s in atTop, ∀ a b, ∀ x ∈ riemannianBallOf (g s) (p s) 4, |G s x a b| < η := by
    exact eventually_all.mpr fun a => eventually_all.mpr fun b =>
      eventually_all_centers_of_subsequence (fun _ hσ _ hx =>
        (H.subsequence hσ).eventually_gramError_center_lt hx a b hη)
  have hQ : ∀ᶠ s in atTop, ∀ a, ∀ x ∈ riemannianBallOf (g s) (p s) 4, Q s x a < τ ^ 2 := by
    exact eventually_all.mpr fun a => eventually_all_centers_of_subsequence (fun _ hσ _ hx =>
      (H.subsequence hσ).eventually_hessianEnergy_center_lt hx a (sq_pos_of_pos ht))
  filter_upwards [hG, hQ] with s hgs hqs x hx
  constructor
  · apply (pi_norm_lt_iff hη).mpr fun a => (pi_norm_lt_iff hη).mpr fun b => ?_
    change |(g s).inner x (gradFun (g s) (u s a) x) (gradFun (g s) (u s b) x) -
      (1 : Matrix (Fin k) (Fin k) ℝ) a b| < η
    rw [Matrix.one_apply]
    exact hgs a b x hx
  · have he (a : Fin k) : Real.sqrt (Q s x a) ≤ τ :=
      (Real.sqrt_le_iff.mpr ⟨ht.le, (hqs a x hx).le⟩)
    calc
      _ ≤ ∑ _a : Fin k, τ := Finset.sum_le_sum fun a _ => he a
      _ = k * τ := by simp
      _ < η := by
        have hpos : 0 < (k : ℝ) + 1 := by positivity
        dsimp [τ]
        rw [← mul_div_assoc, div_lt_iff₀ hpos]
        nlinarith

end DifferentialGeometry.HarmonicRadius
