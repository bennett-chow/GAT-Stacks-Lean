/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.ComponentSplittingReference
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Topology.SlowDiagonal
import Mathlib.Analysis.SpecificLimits.Basic

/-! A single improving reference normalization from eventual splitting families. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

private theorem improving_reference_choose_with_default {α β : Type*} {L : Filter α}
    {P : α → β → Prop} {Q : β → Prop} (b : β) (hb : Q b)
    (h : ∀ᶠ i in L, ∃ b, Q b ∧ P i b) :
    ∃ f : α → β, (∀ i, Q (f i)) ∧ ∀ᶠ i in L, P i (f i) := by
  classical
  let f (i : α) := if hi : ∃ b, Q b ∧ P i b then Classical.choose hi else b
  refine ⟨f, ?_, ?_⟩
  · intro i
    by_cases hi : ∃ b, Q b ∧ P i b
    · simpa only [f, dite_eq_left hi] using (Classical.choose_spec hi).1
    · simpa only [f, dite_eq_right hi] using hb
  · filter_upwards [h] with i hi
    simpa only [f, dite_eq_left hi] using (Classical.choose_spec hi).2

/-- If every positive tolerance eventually admits triangular splittings on
all radii up to a given cap, one can choose a positive error tending to
zero and a single reference map at each original index. The resulting families
are identity at radius two. No subsequence or convergence of matrices is assumed. -/
theorem exists_componentSplitting_improving_reference_normalizations
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i)) (o : ∀ i, M i)
    {k : ℕ} (v : ∀ i, Fin k → M i → ℝ)
    (cap : ℕ → ℝ)
    (hgood : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ R ∈ Icc (2 : ℝ) (cap i),
      ∃ A : Matrix (Fin k) (Fin k) ℝ, A.IsLowerTriangular ∧
        (∀ a, 0 < A a a) ∧ IsComponentSplittingOnBall (g i)
          (fun a y => ∑ b, A a b * v i b y) (o i) R ε) :
    ∃ (δ : ℕ → ℝ) (A : ℕ → Matrix (Fin k) (Fin k) ℝ)
      (B : ℕ → ℝ → Matrix (Fin k) (Fin k) ℝ),
      (∀ i, 0 < δ i ∧ δ i ≤ 1) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ i, (A i).IsLowerTriangular ∧ (∀ a, 0 < A i a a) ∧ B i 2 = 1) ∧
      ∀ᶠ i in atTop, ∀ R ∈ Icc (2 : ℝ) (cap i),
        (B i R).IsLowerTriangular ∧ (∀ a, 0 < B i R a a) ∧
        IsComponentSplittingOnBall (g i)
          (fun a y => ∑ b, B i R a b * (∑ c, A i b c * v i c y)) (o i) R (δ i) := by
  let e := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n ∧ e n ≤ 1 := by
    refine ⟨by dsimp [e]; positivity, ?_⟩
    exact (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨p, hp, hP⟩ := Filter.exists_slow_diagonal
    (fun n i => ∀ R ∈ Icc (2 : ℝ) (cap i),
      ∃ A : Matrix (Fin k) (Fin k) ℝ, A.IsLowerTriangular ∧
        (∀ a, 0 < A a a) ∧ IsComponentSplittingOnBall (g i)
          (fun a y => ∑ b, A a b * v i b y) (o i) R (e n))
    (fun n => hgood (e n) (he n).1)
  let δ := fun i => e (p i)
  have hδzero : Tendsto δ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hp
  let Q := fun d : Matrix (Fin k) (Fin k) ℝ × (ℝ → Matrix (Fin k) (Fin k) ℝ) =>
    d.1.IsLowerTriangular ∧ (∀ a, 0 < d.1 a a) ∧ d.2 2 = 1
  let P := fun i (d : Matrix (Fin k) (Fin k) ℝ × (ℝ → Matrix (Fin k) (Fin k) ℝ)) =>
    ∀ R ∈ Icc (2 : ℝ) (cap i), (d.2 R).IsLowerTriangular ∧
      (∀ a, 0 < d.2 R a a) ∧ IsComponentSplittingOnBall (g i)
        (fun a y => ∑ b, d.2 R a b * (∑ c, d.1 b c * v i c y)) (o i) R (δ i)
  have hdefault : Q (1, fun _ => 1) := by
    refine ⟨?_, fun a => by simp, rfl⟩
    intro a b hab
    change a < b at hab
    simp [ne_of_lt hab]
  have hchoose : ∀ᶠ i in atTop, ∃ d, Q d ∧ P i d := by
    filter_upwards [hP] with i hi
    by_cases hci : 2 ≤ cap i
    · obtain ⟨A, B, hAt, hAp, hB, _, hfamily⟩ :=
        exists_componentSplitting_reference_normalization hci hi
      exact ⟨(A, B), ⟨hAt, hAp, hB⟩, hfamily⟩
    · exact ⟨(1, fun _ => 1), hdefault, fun R hR => (hci (hR.1.trans hR.2)).elim⟩
  obtain ⟨d, hd, hfamily⟩ := improving_reference_choose_with_default
    (1, fun _ => 1) hdefault hchoose
  exact ⟨δ, fun i => (d i).1, fun i => (d i).2, fun i => he (p i), hδzero, hd, hfamily⟩
end DifferentialGeometry
