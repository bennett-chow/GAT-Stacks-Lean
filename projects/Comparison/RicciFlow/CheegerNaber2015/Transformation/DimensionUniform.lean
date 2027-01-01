/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.UniformRank
import RicciFlow.CheegerNaber2015.Scalar.Transformation
import RicciFlow.CheegerNaber2015.Splitting.ScaleTolerance
import RicciFlow.CheegerNaber2015.Laplacian.SplittingRank

/-!
# The transformation theorem with a dimension-only tolerance

A sufficiently small splitting tolerance forces the target rank to be at most
the manifold dimension. Taking the minimum over those finitely many ranks
gives the quantifier order of Cheeger–Naber, Theorem 1.32.
-/

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers

universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Eucl" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

/-- Theorem 1.32. On a complete connected smooth manifold of positive dimension,
each positive radius between the geometric singular scale and one half admits
a lower triangular change of splitting coordinates with positive diagonal.
The tolerance depends only on the dimension and the requested accuracy. -/
theorem exists_componentSplitting_transformation (n : ℕ) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (Eucl n) ∞ M]
        [T2Space M] [T2Space (TangentBundle (Eucl n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
        (g : SmoothRiemannianMetric (Eucl n) M) (hg : RiemannianMetricComplete g),
        RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * δ) →
        ∀ (p : M) (k : ℕ) (u : Fin k → M → ℝ) (hu : IsComponentSplittingOnBall g u p 2 δ)
          (x : M) (hx : x ∈ riemannianBallOf g p 1) (r : ℝ),
          0 < r → r ≤ 1 / 2 → hu.singularScale hg hx ≤ r →
          ∃ A : Matrix (Fin k) (Fin k) ℝ, A.IsLowerTriangular ∧ (∀ i, 0 < A i i) ∧
            IsComponentSplittingOnBall g (fun i y => ∑ j, A i j * u j y) x r ε := by
  classical
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
  have hdim : Module.finrank ℝ (Euc n) = n := by simp
  by_cases h1 : n = 1
  · obtain ⟨d, hd, hdε, hd1, hscalar⟩ := exists_scalar_transformation.{u} n hn hε
    let δ := min d (1 / 8)
    have hδd : δ ≤ d := min_le_left _ _
    refine ⟨δ, lt_min hd (by norm_num), hδd.trans hdε, hδd.trans hd1, ?_⟩
    intro M _ _ _ _ _ _ _ g hg hRic p k u hu x hx r hr hrhalf hs
    have hk := hu.rank_le_finrank (by
      rw [hdim, h1]
      have hδ : δ ≤ 1 / 8 := min_le_right _ _
      norm_num
      linarith)
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · refine ⟨1, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
      obtain ⟨hm0, hmfin⟩ := riemannianBall_volume_ne_zero_ne_top g hg x hr
      exact ⟨hr, hε, hm0, hmfin, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0⟩
    · have hRic' : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * d) := by
        simpa [h1] using hRic
      obtain ⟨a, ha, hsplt⟩ := hscalar M g hg hRic' p u (hu.mono hδd) x hx r hr hrhalf
        ((hu.singularScale_mono_tolerance hδd hg hx).trans hs)
      refine ⟨fun _ _ => a, ?_, fun _ => ha, ?_⟩
      · intro i j hij
        obtain rfl : j = i := Subsingleton.elim _ _
        exact (lt_irrefl _ hij).elim
      · simpa only [Fin.sum_univ_one] using hsplt
  have hn2 : 2 ≤ Module.finrank ℝ (Euc n) := by omega
  choose d hd hdε hd1 hRank using fun k : Fin (n + 1) =>
    exists_pos_componentSplitting_transformation_of_rank.{u, 0, 0}
      (I := Eucl n) hn2 k.val hε
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  let b := ((n : ℝ) + 1) ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  let δ := min (d j) (1 / (2 * b))
  have hδ : 0 < δ := lt_min (hd j) (by positivity)
  have hδ₁ : δ ≤ 1 := (min_le_left _ _).trans (hd1 j)
  refine ⟨δ, hδ, (min_le_left _ _).trans (hdε j), hδ₁, ?_⟩
  intro M _ _ _ _ _ _ _ g hg hRic p k u hu x hx r hr hrhalf hs
  have hsmall : ((Module.finrank ℝ (Euc n) : ℝ) + 1) ^ 2 * δ < 1 := by
    rw [hdim]
    change b * δ < 1
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hb)).mp
      (show δ ≤ 1 / (2 * b) from min_le_right _ _)
    nlinarith only [h]
  have hk := hu.rank_le_finrank hsmall
  let i : Fin (n + 1) := ⟨k, by omega⟩
  have hδi : δ ≤ d i := (min_le_left _ _).trans (hj i (Finset.mem_univ i))
  have hlocal : ricciBoundedBelowOn g (riemannianBallOf g p 3)
      (-((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ)) := by
    intro y _ v
    apply le_trans _ (hRic y v)
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg g y v)
    rw [hdim]
    linarith only [mul_le_mul_of_nonneg_left hδ₁ (Nat.cast_nonneg (α := ℝ) (n - 1))]
  exact hRank i M g hg p hlocal u (hu.mono hδi) x hx r hr hrhalf
    ((hu.singularScale_mono_tolerance hδi hg hx).trans hs)

end DifferentialGeometry
