/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.RecenteredComponentSplitting
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Topology.NearMaximalRadius
import Mathlib.LinearAlgebra.Matrix.Block

/-! Actual failed triangular normalizations and near-maximal failing radii. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Actual positive radii in the original half-ball range, above a prescribed
threshold, where no positive lower-triangular coordinate change gives the
explicit component-gradient splitting data. -/
def componentSplittingFailureRadii
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    (x : M) (s ε : ℝ) : Set ℝ :=
  {r | 0 < r ∧ r ≤ 1 / 2 ∧ s ≤ r ∧
    ¬∃ A : Matrix (Fin k) (Fin k) ℝ, A.IsLowerTriangular ∧
      (∀ a, 0 < A a a) ∧ IsComponentSplittingOnBall g
        (fun a y => ∑ b, A a b * u b y) x r ε}

/-- For actual original splitting maps with errors tending to zero, actual
failed triangular normalizations retreat to radius zero. Any nonempty failure
sets therefore admit positive failing radii tending to zero such that every
admissible radius at least twice as large admits a positive lower-triangular
normalization. The threshold is arbitrary; no supremum attainment is needed. -/
theorem exists_tendsto_zero_componentSplitting_failure_radii
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 0 < Module.finrank ℝ E)
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 3)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {k : ℕ} (u : ∀ i, Fin k → M i → ℝ)
    (δ : ℕ → ℝ) (hδzero : Tendsto δ atTop (𝓝 0))
    (hu : ∀ i, IsComponentSplittingOnBall (g i) (u i) (o i) 2 (δ i))
    (x : ∀ i, M i) (hx : ∀ i, x i ∈ riemannianBallOf (g i) (o i) 1)
    (s : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hfail : ∀ i, (componentSplittingFailureRadii (g i) (u i) (x i) (s i) ε).Nonempty) :
    ∃ r : ℕ → ℝ,
      (∀ i, 0 < r i ∧ r i ∈ componentSplittingFailureRadii (g i) (u i) (x i) (s i) ε) ∧
      Tendsto r atTop (𝓝 0) ∧
      ∀ i t, 2 * r i ≤ t → t ≤ 1 / 2 → s i ≤ t →
        ∃ A : Matrix (Fin k) (Fin k) ℝ, A.IsLowerTriangular ∧
          (∀ a, 0 < A a a) ∧ IsComponentSplittingOnBall (g i)
            (fun a y => ∑ b, A a b * u i b y) (x i) t ε := by
  classical
  let S (i : ℕ) := componentSplittingFailureRadii (g i) (u i) (x i) (s i) ε
  have hbound (i : ℕ) : BddAbove (S i) := ⟨1 / 2, fun _ ht => ht.2.1⟩
  have hpos (i : ℕ) : S i ⊆ Ioi 0 := fun _ ht => ht.1
  have hsmall : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, S i ⊆ Iio η := by
    intro η hη
    let ρ := min η (1 / 2)
    have hρ : 0 < ρ := lt_min hη (by norm_num)
    obtain ⟨τ, hτ, _, htransfer⟩ :=
      exists_pos_recentered_componentSplitting_tolerance (I := I) hn
        hρ (min_le_right _ _) hε
    filter_upwards [hδzero.eventually_lt_const hτ] with i hi
    intro t ht
    by_contra hnot
    have hηt : η ≤ t := le_of_not_gt hnot
    have hsplit := htransfer (M i) (g i) (hg i) (o i) (hRic i) (u i)
      ((hu i).mono hi.le) (x i) (hx i) t ((min_le_left _ _).trans hηt) ht.2.1
    apply ht.2.2.2
    refine ⟨1, Matrix.blockTriangular_one, ?_, ?_⟩
    · intro a
      simp
    · simpa only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true] using hsplit
  obtain ⟨r, hr, hrzero, hexclude⟩ :=
    Set.exists_tendsto_zero_mem_with_doubled_exclusion S hfail hbound hpos hsmall
  refine ⟨r, hr, hrzero, ?_⟩
  intro i t hrt hthalf hst
  by_contra hbad
  exact hexclude i t hrt ⟨by linarith [(hr i).1], hthalf, hst, hbad⟩
end DifferentialGeometry
