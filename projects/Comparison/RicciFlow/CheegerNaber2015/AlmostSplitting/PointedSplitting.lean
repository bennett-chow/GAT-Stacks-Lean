/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.ProductSplitting
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.Pointed

/-!
# Harmonic coordinates on manifolds converging to a metric product

This supplies the initial splitting maps in the argument for Theorem 5.2
of Cheeger–Naber. The convergence hypothesis uses the Riemannian distances
of the original metrics and allows an arbitrary singular transverse space.
-/

noncomputable section

open Manifold Set Metric WithLp Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.BonnetMyers

universe u v
local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Eucl" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

/-- On every fixed positive radius, convergence to a product and Ricci
lower bounds tending to zero produce centered harmonic splitting maps on
all sufficiently late original manifolds. -/
theorem eventually_splitting_of_tendstoPointedGromovHausdorff_product
    {n k : ℕ} (hn : 2 ≤ n) (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (Eucl n) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (Eucl n) (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (Eucl n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {Y : Type v} [PseudoMetricSpace Y] (y₀ : Y)
    {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ) * κ i)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ =>
      Manifold.metrizableSpace (Eucl n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p (toLp 2 ((0 : Euc k), y₀)) →
    ∀ {r ε : ℝ}, 0 < r → 0 < ε → ∀ᶠ i in atTop,
      ∃ u : Fin k → M i → ℝ, (∀ j, u j (p i) = 0) ∧
        IsComponentSplittingOnBall (g i) u (p i) r ε := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ =>
    Manifold.metrizableSpace (Eucl n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim r ε hr hε
  obtain ⟨d, hd, _, _, hsplit⟩ :=
    exists_splitting_of_based_product_approximation.{u} n hn hr hε
  filter_upwards [hlim d⁻¹ (inv_pos.mpr hd) d hd, hκ.eventually_lt_const hd] with i hi hκi
  obtain ⟨F, hp, hdist, hdense⟩ := hi
  have hcurv : RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ) * d) := by
    intro x v
    apply le_trans _ (hRic i x v)
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg (g i) x v)
    exact mul_le_mul_of_nonpos_left hκi.le (neg_nonpos.mpr (Nat.cast_nonneg _))
  obtain ⟨u, hu, hs, _⟩ := hsplit (M i) (g i) (hg i) (p i) hcurv y₀ F
    (fun x hx => by exact (congrArg F (Subtype.ext hx)).trans hp) hdist hdense
  exact ⟨u, hu, hs⟩

/-- A strict subsequence realizes any prescribed positive sequence of radii and
accuracies, including the vanishing tolerances on the two-balls in (5.4). -/
theorem exists_subseq_splitting_of_tendstoPointedGromovHausdorff_product
    {n k : ℕ} (hn : 2 ≤ n) (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (Eucl n) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (Eucl n) (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (Eucl n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {Y : Type v} [PseudoMetricSpace Y] (y₀ : Y)
    {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ) * κ i)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ =>
      Manifold.metrizableSpace (Eucl n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p (toLp 2 ((0 : Euc k), y₀)) →
    ∀ (r ε : ℕ → ℝ), (∀ j, 0 < r j) → (∀ j, 0 < ε j) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : ∀ j, Fin k → M (φ j) → ℝ,
        ∀ j, (∀ a, u j a (p (φ j)) = 0) ∧
          IsComponentSplittingOnBall (g (φ j)) (u j) (p (φ j)) (r j) (ε j) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ =>
    Manifold.metrizableSpace (Eucl n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim r ε hr hε
  have hs (j : ℕ) := eventually_splitting_of_tendstoPointedGromovHausdorff_product hn M g hg p y₀
    hκ hRic hlim (hr j) (hε j)
  choose N hN using fun j => eventually_atTop.1 (hs j)
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun j a => max (a + 1) (N (j + 1)))
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun j =>
    (Nat.lt_succ_self (φ j)).trans_le (le_max_left _ _)
  have hφN (j : ℕ) : N j ≤ φ j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  choose u hu using fun j => hN j (φ j) (hφN j)
  exact ⟨φ, hφ, u, hu⟩

end DifferentialGeometry
