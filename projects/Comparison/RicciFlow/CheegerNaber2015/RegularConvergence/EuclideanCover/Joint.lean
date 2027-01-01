/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.EuclideanCover.Alignment

/-! Common subsequences and cross-chart distances for a finite Euclidean observation ball. -/
noncomputable section
open Manifold Metric Filter Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Tensor0SBundle
universe u
local notation:max "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {n : ℕ} {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
variable {J : Type*} (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (p : ∀ i, M i)
  (c : J → ∀ i, M i) (φ : J → ∀ i, OpenPartialHomeomorph (Euc n) (M i)) {r : ℝ}
  (hr : 0 < r) (hr₁ : r ≤ 1) (h : ∀ j i, IsEllipticChart (g i) (1 / 2) 2 (c j i) r (φ j i))
  (hc : ∀ j i, (riemannianEDistOf (g i) (c j i) (p i)).toReal ≤ 3 / 2) (W : TwoBallComparisons g p)

include hr hr₁ h hc in
theorem exists_joint_alignedTwoBallCharts [Finite J] [NeZero (Module.finrank ℝ (Euc n))]
    {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0))
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ η i) :
    ∃ (σ : ℕ → ℕ) (e : J → OpenPartialHomeomorph (Euc n) (Euc n)), StrictMono σ ∧
      ∀ j, IsAlignedTwoBallChart (fun i => g (σ i)) (fun i => φ j (σ i))
        (fun i => W.map (σ i)) r (e j) := by
  classical
  let := Fintype.ofFinite J
  let P (j : J) (σ : ℕ → ℕ) := ∃ e : OpenPartialHomeomorph (Euc n) (Euc n),
    IsAlignedTwoBallChart (fun i => g (σ i)) (fun i => φ j (σ i)) (fun i => W.map (σ i)) r e
  have finiteStep (s : Finset J) : ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j ∈ s, P j σ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | insert j s _ ih =>
      obtain ⟨σ, hσ, H⟩ := ih
      obtain ⟨τ, e, hτ, he⟩ := exists_alignedTwoBallChart (fun i => g (σ i)) (fun i => p (σ i))
        (fun i => c j (σ i)) (fun i => φ j (σ i)) hr hr₁ (fun i => h j (σ i))
        (fun i => hc j (σ i)) (hη.comp hσ.tendsto_atTop) (fun i => hRic (σ i)) (W.reindex σ hσ)
      refine ⟨σ ∘ τ, hσ.comp hτ, fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact ⟨e, he⟩
      · obtain ⟨e', he'⟩ := H k hk
        exact ⟨e', he'.reindex hτ⟩
  obtain ⟨σ, hσ, H⟩ := finiteStep Finset.univ
  choose e he using fun j => H j (Finset.mem_univ j)
  exact ⟨σ, e, hσ, he⟩

include hr hr₁ h hc in
theorem TwoBallComparisons.cross_of_aligned
    (e : J → OpenPartialHomeomorph (Euc n) (Euc n))
    (A : ∀ j, IsAlignedTwoBallChart g (φ j) W.map r (e j)) :
    ∀ j k, ∀ ε > 0, ∀ᶠ i in atTop,
      ∀ x ∈ closedBall (0 : Euc n) (r / 128), ∀ z ∈ closedBall (0 : Euc n) (r / 128),
        |(riemannianEDistOf (g i) (φ j i x) (φ k i z)).toReal - dist (e j x) (e k z)| < ε := by
  have obs (j : J) (i : ℕ) (x : Euc n) (hx : x ∈ closedBall (0 : Euc n) (r / 128)) :=
    ((h j i).disk_in_twoBall hr₁ (hc j i)
      (closedBall_subset_closedBall (by linarith : r / 128 ≤ r / 32) hx)).le
  intro j k ε hε
  have hd : 0 < ε / 4 := by positivity
  filter_upwards [(A j).uniform _ hd, (A k).uniform _ hd,
    W.error_zero.eventually_lt_const hd] with i ha hb hi x hx z hz
  have hdis := dist_dist_dist_le (e j x) (e k z) (W.map i (φ j i x)) (W.map i (φ k i z))
  rw [Real.dist_eq] at hdis
  obtain ⟨h1, h2⟩ := abs_le.mp (W.distortion i _ (obs j i x hx) _ (obs k i z hz))
  obtain ⟨h3, h4⟩ := abs_le.mp hdis
  rw [abs_lt]
  constructor <;> linarith [ha x hx, hb z hz]

end DifferentialGeometry.HarmonicRadius
