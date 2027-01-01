/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Sequences

/-! Uniform compactness for scalar Lipschitz functions and isometric realizations. -/
noncomputable section
open Set Filter Metric
open scoped Topology NNReal BoundedContinuousFunction

/-- Uniformly bounded scalar functions on a compact metric space with a common
Lipschitz constant have a uniformly convergent subsequence, with the same bounds. -/
theorem exists_tendstoUniformly_subseq_of_lipschitzWith
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {K : ℝ≥0} {B : ℝ} {f : ℕ → X → ℝ}
    (hf : ∀ n, LipschitzWith K (f n)) (hB : ∀ n x, |f n x| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : X → ℝ,
      LipschitzWith K g ∧ (∀ x, |g x| ≤ B) ∧
      TendstoUniformly (fun n => f (φ n)) g atTop := by
  let F : ℕ → X →ᵇ ℝ := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨f n, (hf n).continuous⟩
  have heq : Equicontinuous ((↑) : range F → X → ℝ) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => (K : ℝ) * r)
      (by simpa only [Pi.mul_apply, mul_zero] using!
        (continuous_const.mul continuous_id : Continuous (fun r : ℝ => (K : ℝ) * r)).tendsto 0)
    intro x y i
    obtain ⟨n, hn⟩ := i.property
    rw [← hn]
    exact (hf n).dist_le_mul x y
  have hc : IsCompact (closure (range F)) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc (range F)
      (fun h x hh => by obtain ⟨n, rfl⟩ := hh; exact abs_le.mp (hB n x)) heq
  obtain ⟨g, _, φ, hφ, hg⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  have ht : TendstoUniformly (fun n => f (φ n)) g atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg
  refine ⟨φ, hφ, g, ?_, ?_, ht⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    exact le_of_tendsto ((ht.tendsto_at x).dist (ht.tendsto_at y))
      (Filter.Eventually.of_forall fun n => (hf (φ n)).dist_le_mul x y)
  · intro x
    exact le_of_tendsto (ht.tendsto_at x).abs
      (Filter.Eventually.of_forall fun n => hB (φ n) x)

/-- Extend a bounded real Lipschitz function through an isometric embedding,
preserving both the Lipschitz constant and its absolute bound. -/
theorem Isometry.exists_lipschitz_extension_real_of_abs_le
    {X Z : Type*} [MetricSpace X] [PseudoMetricSpace Z]
    {e : X → Z} (he : Isometry e) {f : X → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, |f x| ≤ B) :
    ∃ g : Z → ℝ, LipschitzWith K g ∧ (∀ z, |g z| ≤ B) ∧ ∀ x, g (e x) = f x := by
  classical
  let F : Z → ℝ := Function.extend e f (fun _ => 0)
  have hF : LipschitzOnWith K F (range e) := by
    intro y hy z hz
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨w, rfl⟩ := hz
    simpa only [F, he.injective.extend_apply, he.edist_eq] using hf x w
  obtain ⟨g, hg, heq⟩ := hF.extend_real
  refine ⟨fun z => max (-B) (min B (g z)), (hg.const_min B).const_max (-B), ?_, ?_⟩
  · intro z
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · intro x
    have hx : g (e x) = f x :=
      (heq (mem_range_self x)).symm.trans (he.injective.extend_apply _ _ x)
    change max (-B) (min B (g (e x))) = f x
    rw [hx, min_eq_right (abs_le.mp (hb x)).2, max_eq_right (abs_le.mp (hb x)).1]

/-- Compactness of bounded scalar Lipschitz functions on varying spaces,
expressed through the same isometric embeddings into one compact ambient space. -/
theorem exists_lipschitz_limit_subseq_of_isometric_embeddings
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    {Z : Type*} [PseudoMetricSpace Z] [CompactSpace Z]
    (e : ∀ n, X n → Z) (he : ∀ n, Isometry (e n))
    (f : ∀ n, X n → ℝ) {K : ℝ≥0} (hf : ∀ n, LipschitzWith K (f n))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ n x, |f n x| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Z → ℝ,
      LipschitzWith K g ∧ (∀ z, |g z| ≤ B) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : X (φ n),
        |f (φ n) x - g (e (φ n) x)| < ε := by
  choose G hG hbG heq using fun n =>
    (he n).exists_lipschitz_extension_real_of_abs_le (hf n) hB (hb n)
  obtain ⟨φ, hφ, g, hg, hbg, ht⟩ :=
    exists_tendstoUniformly_subseq_of_lipschitzWith hG hbG
  refine ⟨φ, hφ, g, hg, hbg, fun ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp ht ε hε] with n hn
  intro x
  simpa only [Real.dist_eq, heq, abs_sub_comm] using hn (e (φ n) x)
