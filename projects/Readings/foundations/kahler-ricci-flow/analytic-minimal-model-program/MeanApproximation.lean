/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MeanMixture
import RicciFlow.Analysis.Elliptic.RichbergLimit

/-! # Approximating weak potentials on the full model

First spend a small part of the error by mixing with a fixed strict
reference. Smooth only on the regular locus while keeping the values
of the mixture on the deleted set. The mixture itself varies with the
desired accuracy.
-/

open Set Filter
open scoped Topology

namespace Real

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [T2Space Y]
  [OpensMeasurableSpace Y] {I : Type*} {D : I → LeviMean Y} {U : Set Y}
  {core K O : ℕ → Set Y} {S : Y → (Y → ℝ) → Prop} {f a : Y → ℝ}

/-- At a fixed scale, one obtains a continuous approximation which
equals the mixture on the complement, with explicit uniform cost. -/
theorem HasRichbergCover.mix (cover : HasRichbergCover U (HasStrictMeans D) S core K O)
    (hs : IsMaxStableGerm S) (cf : Continuous f) (ca : Continuous a)
    (weak : ∀ y ∈ U, HasMeanBoundAt D 0 y f) (ref : ∀ y ∈ U, HasStrictMeans D y a)
    {M : ℝ} (bound : ∀ y, |a y - f y| ≤ M) {t : ℝ} (ht : 0 < t) (one : t ≤ 1) :
    ∃ b : Y → ℝ, Continuous b ∧ EqOn b (fun y => (1 - t) * f y + t * a y) Uᶜ ∧
      (∀ y, |b y - f y| ≤ t + t * M) ∧ ∀ y ∈ U, HasStrictMeans D y b ∧ S y b := by
  have cont : Continuous (fun y => (1 - t) * f y + t * a y) :=
    (continuous_const.mul cf).add (continuous_const.mul ca)
  obtain ⟨b, cb, eq, close, smooth⟩ :=
    cover.approximate (isMaxStableGerm_strictMeans D) hs cont
      (fun y hy => (weak y hy).mix_strict (ref y hy) ht one) ht
  exact ⟨b, cb, eq, fun y =>
    abs_sub_of_approximate_mixture ht.le (bound y) (close y).1 (close y).2, smooth⟩

/-- On a compact model every continuous weak potential admits uniform
approximation once local replacements and a strict reference are given. -/
theorem HasRichbergCover.dense [CompactSpace Y]
    (cover : HasRichbergCover U (HasStrictMeans D) S core K O)
    (hs : IsMaxStableGerm S) (cf : Continuous f) (ca : Continuous a)
    (weak : ∀ y ∈ U, HasMeanBoundAt D 0 y f) (ref : ∀ y ∈ U, HasStrictMeans D y a) :
    ∃ b : ℕ → Y → ℝ, TendstoUniformly b f atTop ∧
      ∀ j, Continuous (b j) ∧ ∀ y ∈ U, HasStrictMeans D y (b j) ∧ S y (b j) := by
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image (ca.sub cf).abs.continuousOn
  have bound (y : Y) : |a y - f y| ≤ M := hM ⟨y, mem_univ y, rfl⟩
  let t : ℕ → ℝ := fun j => 1 / (j + 1 : ℝ)
  have pos (j : ℕ) : 0 < t j := by unfold t; positivity
  have one (j : ℕ) : t j ≤ 1 := by
    unfold t
    exact div_le_self zero_le_one (by simp)
  choose b h using fun j => cover.mix hs cf ca weak ref bound (pos j) (one j)
  refine ⟨b, ?_, fun j => ⟨(h j).1, (h j).2.2.2⟩⟩
  have lim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have cost : Tendsto (fun j => t j + t j * M) atTop (𝓝 0) := by
    simpa using lim.add (lim.mul_const M)
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  filter_upwards [cost.eventually (gt_mem_nhds he)] with j hj y
  rw [dist_comm, Real.dist_eq]
  exact ((h j).2.2.1 y).trans_lt hj

end Real
