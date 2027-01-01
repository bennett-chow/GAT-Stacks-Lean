/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TangentFlowConvergence
import RicciFlow.Bamler.MetricFlow.PairEnlargeAmbient

/-! # Enlarging the window of two restricted pairs by a small time set

Bamler II, arXiv:2003.07708v2, `synthflow31-arxiv-2.tex`, the definition of `d_𝔽` (journal
Definition 5.7): the exceptional time set `E` of a comparison has `|E| ≤ r²`, and nothing is
required at the exceptional times. So an actual comparison of two pairs restricted to a window
`W₀` is a comparison of the pairs restricted to a larger window `W ⊇ W₀`, with the new times
`W \ W₀` exceptional: if `|W \ W₀| ≤ δ²`, the radius grows from `r` to `r + δ`
(`fDistance_restrict_le_add_of_subset`). This is the converse direction to
`fDistance_restrict_le_of_subset`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
universe u v
noncomputable section

open Bamler Bamler.MetricFlowPair Bamler.MetricFlow

namespace RicciFlow.Bamler.Structure

variable {I₁ I₂ W₀ W : Set ℝ} {P : MetricFlowPair.{u} I₁} {Q : MetricFlowPair.{u} I₂}

/-- A binary correspondence of the restrictions of two pairs to `W₀ ⊆ W`, read as a
correspondence of the restrictions to `W` over the ambient time set `W₀`. All embeddings are
unchanged. -/
def box27RowCloseWidenBinary (hW₀ : W₀ ⊆ W) (h₁ : W ⊆ I₁) (h₂ : W ⊆ I₂)
    (C : BinaryCorrespondence.{u, v} (P.restrict (hW₀.trans h₁)) (Q.restrict (hW₀.trans h₂))) :
    MetricFlow.Correspondence.{u, v}
      (fun b => (binaryFamily (P.restrict h₁) (Q.restrict h₂) b).flow) W₀ where
  Space := C.Space
  metric := C.metric
  times := C.times
  subset_domain b := by
    cases b <;> exact fun t ht => ⟨hW₀ (C.subset_domain _ ht).1, (C.subset_domain _ ht).2⟩
  subset_ambient := C.subset_ambient
  embedding b := by
    cases b <;> exact fun t x => C.embedding _ t x
  isometry_embedding b := by
    cases b <;> exact fun t => C.isometry_embedding _ t

/-- An actual comparison of the restrictions to `W₀`, read in the widened correspondence. -/
def box27RowCloseWidenBinaryComparison (hW₀ : W₀ ⊆ W) (h₁ : W ⊆ I₁) (h₂ : W ⊆ I₂)
    {C : BinaryCorrespondence.{u, v} (P.restrict (hW₀.trans h₁)) (Q.restrict (hW₀.trans h₂))}
    {J : Set ℝ} {r : ℝ}
    (B : C.AdmissibleComparison false true (P.restrict (hW₀.trans h₁)).conjugate
      (Q.restrict (hW₀.trans h₂)).conjugate J r) :
    (box27RowCloseWidenBinary hW₀ h₁ h₂ C).AdmissibleComparison false true
      (P.restrict h₁).conjugate (Q.restrict h₂).conjugate J r where
  positive := B.positive
  exceptional := B.exceptional
  measurable_exceptional := B.measurable_exceptional
  exceptional_subset := B.exceptional_subset
  retained := B.retained
  defined := B.defined
  coupling := B.coupling
  isCoupling := B.isCoupling
  volume_le := B.volume_le
  kernel_cost_le := B.kernel_cost_le

/-- **Enlarging the window by a small time set** (journal Definition 5.7). If `W₀ ⊆ W` and
`|W \ W₀| ≤ δ²`, the intrinsic distance of the restrictions of two pairs to `W` is at most that of
their restrictions to `W₀` plus `δ`. -/
theorem fDistance_restrict_le_add_of_subset (P : MetricFlowPair.{u} I₁)
    (Q : MetricFlowPair.{u} I₂) (hW₀ : W₀ ⊆ W) (h₁ : W ⊆ I₁) (h₂ : W ⊆ I₂)
    (hmeas : NullMeasurableSet (W \ W₀) volume) {δ : ℝ} (hδ : 0 ≤ δ)
    (hvol : volume (W \ W₀) ≤ ENNReal.ofReal (δ ^ 2)) :
    fDistance (P.restrict h₁) (Q.restrict h₂) ∅ ≤
      fDistance (P.restrict (hW₀.trans h₁)) (Q.restrict (hW₀.trans h₂)) ∅ + ENNReal.ofReal δ := by
  rw [← tsub_le_iff_right]
  refine le_fDistance _ _ _ fun C _ => MetricFlow.Correspondence.le_fDistanceWithin fun r B => ?_
  rw [tsub_le_iff_right]
  have B₁ := box27RowCloseWidenBinaryComparison hW₀ h₁ h₂ B
  obtain ⟨E, -, hE⟩ := (box27RowCloseWidenBinary hW₀ h₁ h₂ C).exists_exact_ambient_time_extension
    hW₀
  rw [← hE] at B₁
  have hr : 0 ≤ r := B.positive.le
  have hvol' : volume (W \ W₀) + volume B₁.exceptional ≤ ENNReal.ofReal ((r + δ) ^ 2) := by
    calc volume (W \ W₀) + volume B₁.exceptional
        ≤ ENNReal.ofReal (δ ^ 2) + ENNReal.ofReal (r ^ 2) := add_le_add hvol B₁.volume_le
      _ = ENNReal.ofReal (δ ^ 2 + r ^ 2) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal ((r + δ) ^ 2) := ENNReal.ofReal_le_ofReal (by nlinarith)
  have B₂ := B₁.enlargeAmbientTime hW₀ hmeas (le_add_of_nonneg_right hδ) hvol'
  calc fDistance (P.restrict h₁) (Q.restrict h₂) ∅ ≤ ENNReal.ofReal (r + δ) :=
        fDistance_le_of_comparison _ _ _ E B₂
    _ = ENNReal.ofReal r + ENNReal.ofReal δ := ENNReal.ofReal_add hr hδ

end RicciFlow.Bamler.Structure
