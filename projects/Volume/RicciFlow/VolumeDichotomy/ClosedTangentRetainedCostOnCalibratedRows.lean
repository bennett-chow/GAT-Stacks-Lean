/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentCommonTimeForInnerAndOuterMeasures
import RicciFlow.VolumeDichotomy.ClosedTangentSourceRowsOnPrescribedComparisons

/-! # Original closed rows retaining measure convergence, entropy and the comparison tests -/
noncomputable section
open Set Filter Function MeasureTheory MeasureTheory.ProbabilityMeasure DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy

namespace RetainedSliceProbabilityRows
variable {I : Option ℕ → Set ℝ} {A : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A} {t : ℝ}

/-- The actual comparison cost of the two distinguished slice probabilities. -/
def cost (B : RetainedSliceProbabilityRows P C t) (i : ℕ) : ℝ≥0∞ :=
  let mass (o : Option ℕ) := (P (o.map B.row)).conjugate.probability
    ⟨t, C.subset_domain (o.map B.row) (B.live o)⟩
  wassersteinOnePrimal ((mass (some i)).map (C.embedding (some (B.row i)) ⟨t, B.live (some i)⟩))
    ((mass none).map (C.embedding none ⟨t, B.live none⟩))

/-- The costs tend to zero along the original embeddings. -/
theorem cost_tendsto (B : RetainedSliceProbabilityRows P C t) : Tendsto B.cost atTop (𝓝 0) :=
  B.probability
end RetainedSliceProbabilityRows

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- On the entropy-calibrated diagonal the original closed row approaches its scale's
distinguished measure at the common retained time. Additional prescribed chart
extractions and their compact tests can be chosen after the retained time. -/
theorem ClosedTangentSourceLimit.exists_calibrated_rows_with_vanishing_inner_cost
    (T : ClosedTangentSourceLimit (E := E) (N := N) F L)
    (P : ∀ k, ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L (F k))
    (index : ℕ → ℕ → ℕ) (strict : ∀ k, StrictMono (index k))
    {t : ℝ} (B : ∀ k, RetainedSliceProbabilityRows (P k).poleRows (P k).comparison t)
    (σ : ℕ → ℕ → ℕ) (mono : ∀ k, StrictMono (σ k))
    (ε anchor : ℕ → ℝ) (W : ℝ) (pos : ∀ k, 0 < ε k) (vanish : Tendsto ε atTop (𝓝 0))
    (limit : Tendsto anchor atTop (𝓝 W))
    (similar : ∀ k, ∀ᶠ i in atTop, (P k).rowAlmostSelfsimilar i 0 ((P k).pole i) (ε k) 1)
    (nash : ∀ k, Tendsto (P k).unitNashAnchor atTop (𝓝 (anchor k)))
    (test : ℕ → ℕ → ℕ → Prop) (late : ∀ k m, m ≤ k → ∀ᶠ i in atTop, test m k i) :
    let row k := (B k).row ∘ σ k
    let R k := (P k).subsequence (row k) ((B k).strict.comp (mono k)).tendsto_atTop
    ∃ D : ClosedTangentSourceRows F R,
      let Y := T.withRows D
      Y.limit = T.limit ∧ Y.comparison = T.comparison ∧ Y.seq = T.seq ∧
      StrictMono (fun n => index (T.seq n) (row (T.seq n) (D.inner (T.seq n)))) ∧
      (∀ n, Y.presentation.rowAlmostSelfsimilar n 0 (Y.presentation.pole n) (ε (T.seq n)) 1) ∧
      Tendsto Y.presentation.unitNashAnchor atTop (𝓝 W) ∧
      (∀ n m, m ≤ T.seq n → test m (T.seq n) (D.inner (T.seq n))) ∧
      Tendsto (fun n => (B (T.seq n)).cost (σ (T.seq n) (D.inner (T.seq n)))) atTop (𝓝 0) := by
  intro row R
  have rising k : StrictMono (row k) := (B k).strict.comp (mono k)
  let combined m k i := test m k i ∧ (B k).cost (σ k i) < ENNReal.ofReal (ε k)
  have good k m (hm : m ≤ k) : ∀ᶠ i in atTop, combined m k i :=
    (late k m hm).and (((B k).cost_tendsto.comp (mono k).tendsto_atTop).eventually_lt_const
      (ENNReal.ofReal_pos.mpr (pos k)))
  obtain ⟨D, target, maps, seq, indices, ss, entropy, tested⟩ :=
    T.exists_calibrated_rows_with_prescribed_tests R (fun k => index k ∘ row k)
      (fun k => (strict k).comp (rising k)) ε anchor W pos vanish limit
      (fun k => (rising k).tendsto_atTop.eventually (similar k))
      (fun k => (nash k).comp (rising k).tendsto_atTop) combined good
  refine ⟨D, target, maps, seq, indices, ss, entropy, fun n m hm => (tested n m hm).1, ?_⟩
  have upper := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (vanish.comp T.strict.tendsto_atTop)
  rw [ENNReal.ofReal_zero] at upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper (fun _ => bot_le)
    (fun n => (tested n 0 (Nat.zero_le _)).2.le)

end RicciFlow.VolumeDichotomy
