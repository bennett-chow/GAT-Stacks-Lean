/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedPhysicalSlicesOnBothTangentComparisons

/-! # The selected tangent on an arbitrary further sequence of its represented rows -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- Reindexing the outer dominated family preserves its actual limiting pair and
the comparison embeddings. The new input sequence already consists of the chosen
representatives, so the outer extraction may be taken to be the identity. -/
theorem ClosedTangentSourceLimit.exists_on_represented_rows
    (T : ClosedTangentSourceLimit (E := E) (N := N) F L) (κ : ℕ → ℕ) (mono : StrictMono κ) :
    ∃ U : ClosedTangentSourceLimit (E := E) (N := N) (fun n => F (T.seq (κ n))) L,
      U.seq = id ∧ U.limit = T.limit ∧ HEq U.comparison (T.comparison.reindex (Option.map κ)) := by
  let orig o := varyingFamily (fun n => F (T.seq n)) T.limit (Option.map κ o)
  let J (o : Option ℕ) := o.elim (Iic (0 : ℝ)) (fun _ => Iic 0)
  let K (o : Option ℕ) : MetricFlowPair.{u} (J o) :=
    equalAmbientPair (orig o) (by cases o <;> rfl)
  let C := T.comparison.reindex (Option.map κ)
  have cv : ConvergesWithinOnCompacts K C ∅ := convergesWithinOnCompacts_equalAmbient orig C
    (fun o => by cases o <;> rfl) (T.converges.comp_strictMono mono)
  let rows := varyingFamily (fun n => F (T.seq (κ n))) T.limit
  have transport (S : ∀ o : Option ℕ, MetricFlowPair.{u} (J o)) (same : K = S) :
      ∃ D : Correspondence.{u,u} (fun o => (S o).flow) (Iic 0), HEq D C ∧
        (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, SeparableSpace (D.Space t)) ∧
          ConvergesWithinOnCompacts S D ∅ := by
    subst S
    exact ⟨C,HEq.rfl,T.complete,T.separable,cv⟩
  obtain ⟨D,maps,complete,sep,conv⟩ := transport rows (by funext o; cases o <;> rfl)
  let U : ClosedTangentSourceLimit (E := E) (N := N) (fun n => F (T.seq (κ n))) L :=
    { seq := id, strict := strictMono_id, limit := T.limit, all_times := T.all_times,
      future_continuous := T.future_continuous, bounds := T.bounds, pole := T.pole,
      presentation := T.presentation, comparison := D, complete := complete, separable := sep,
      converges := conv }
  exact ⟨U,rfl,rfl,maps⟩

end RicciFlow.VolumeDichotomy
