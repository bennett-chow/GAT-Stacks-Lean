/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalIdentityAdmission
import RicciFlow.VolumeDichotomy.ClosedPresentationPoleRows
import RicciFlow.VolumeDichotomy.ClosedOriginalPointSubsequence

/-! # Common moving poles on the full slabs and their strict interiors -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy Bamler Bamler.MetricFlow
open MeasureTheory Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy

local notation "physicalRows[" P "," σ "]" =>
  (fun o : Option ℕ => ClosedNoncollapsedLimitPresentation.originalOpenPairs P (Option.map σ o))
local notation "physicalMaps[" P "," σ "]" =>
  Correspondence.reindex (ClosedNoncollapsedLimitPresentation.originalOpenComparison P)
    (Option.map σ)


/-- A convergent family in the closed slabs admits strict-interior representatives on the
prescribed rows, eventually equal as physical spacetime points. -/
theorem ClosedNoncollapsedLimitPresentation.original_joint_representatives_on_prescribed_rows
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (z : (P.originalOpenPairs none).flow.SpaceTime) :
    ∃ X : ∀ o, (P.poleRows o).flow.SpaceTime,
    ∃ xs : ∀ i, (P.originalOpenPairs (some (σ i))).flow.SpaceTime,
      X none = P.originalOpenPoint none z ∧
      P.comparison.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) ∅ ∧
      (physicalMaps[P,σ]).PointConvergesWithin
        (fun o => (extend (P := physicalRows[P,σ]) z xs o).time)
        (fun o => (extend (P := physicalRows[P,σ]) z xs o).point) ∅ ∧
      ∀ᶠ i in atTop, P.originalOpenPoint (some (σ i)) (xs i) = X (some (σ i)) := by
  obtain ⟨X,base,hX,_⟩ := P.exists_row_point_at_same_time conc (P.originalOpenPoint none z)
  have past : ((X none).time : ℝ) < h := by rw [base]; exact z.time.2.1
  obtain ⟨u,initial,eventual,hu⟩ := P.exists_original_strict_past_admitted_points_identity X hX past
  have same : u none = z := by
    apply (Q.flow.restrictSpaceTimeEquiv inter_subset_right).injective
    exact Subtype.ext (initial.trans base)
  let xs (i : ℕ) := u (some (σ i))
  have conv : (physicalMaps[P,σ]).PointConvergesWithin
      (fun o => (extend (P := physicalRows[P,σ]) z xs o).time)
      (fun o => (extend (P := physicalRows[P,σ]) z xs o).point) ∅ := by
    have family : extend (P := physicalRows[P,σ]) z xs =
        fun (o : Option ℕ) => u (o.map σ) := by
      funext o
      cases o with
      | none => exact same.symm
      | some i => rfl
    rw [family]
    exact hu.comp_strictMono hσ
  exact ⟨X,xs,base,hX,conv,hσ.tendsto_atTop.eventually eventual⟩

end RicciFlow.VolumeDichotomy
