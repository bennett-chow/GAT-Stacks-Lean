/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenClosing
import RicciFlow.Bamler.Structure.ConeLimitHessianCone

/-! # Faithfulness of the dimension-`n` cone-limit children at `n = 4`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`. Each
dimension-`n` child of `ConeLimitGenEngine`, `ConeLimitGenAlmostCone` and
`ConeLimitGenHessianCone`, at `n = 4`, follows from the four-dimensional child of
`ConeLimitEngineChildren`, `ConeLimitAlmostCone` and `ConeLimitHessianCone` with the same
name (`…Gen_four`). So the dimension-`n` children are no stronger than the four-dimensional
ones there. The conversions are the structure maps `SplitStaticLimitGen.toFour`,
`SplitStaticLimit.toGen`, `SplitConeLimit.toGen` of `ConeLimitEngineConeGen`, and
`HessianConeChartGen.toFour` here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Conversions
variable {k m : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

theorem SplitStaticLimitGen.toFour_toGen (L : SplitStaticLimitGen 4 k X y t) :
    L.toFour.toGen = L := by
  cases L; rfl

theorem SplitStaticLimitGen.gaussianMeasure_toFour (L : SplitStaticLimitGen 4 k X y t) :
    L.toFour.gaussianMeasure = L.gaussianMeasure := by
  simp only [SplitStaticLimit.gaussianMeasure, SplitStaticLimitGen.gaussianMeasure,
    heatNormalizationGen_four]
  rfl

theorem SplitStaticLimitGen.isRowMaximal_toFour (L : SplitStaticLimitGen 4 k X y t) :
    L.toFour.IsRowMaximal ↔ L.IsRowMaximal := by
  unfold SplitStaticLimit.IsRowMaximal SplitStaticLimitGen.IsRowMaximal
  rw [L.gaussianMeasure_toFour]
  rfl

theorem SplitStaticLimit.isRowMaximal_toGen (L : SplitStaticLimit k X y t) :
    L.toGen.IsRowMaximal ↔ L.IsRowMaximal := by
  have h := L.toGen.isRowMaximal_toFour
  exact h.symm

/-- A dimension-four general cone chart layer over `L` is a cone chart layer over
`L.toFour`. -/
def HessianConeChartGen.toFour {L : SplitStaticLimitGen 4 k X y t}
    (P : HessianConeChartGen.{u} 4 k m L) : HessianConeChart.{u} k m L.toFour where
  __ := P

/-- A cone chart layer over `L.toFour` is a dimension-four general cone chart layer over
`L`. -/
def HessianConeChart.toGen {L : SplitStaticLimitGen 4 k X y t}
    (P : HessianConeChart.{u} k m L.toFour) : HessianConeChartGen.{u} 4 k m L where
  __ := P

end Conversions

/-! ## The adapters -/

theorem splitConeLimitOfPairLimitGen_four {k m Δ : ℕ}
    (h : SplitConeLimitOfPairLimitStatement.{u} E k m Δ) :
    SplitConeLimitOfPairLimitStatementGen.{u} E 4 k m Δ := by
  intro hdim hmk hkΔ _ hWA A X δ y hrows htime hself hpair t hage
  exact (h hdim (by omega) hkΔ hWA A X δ y hrows htime hself hpair t hage).map
    SplitConeLimit.toGen

theorem rowMaximalStaticSliceGen_four {k Δ : ℕ}
    (h : RowMaximalStaticSliceStatement.{u} E k Δ) :
    RowMaximalStaticSliceStatementGen.{u} E 4 k Δ := by
  intro hdim _ _ hWA A X δ y hrows htime hself hpair t hage
  obtain ⟨L, hL⟩ := h hdim hWA A X δ y hrows htime hself hpair t hage
  exact ⟨L.toGen, L.isRowMaximal_toGen.2 hL⟩

theorem radialIdentitiesGen_four {k : ℕ} (h : RadialIdentitiesStatement.{u} E k) :
    RadialIdentitiesStatementGen.{u} E 4 k := by
  intro hdim _ A X δ y hrows hself t hage L
  exact h hdim A X δ y hrows hself t hage L.toFour

theorem rowProperShellsGen_four {k Δ : ℕ} (h : RowProperShellsStatement.{u} E k Δ) :
    RowProperShellsStatementGen.{u} E 4 k Δ := by
  intro hdim hkΔ hk hWA A X δ y hrows htime hself t hage L hL hR
  exact h hdim hkΔ (by omega) hWA A X δ y hrows htime hself t hage L.toFour
    (L.isRowMaximal_toFour.2 hL) hR

theorem hessianConeStructureGen_four {k m : ℕ}
    (h : HessianConeStructureStatement.{u} E k m) :
    HessianConeStructureStatementGen.{u} E 4 k m := by
  intro hdim hmk _ A X δ y hrows t hage L hR hS
  obtain ⟨C, hC⟩ := h hdim (by omega) A X δ y hrows t hage L.toFour hR hS
  refine ⟨C.toGen, ?_⟩
  calc C.toGen.toSplitStaticLimitGen = C.toSplitStaticLimit.toGen := rfl
    _ = L.toFour.toGen := by rw [hC]
    _ = L := L.toFour_toGen

theorem hessianConeChartGen_four {k m : ℕ} (h : HessianConeChartStatement.{u} E k m) :
    HessianConeChartStatementGen.{u} E 4 k m := by
  intro hdim hmk A X δ y hrows t hage L hR hS
  exact (h hdim (by omega) A X δ y hrows t hage L.toFour hR hS).map HessianConeChart.toGen

theorem coneLinkEinsteinGen_four {k m : ℕ} (h : ConeLinkEinsteinStatement.{u} E k m) :
    ConeLinkEinsteinStatementGen.{u} E 4 k m := by
  intro _ hmk hm X y t L P x
  exact h (by omega) hm X y t L.toFour P.toFour x

theorem coneMeasureGen_four {k m : ℕ} (h : ConeMeasureStatement.{u} E k m) :
    ConeMeasureStatementGen.{u} E 4 k m := by
  intro _ hmk X y t L P
  have := h (by omega) X y t L.toFour P.toFour
  simp only [heatNormalizationGen_four, splitConeDensityGen_four]
  exact this

theorem coneLinkOrientationGen_four {k m : ℕ} (h : ConeLinkOrientationStatement.{u} E k m) :
    ConeLinkOrientationStatementGen.{u} E 4 k m := by
  intro _ hmk X y t L P hor
  exact h (by omega) X y t L.toFour P.toFour hor

/-- **The `(2, 1, 2)` instance at `n = 4` from the four-dimensional children**: the
dimension-`n` closing theorem at `n = 4`, fed by the adapters, gives
`SplitConeLimitStatement E 2 1 2`. -/
theorem splitConeLimitStatement_two_one_two_of_fourChildren
    (hmax : RowMaximalStaticSliceStatement.{u} E 2 2)
    (hrad : RadialIdentitiesStatement.{u} E 2)
    (hshell : RowProperShellsStatement.{u} E 2 2)
    (hcone : HessianConeStructureStatement.{u} E 2 1) :
    SplitConeLimitStatement.{u} E 2 1 2 :=
  splitConeLimitStatement_of_gen_four
    (splitConeLimitStatementGen_two_of_rowChildren (n := 4) (rowMaximalStaticSliceGen_four hmax)
      (radialIdentitiesGen_four hrad) (rowProperShellsGen_four hshell)
      (hessianConeStructureGen_four hcone) rfl)

/-- **The `(1, 2, 3)` instance at `n = 4` from the four-dimensional children.** -/
theorem splitConeLimitStatement_one_two_three_of_fourChildren
    (hmax : RowMaximalStaticSliceStatement.{u} E 1 3)
    (hrad : RadialIdentitiesStatement.{u} E 1)
    (hshell : RowProperShellsStatement.{u} E 1 3)
    (hcone : HessianConeStructureStatement.{u} E 1 2) :
    SplitConeLimitStatement.{u} E 1 2 3 :=
  splitConeLimitStatement_of_gen_four
    (splitConeLimitStatementGen_three_of_rowChildren (n := 4)
      (rowMaximalStaticSliceGen_four hmax) (radialIdentitiesGen_four hrad)
      (rowProperShellsGen_four hshell) (hessianConeStructureGen_four hcone) rfl)

end RicciFlow.Bamler.Structure
