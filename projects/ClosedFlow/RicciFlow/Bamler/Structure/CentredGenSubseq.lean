/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HLimGenVocabulary

/-! # Subsequences of the dimension-`n` chart predicates

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7101–7147). The two subsequence lemmas `CentredChartsRegularGen.subseq` and
`FlatWindowConvergesGen.subseq` for the vocabulary of `HLimGenVocabulary.lean`.

They were declared (with identical statements) in both `CentredForwardCoordinatesGenSplit.lean`
(job J46) and `CentredPastFlatChartsGenSplit.lean` (job J47), so no module could import both.
This file holds the single copy; both split files import it (job J69).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Subsequences
variable {X : ℕ → ClosedUnitRicciSource.{u} E} {n : ℕ} {S : ℕ → ℝ} {p : ∀ i, (X i).data.M}
  {U : ℕ → Set (EuclideanSpace ℝ (Fin n))} {χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
  {ψ : ℕ → ℕ}

/-- Centred charts from `ℝⁿ` pass to subsequences. -/
theorem CentredChartsRegularGen.subseq (h : CentredChartsRegularGen X n p U χ)
    (hψ : StrictMono ψ) :
    CentredChartsRegularGen (fun i => X (ψ i)) n (fun i => p (ψ i)) (fun i => U (ψ i))
      (fun i => χ (ψ i)) :=
  ⟨fun i => h.1 (ψ i), fun K hK => hψ.tendsto_atTop.eventually (h.2.1 K hK),
    fun i => h.2.2 (ψ i)⟩

/-- Flat window convergence from `ℝⁿ` passes to subsequences. -/
theorem FlatWindowConvergesGen.subseq {a b : ℝ} (h : FlatWindowConvergesGen X n S χ a b)
    (hψ : StrictMono ψ) :
    FlatWindowConvergesGen (fun i => X (ψ i)) n (fun i => S (ψ i)) (fun i => χ (ψ i)) a b :=
  fun K hK q => (h K hK q).comp_subseq hψ

end Subsequences

end RicciFlow.Bamler.Structure
