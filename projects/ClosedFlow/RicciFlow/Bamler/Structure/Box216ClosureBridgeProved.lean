/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box216ClosurePrimeRowBridge

/-! # The unprimed ConeALE box #1 over the proved row bridge

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.16 (l.711–735) and its proof
(l.7535–7648), with Lemma 19.1 (l.7380–7393) for the bridge at `T_∞ = ∞`.

The primed box #1′ was re-closed over the hypothesis-free bridge `noncollapsedRFLimitRowBridge`
(`RowBridgeShiftRouteProved.lean`) in `Box216ClosurePrimeRowBridge.lean`
(`box216Star_of_children_rowBridge`, `bamStruct_thm_2_16'_of_children_rowBridge`). This file
does the same for the unprimed closer `bamStruct_thm_2_16_of_children` (`Box216Closure.lean`):
the binders `hTS`, `hEnt` and the off-route `hLim`, which only fed
`noncollapsedRFLimitRowBridge_of_children`, are dropped.

The unprimed closer still binds box #11 (`bamStruct_lemma_22_2_worldline_Statement`) and
`Box216Claim229aStatement` in the printed (22.5) form, which is false (Bryant tip worldline;
`the project notes`). The primed closer is the one on route.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- **ConeALE box #1, `bamStruct_thm_2_16_Statement`, over the proved row bridge** (Bamler III,
Thm 2.16 with Thm 2.46 and Claim 22.9(a)). The hypotheses are those of
`bamStruct_thm_2_16_of_children` without `hTS`, `hEnt` and the off-route `hLim`, which only fed
the bridge now proved as `noncollapsedRFLimitRowBridge`. -/
theorem bamStruct_thm_2_16_of_children_rowBridge
    (hEnergy : ∀ (n : ℕ) [NeZero n], RowBridgeRicciEnergyStatement n)
    (hFinBridge : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRowBridgeFiniteStatement n)
    (h1560Ric : ∀ n : ℕ, Thm1560RicciFlatStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (h1560K : ∀ n : ℕ, Thm1560KernelIdentityStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (h1527 : ∀ (n : ℕ) [NeZero n], Lem1527Statement.{0, 0} n 4)
    (h1560W : ∀ n : ℕ, Thm1560WorldlineStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (h1560S : ∀ n : ℕ, Thm1560StaticChartStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (h1560X : ∀ n : ℕ, Thm1560CompletionStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{0} n 4)
    (hBridgeStar : Box216BridgeStarStatement) (hFinStar : Box216FiniteStarStatement)
    (h222 : BamStructBoxes.bamStruct_lemma_22_2_worldline_Statement)
    (h229a : Box216Claim229aStatement) (h229b : Box216VolumeBoundsStatement)
    (h229d : Box216ProductTopologyStatement) (hMink : Box216MinkowskiStatement)
    (hRem : ∀ (n : ℕ) [NeZero n], Box216RemovableHeatStatement n)
    (hExt : Box216RegularExtensionStatement)
    (hLen : Box216LengthSpaceStatement) (h246 : Box216Thm246Statement) :
    BamStructBoxes.bamStruct_thm_2_16_Statement := by
  intro n _ Y₀ τ₀ Tinf L hRic
  obtain ⟨S⟩ := box216Star_of_children_rowBridge hEnergy hFinBridge h1560Ric h1560K h1527
    h1560W h1560S h1560X hcsr hBridgeStar hFinStar L hRic
  obtain ⟨W⟩ := thm216Witness_of_star hRic S h222 h229a h229b h229d hMink (hRem n) hExt hLen h246
  exact ⟨W.Sm.isStatic, ⟨W⟩⟩

end RicciFlow.Bamler.Structure
