/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeManifold
import RicciFlow.Bamler.Spacetime.RegularPartUnconditional

/-! # The genuine covered interior regular spacetime of one concentrated flow -/
noncomputable section
open Set Filter Topology Manifold
open RicciFlow.Geometry
open scoped Manifold ContDiff NNReal
namespace Bamler.MetricFlow
universe u
variable {I : Set ℝ}

/-- Only the points covered by the specified native regular-chart family occur.
The spatial dimension is n; the fixed smooth model includes physical time. -/
abbrev CoveredRegularSpacetime (F : MetricFlow.{u} I) (A : Set F.RegularChart) (n : ℕ) :=
  CoveredSpacetime (RegularChart.toRegularPartChart '' A) n

namespace CoveredRegularSpacetime
variable {F : MetricFlow.{u} I} {A : Set F.RegularChart} {n : ℕ}

/-- The inclusion keeps the literal native regular-spacetime point. -/
def nativePoint (z : CoveredRegularSpacetime F A n) : F.regularPart :=
  CoveredSpacetime.val z

theorem isOpenEmbedding_nativePoint :
    IsOpenEmbedding (nativePoint : CoveredRegularSpacetime F A n → F.regularPart) :=
  CoveredSpacetime.isOpenEmbedding_val

/-- Actual concentration discharges transition compatibility. No global chart
coverage, smooth structure or additional analytic regularity is assumed. -/
theorem isManifold_of_isHConcentrated {H : ℝ≥0} (hH : F.IsHConcentrated H) :
    IsManifold (coveredSpacetimeModel n) ∞ (CoveredRegularSpacetime F A n) := by
  apply CoveredSpacetime.isManifold_of_compatible
  rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩
  exact RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
    hH.transitionsTimeIndependent φ ψ

theorem secondCountableTopology (hI : I.OrdConnected) (hIn : I.Nontrivial) :
    SecondCountableTopology (CoveredRegularSpacetime F A n) := by
  let := secondCountableTopology_regularPart_of_ordConnected (F := F) hI hIn
  infer_instance

theorem sigmaCompactSpace (hI : I.OrdConnected) (hIn : I.Nontrivial) :
    SigmaCompactSpace (CoveredRegularSpacetime F A n) := by
  let := secondCountableTopology (F := F) (A := A) (n := n) hI hIn
  infer_instance
end CoveredRegularSpacetime

namespace RegularChart
variable {F : MetricFlow.{u} I} {A : Set F.RegularChart} {n : ℕ}

/-- The actual chosen regular product map, with physical time first. -/
def toCoveredRegularSpacetime (φ : F.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n) :
    φ.toRegularPartChart.interiorTimeDomain × φ.Carrier → CoveredRegularSpacetime F A n :=
  φ.toRegularPartChart.toCoveredSpacetime (mem_image_of_mem _ hφ) hn

@[simp] theorem nativePoint_toCoveredRegularSpacetime
    (φ : F.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
    (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier) :
    (CoveredRegularSpacetime.nativePoint (φ.toCoveredRegularSpacetime hφ hn p) : F.SpaceTime) =
      φ.toSpaceTime (p.2, ⟨p.1, (interior_subset p.1.2).1⟩) := rfl

@[simp] theorem clock_toCoveredRegularSpacetime
    (φ : F.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
    (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier) :
    CoveredSpacetime.clock (φ.toCoveredRegularSpacetime hφ hn p) = (p.1 : ℝ) :=
  φ.toRegularPartChart.clock_toCoveredSpacetime (mem_image_of_mem _ hφ) hn p
end RegularChart
end Bamler.MetricFlow
