/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredRegularSpacetime
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeClock

/-! # Actual regular-chart partial diffeomorphisms and the physical clock -/
noncomputable section
open Set Filter Topology Manifold
open RicciFlow.Geometry
open scoped Manifold ContDiff NNReal
namespace Bamler.MetricFlow
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I} {A : Set F.RegularChart} {n : ℕ}

private theorem covered_regular_compatible {H : ℝ≥0} (hH : F.IsHConcentrated H) :
    ∀ φ ∈ RegularChart.toRegularPartChart '' A,
      ∀ ψ ∈ RegularChart.toRegularPartChart '' A, φ.Compatible ψ := by
  rintro _ ⟨φ, _, rfl⟩ _ ⟨ψ, _, rfl⟩
  exact RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
    hH.transitionsTimeIndependent φ ψ

namespace RegularChart
/-- The given genuine regular chart, onto its actual open image, with physical
clock first. Concentration supplies its smooth compatibility. -/
def coveredRegularPartialDiffeomorph {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (φ : F.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
    [Nonempty (φ.toRegularPartChart.interiorTimeDomain × φ.toRegularPartChart.Carrier)] :
    PartialDiffeomorph ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
      (φ.toRegularPartChart.interiorTimeDomain × φ.Carrier)
      (CoveredRegularSpacetime F A n) ∞ :=
  φ.toRegularPartChart.coveredPartialDiffeomorph (covered_regular_compatible hH)
    (mem_image_of_mem _ hφ) hn

@[simp] theorem coe_coveredRegularPartialDiffeomorph {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (φ : F.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
    [Nonempty (φ.toRegularPartChart.interiorTimeDomain × φ.toRegularPartChart.Carrier)] :
    ⇑(φ.coveredRegularPartialDiffeomorph hH hφ hn) =
      φ.toCoveredRegularSpacetime hφ hn := rfl

@[simp] theorem coveredRegularPartialDiffeomorph_source {H : ℝ≥0}
    (hH : F.IsHConcentrated H) (φ : F.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
    [Nonempty (φ.toRegularPartChart.interiorTimeDomain × φ.toRegularPartChart.Carrier)] :
    (φ.coveredRegularPartialDiffeomorph hH hφ hn).source = univ := rfl

@[simp] theorem coveredRegularPartialDiffeomorph_target {H : ℝ≥0}
    (hH : F.IsHConcentrated H) (φ : F.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
    [Nonempty (φ.toRegularPartChart.interiorTimeDomain × φ.toRegularPartChart.Carrier)] :
    (φ.coveredRegularPartialDiffeomorph hH hφ hn).target =
      range (φ.toCoveredRegularSpacetime hφ hn) :=
  φ.toRegularPartChart.coveredPartialHomeomorph_target (mem_image_of_mem _ hφ) hn
end RegularChart

namespace CoveredRegularSpacetime
/-- The global smooth clock is the literal clock of the genuine flow. -/
theorem contMDiff_clock {H : ℝ≥0} (hH : F.IsHConcentrated H) :
    ContMDiff (coveredSpacetimeModel n) (𝓘(ℝ)) ∞
      (CoveredSpacetime.clock : CoveredRegularSpacetime F A n → ℝ) :=
  CoveredSpacetime.contMDiff_clock (covered_regular_compatible hH)
end CoveredRegularSpacetime
end Bamler.MetricFlow
