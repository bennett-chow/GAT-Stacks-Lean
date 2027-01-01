/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueMaps
import RicciFlow.Bamler.Structure.LimitRowSpacetimeCore
import RicciFlow.Bamler.Structure.LimitRowAlongCaptureRoute

/-! # The gluing core with point convergence, import-clean statement

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(c),
l.5430). `LimitRowGlueMapsCoreTendstoStatement'` is `LimitRowGlueMapsCoreTendstoStatement`
(`RowSliceRegularConvergenceProof`) with the point convergence written as
`LimitRowAlongPointsConverge` (`LimitRowAlongCaptureRoute`), whose body is literally that of
`LimitRowPointsConvergeWithin`. This file imports neither `ConeLimitRowLimitRowAdapterLimit` nor
any module of the `Box210` / Nash-transfer / star-cover closure, so consumers that must obtain
`ℛ ⊆ ℛ*` from `CSR(n, 1)` or the per-row lower bound can take it as a binder. The bridge to the
unprimed statement is in `LimitRowGlueMapsCoreTendstoBridge`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The gluing core with point convergence (import-clean form).** Along a further
subsequence `σ ∘ ns` of every subsequence `σ` there is a gluing core `G` whose maps converge at
every point of `ℛ*`: for `x ∈ ℛ*` and slab times `sₖ → t(x)` in `[shiftStart, 0)`, the row points
`(G.map k x, sₖ)` converge to `x` within `C`. Same content as
`LimitRowGlueMapsCoreTendstoStatement`. -/
def LimitRowGlueMapsCoreTendstoStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∃ G : LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hZ.2.1 (σ ∘ ns),
          ∀ x ∈ limitRowStar Z φ R C M a hI hIn hcompat, ∀ s : ℕ → ℝ,
            Tendsto s atTop (𝓝 (x.time : ℝ)) →
            (∀ k, s k ∈ Ico (Z (φ ((σ ∘ ns) k))).shiftStart 0) →
            LimitRowAlongPointsConverge C (σ ∘ ns) s (fun k => G.map k x) x

end RicciFlow.Bamler.Structure
