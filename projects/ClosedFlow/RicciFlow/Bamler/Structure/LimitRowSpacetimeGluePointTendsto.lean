/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlue
import RicciFlow.Bamler.Structure.LimitRowAlongCaptureRoute

/-! # Glued maps tied to the convergence: `LimitRowSpacetimeMapsAlong''`

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(c),
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561.

The glued maps `LimitRowSpacetimeMapsAlong'` record the exhaustion, the maps and the
convergence of metrics, time vectors and densities, but no clause tying `D.map` to the
correspondence `C`. Consumers that capture row points by the maps (Capture-type statements)
need that clause. `LimitRowSpacetimeMapsAlong''` adds it as the field `point_tendsto`: for
`x ∈ ℛ*` and slab times `sₖ → t(x)` in `[shiftStart, 0)` the row points `(D.map k x, sₖ)`
converge to `x` within `C` (Theorem 9.31(c), as in `LimitRowGlueMapsCoreTendstoStatement'`).
`LimitRowSpacetimeWholeSequenceStatement'` is the whole-sequence child for these maps.

The file imports only `LimitRowSpacetimeGlue` and `LimitRowAlongCaptureRoute`, whose closures
contain no `NashTransfer`, `Cor172Chain`, `ConeLimitCentred`, `Box210` or `StarCover` module.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Glued maps of Theorem 9.31 along `κ`, tied to the convergence.** The glued maps
`LimitRowSpacetimeMapsAlong'` with Theorem 9.31(c) for their maps: for `x ∈ ℛ*` and slab times
`sₖ → t(x)` in `[shiftStart, 0)` the row points `(D.map k x, sₖ)` converge to `x` within `C`.
A statement shape, not a hypothesis. -/
structure LimitRowSpacetimeMapsAlong'' [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (a : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (κ : ℕ → ℕ)
    extends LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ where
  /-- Theorem 9.31(c) for the glued maps. -/
  point_tendsto : ∀ x ∈ limitRowStar Z φ R C M a hI hIn hcompat, ∀ s : ℕ → ℝ,
    Tendsto s atTop (𝓝 (x.time : ℝ)) → (∀ k, s k ∈ Ico (Z (φ (κ k))).shiftStart 0) →
    LimitRowAlongPointsConverge C κ s (fun k => map k x) x

variable (E) in
/-- **Child (whole sequence, for glued maps tied to the convergence).** As
`LimitRowSpacetimeWholeSequenceStatement`, for `LimitRowSpacetimeMapsAlong''`: if such maps
exist along a further subsequence of every subsequence, they exist along the sequence itself.

Why true: as for `LimitRowSpacetimeWholeSequenceStatement` (Bamler III, l.4552–4561: the glued
maps of the whole sequence are built from the convergence `C` itself, which does not depend on
the subsequence); the maps so built satisfy Theorem 9.31(c) for `C` along the whole sequence,
since `x_k → x_∞ ∈ ℛ*` within `C` iff `x_k ∈ V_k` for large `k` and `ψ_k⁻¹(x_k) → x_∞`, and
convergence within `C` of a sequence holds once every subsequence has a further subsequence
along which it holds. -/
def LimitRowSpacetimeWholeSequenceStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      (∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Nonempty (LimitRowSpacetimeMapsAlong'' Z φ R C M a hI hIn hcompat (σ ∘ ns))) →
      Nonempty (LimitRowSpacetimeMapsAlong'' Z φ R C M a hI hIn hcompat id)

/-- Forgetting the point clause. -/
theorem LimitRowSpacetimeMapsAlong''.nonempty_toPrime [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {κ : ℕ → ℕ}
    (h : Nonempty (LimitRowSpacetimeMapsAlong'' Z φ R C M a hI hIn hcompat κ)) :
    Nonempty (LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ) :=
  h.map LimitRowSpacetimeMapsAlong''.toLimitRowSpacetimeMapsAlong'

end RicciFlow.Bamler.Structure
