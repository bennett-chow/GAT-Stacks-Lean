/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionPiece

/-! # Transitions of a local atlas tend to the identity (Lane B output (T))

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21), gluing of the chartwise maps; Hamilton 1995, *A compactness property for
solutions of the Ricci flow*, §4.

`LimitRowGlueTransitionStatement E` packages the input of the parametrised centre of mass over
a local atlas `A` (`LimitRowGlueLocalAtlas`), in Euclidean chart coordinates `ℝ × U`:

* `trans α β` (`LimitRowGlueTransitionMaps`): the transition maps
  `τ^{αβ}_k = (ψ^α_k)⁻¹ ∘ ψ^β_k`, time-preserving, defined (with values in a fixed compact subset
  of `W_α`) on compacta of `W_α ∩ W_β` for large `k`, and tending to the identity locally
  uniformly and, read through every regular chart, in `C^∞`, jointly and on every slice;
* `gram_smooth`, `gram_limit_smooth`, `gram`: the coordinate metrics
  `G_k(σ, z) = ((ψ^α_k)^* g_k(T_k + σ))_{ij}(z)` (`lrstGram`), eventually smooth on compacta of
  the chart region over `W_α`, and `G_k → G_∞ = (g^∞_σ)_{ij}(z)` (`lrstChartGram`, smooth) in
  `C^∞` on compacta of that region.

Domains are eventual per compact set: no global domain is asserted for `τ^{αβ}_k`. The uniform
interior-time window is the separate output `limitRowGlueInteriorTime`
(`LimitRowGlueTransitionTime.lean`); the slice metrics in coordinates are the atlas field
`slice_metric`.

`limitRowGlueTransition_of_maps` proves `LimitRowGlueTransitionStatement E` from the one child
`LimitRowGlueTransitionMapsStatement E` (`LimitRowGlueTransitionPiece.lean`); the Gram fields
are proved there (`lrgt_gram_eventually_contDiffAt`, `lrgt_chartGram_contDiffOn`,
`lrgt_gram_tendsto`).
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

/-- **Transition data over a local atlas** (Bamler II, Theorem 9.31 / journal 9.21, gluing):
transition maps for every pair of members, and the row metrics pulled back by each member as
Gram matrices in chart coordinates, `C^∞`-convergent to the chart metrics. A statement shape,
not a hypothesis. -/
structure LimitRowGlueTransition [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ} (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ) where
  /-- The transition maps `τ^{αβ}_k = (ψ^α_k)⁻¹ ∘ ψ^β_k` (Claim 9.21.1 and Theorem 9.21(a),
  (b)). -/
  trans : ∀ α β, LimitRowGlueTransitionMaps A α β
  /-- For large `k`, the Gram matrices of `(ψ^α_k)^* g_k(T_k + σ)` are smooth at each point of a
  compact set of chart coordinates over `W_α`. -/
  gram_smooth : ∀ α (c : R.flow.RegularChart),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ Q : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)), IsCompact Q →
      Q ⊆ lrstChartRegion₀ c c' (A.dom α) →
      ∀ᶠ k in atTop, ∀ q ∈ Q, ContDiffAt ℝ ∞
        (lrstGram (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (A.map α k) c c') q
  /-- The Gram matrices of the chart metrics `g^∞_σ` are smooth on the chart region. -/
  gram_limit_smooth : ∀ α (c : R.flow.RegularChart),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ContDiffOn ℝ ∞ (lrstChartGram c c') (lrstChartRegion₀ c c' (A.dom α))
  /-- `(ψ^α_k)^* g_k(T_k + σ) → g^∞_σ` as Gram matrices in `C^∞` on compacta of the chart region
  over `W_α` (Theorem 9.21(a)). -/
  gram : ∀ α (c : R.flow.RegularChart), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts (lrstChartRegion₀ c c' (A.dom α))
      (fun k => lrstGram (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (A.map α k) c c')
      (lrstChartGram c c')

variable (E) in
/-- **(T): transitions tend to the identity.** In the situation of the core, over every local
atlas along a subsequence `κ` there is transition data (`LimitRowGlueTransition`). -/
def LimitRowGlueTransitionStatement : Prop :=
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
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        Nonempty (LimitRowGlueTransition A)

/-- **(T) over its one child** (transition maps); the Gram fields are proved. -/
theorem limitRowGlueTransition_of_maps (hmaps : LimitRowGlueTransitionMapsStatement.{u} E) :
    LimitRowGlueTransitionStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A
  have h := hmaps Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A
  exact ⟨{ trans := fun α β => Classical.choice (h α β)
           gram_smooth := fun α c _ hc' _ hQ hQU =>
             lrgt_gram_eventually_contDiffAt hlt hκ A α c hc' hQ hQU
           gram_limit_smooth := fun α c _ hc' => lrgt_chartGram_contDiffOn c hc' (A.dom α)
           gram := fun α c _ hc' => lrgt_gram_tendsto hlt hκ A α c hc' }⟩

end RicciFlow.Bamler.Structure
