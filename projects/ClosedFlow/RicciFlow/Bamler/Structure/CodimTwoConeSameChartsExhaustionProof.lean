/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsGlue

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** The same-chart transfers (Coord, Radial,
Metric, Exhaustion), their fills and `CodimTwoRegularChartStaticExtendUniformStatementGen` are
not on the Prop 16.1 route: `hConeLimG` is proved at a single age
(`codimTwoConeSliceLimitGen`, `Prop161Proved.lean`, via `codimTwoConeSliceLimitGen_of_singleAge`),
which needs no every-age family and no age propagation. Kept for reference; not deleted. -/

/-! # The exhaustion transfer child from the control transfer

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(lines 5915–5935); Bamler II, Theorems 9.31 and 9.58.

The exhaustion transfer child `CodimTwoConeSameChartsExhaustionTransferStatementGen` asks for
one compact `K ⊂ {s > 0}` such that the controlled points at time `Tᵢ - a` lie eventually in the
images of `K` under the age-`a₀` charts. The charts exhaust the controlled points at time
`Tᵢ - a₀` (`G₀.exhausts`), so the content is the **control transfer**: points controlled at
age `a` with `ρ` are controlled at age `a₀` with some `ρ' = ρ'(ρ, Y, a, a₀) > 0`
(`CodimTwoConeSameChartsControlTransferStatementGen`).

* `codimTwoConeSameChartsExhaustionTransfer_of_control` (headline): take `ρ'` from the child
  and `K` from `G₀.exhausts ρ'`, both before the window and the subsequence.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (control transfer; lines 5915–5935, Paper II Theorems 9.31 and 9.58).** Under the
hypotheses of `CodimTwoConeSameChartsExhaustionTransferStatementGen` (without the charts), for
every `ρ > 0` there is **one** `ρ' > 0`, chosen before the window and the subsequence, such that
given glued maps `D` along `φ ∘ s ∘ ν` on a window `Ioo w 0` with `w < -2`, along a further
subsequence `ν ∘ μ` the row points controlled at time `Tᵢ - a` with `ρ` (`r_Rm ≥ ρ`,
`fᵢ ≤ ρ⁻¹`, `qᵢ ≥ ρ`) are eventually controlled at time `Tᵢ - a₀` with `ρ'`.

Why true: controlled points at `Tᵢ - a` subconverge (point compactness, `r_Rm ≥ ρ`) to cone
points of `ℛ_{-a}` with `q∞ ≥ ρ` and `f∞ ≤ ρ⁻¹`; in the static self-similar cone limit their
`∂_t`-translates to time `-a₀` lie in a compact subset of `ℛ*` (`ℛ` is `∂_t`-invariant and the
window contains both times since `w < -2`) on which `q∞ = s² ≥ ρ`,
`f∞ = W∞ + (s² + |y∞|²)/(4a₀)` is bounded above, and the curvature radius is bounded below.
Through `D.time_vector`, `D.radius_lower` and the convergence of `fᵢ`, `qᵢ` along a further
subsequence the same points of `Mᵢ` at `Tᵢ - a₀` are controlled with any `ρ'` below these
bounds; the bounds depend only on `ρ, Y, a, a₀` (the usual contradiction argument along
subsequences gives one `ρ'` for the whole sequence). -/
def CodimTwoConeSameChartsControlTransferStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ s : ℕ → ℕ, StrictMono s → ∀ a₀ ∈ Ioo (1 : ℝ) 2, ∀ a ∈ Ioo (1 : ℝ) 2,
          ∀ ρ : ℝ, 0 < ρ → ∃ ρ' : ℝ, 0 < ρ' ∧
          ∀ w : ℝ, w < -2 → ∀ M : ℕ, (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
          Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
            (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
            (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
          ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
            (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
            (hcompat : RegularPartsCompatible
              (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)),
          ∀ ν : ℕ → ℕ, StrictMono ν →
          LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
            (s ∘ ν) →
          ∃ μ : ℕ → ℕ, StrictMono μ ∧ ∀ᶠ k in atTop,
            (X (φ (s (ν (μ k))))).coneGoodSet (y (φ (s (ν (μ k)))))
                ((X (φ (s (ν (μ k))))).T - a) ρ ⊆
              (X (φ (s (ν (μ k))))).coneGoodSet (y (φ (s (ν (μ k)))))
                ((X (φ (s (ν (μ k))))).T - a₀) ρ'

/-- **The exhaustion transfer child from the control transfer child.** The compact set is the
one `G₀.exhausts` gives for `ρ'`, chosen before the window and the subsequence. -/
theorem codimTwoConeSameChartsExhaustionTransfer_of_control {n : ℕ}
    (hC : CodimTwoConeSameChartsControlTransferStatementGen.{u} E n) :
    CodimTwoConeSameChartsExhaustionTransferStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ a ha ρ hρ
  obtain ⟨ρ', hρ', hc⟩ := hC hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs a₀ ha₀ a ha ρ hρ
  obtain ⟨K, hK, hKU, hev⟩ := G₀.exhausts ρ' hρ'
  refine ⟨K, hK, hKU, fun w hw M hM hS hI hIn hcompat ν hν D => ?_⟩
  obtain ⟨μ, hμ, hev'⟩ := hc w hw M hM hS hI hIn hcompat ν hν D
  refine ⟨μ, hμ, ?_⟩
  filter_upwards [hev', (hν.comp hμ).tendsto_atTop.eventually hev] with k h1 h2
  exact h1.trans h2

end RicciFlow.Bamler.Structure
