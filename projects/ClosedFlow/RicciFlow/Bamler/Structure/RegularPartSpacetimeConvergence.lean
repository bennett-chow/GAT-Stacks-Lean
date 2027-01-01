/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingRevised
import RicciFlow.Bamler.Structure.CodimTwoConeFamily

/-!
# One subsequence for every time of the regular part (frozen, Lane B)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`
(lines 5742–5776) and its use at lines 5915–5935: "after passing to a subsequence, the
potentials, coordinates and `qᵢ` converge locally smoothly on `ℛ`". The quantifier order is
one subsequence for the whole space-time regular part, hence for every age.

What is already available is per slice. Lane B's `RegularChartSliceConvergenceStatement'`
gives `SliceConvergence` of the metrics along `φ` itself at every chart time, but
`LimitFromStrongSplittingStatement` (Theorem 15.50) passes to a further subsequence `ψ` that
depends on the time `t` before the coordinates converge, and no statement makes the
potentials converge. `RegularPartSpacetimeConvergenceStatement` asks for one further
subsequence along which, at every chart time `s < 0` of every regular chart, the metrics, the
coordinates `yⁱ` and the potentials `fᵢ` converge in `C^∞_loc`. It is the space-time input that
`CodimTwoConeLocalChartsStatementGen` (`CodimTwoConeCharts.lean`) needs.

Route (Lane B): run the slice engine on a countable dense set of times and take a diagonal
subsequence. Then use the time-derivative control on compacta of the open window
(`RicciFlow.Analysis.Heat.ParabolicInterior.ParabolicInteriorChartBoundStatement` and its
conjugate, for `yⁱ` and for `e^{-fᵢ}`) and Arzelà–Ascoli to extend the convergence to every
time, as `C^∞` convergence on compacta of `ℛ` in space-time. This is the glued `ψᵢ` of
Paper II, Theorem 9.31, so the same proof closes that Paper II gap.

Only the statement is frozen here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Lane B (Paper II, Theorems 9.31 and 9.58; Bamler III lines 5742–5776): one subsequence
for every time of the regular part.** Along an `𝔽`-limit `(φ, R, C)` of bad rows with
tolerances tending to zero and strong splitting maps `yⁱ`, there is one further subsequence
`ψ` such that at every chart time `s < 0` of every regular chart `c` of `R`, the rows at times
`Tᵢ + s` converge smoothly along `φ ∘ ψ` to the chart slice `(c, g'_s)` (dimension `n` when the
carrier is nonempty), and the coordinates `yⁱ` and the potentials `fᵢ` at time `Tᵢ + s`
converge in `C^∞_loc` through the same charts, to `yinf` and `finf`. The subsequence comes
before the chart and the time. See the module docstring for the route, which is the glued
`ψᵢ` of Paper II, Theorem 9.31. -/
def RegularPartSpacetimeConvergenceStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < 0 →
          (Nonempty c.Carrier → c.dim = n) ∧
          ∃ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (ψ i)) s (c.metric s),
          ∃ (yinf : Fin (codimTwoSplitDim n) → c.Carrier → ℝ) (finf : c.Carrier → ℝ),
            L.CoordinateLimit y id yinf ∧
            ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ finf ∧
            ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
              MapCInfConvergenceOnCompacts c'.target
                (fun i z => (X (φ (ψ i))).potential ((X (φ (ψ i))).T + s)
                  (L.chart i (c'.symm z)))
                (fun z => finf (c'.symm z))

end RicciFlow.Bamler.Structure
