/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplitting

/-!
# Lane B's slice convergence, revised for empty charts

`RegularChartSliceConvergenceStatement` concludes `c.dim = n` for every regular chart `c` of
the limit. A regular chart with empty carrier satisfies every field of `RegularChart` in every
dimension (`RicciFlow.Checks.ClaudeAEmptyRegularChart001.exists_emptyRegularChart_of_dim`), so
that conclusion cannot be proved. The revised statement
`RegularChartSliceConvergenceStatement'` asks for `c.dim = n` only when the carrier is nonempty.
It follows from the frozen statement, and it still suffices for the flatness consumer, whose
conclusion is pointwise in `z : c.Carrier`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Lane B (Paper II, Theorems 9.31 and 9.58, below the top), revised.** Every regular chart
of an `𝔽`-limit of bad rows with nonempty carrier has dimension `n` and, at every chart time
`s < 0`, the rows at times `Tᵢ + s` converge smoothly along `φ` to the chart slice `(M', g'_s)`.

Revision of `RegularChartSliceConvergenceStatement`: the dimension conclusion is guarded by
`Nonempty c.Carrier`, because an empty regular chart exists in every dimension. -/
def RegularChartSliceConvergenceStatement' (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < 0 →
        (Nonempty c.Carrier → c.dim = n) ∧
        Nonempty (SliceConvergence (fun i => (X i).toLimitRow) φ s (c.metric s))

/-- The frozen statement implies the revised one. -/
theorem regularChartSliceConvergence'_of_frozen {n : ℕ}
    (h : RegularChartSliceConvergenceStatement.{u} E n) :
    RegularChartSliceConvergenceStatement'.{u} E n := by
  intro _ hdim Y X hlim φ R C hlimit c s hs hs0
  obtain ⟨hcd, hL⟩ := h hdim Y X hlim φ R C hlimit c s hs hs0
  exact ⟨fun _ => hcd, hL⟩

/-- **Consumer: the regular part of an `𝔽`-limit of bad rows is flat below the top**
(lines 5896–5897), over the revised slice convergence statement with `n - 1` coordinates and
the flatness child. The point `z` of the chart supplies `Nonempty c.Carrier`. -/
theorem codimTwoLimitRegularFlatGen_of_limitFromStrongSplitting' {n : ℕ}
    (hP : RegularChartSliceConvergenceStatement'.{u} E n)
    (hL : LimitFromStrongSplittingStatement.{u} E ((n : ℤ) - 1).toNat)
    (hF : SplitFlatnessStatement.{u}) :
    CodimTwoLimitRegularFlatGen.{u} E n := by
  intro hne hdim Y X hlim φ R C hlimit c s hs hs0 z
  obtain ⟨hcd', ⟨L⟩⟩ := hP hdim Y X hlim φ R C hlimit c s hs hs0
  have hcd : c.dim = n := hcd' ⟨z⟩
  choose yy hyy using fun i => (X i).split
  have hn : 0 < n := hdim ▸ Nat.pos_of_ne_zero hne.out
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  obtain ⟨-, -, yinf, ⟨hsm, -⟩, hgram, hhess, -⟩ :=
    hL Y (fun i => (X i).toLimitRow) yy hlim hyy φ hlimit.1 s hs0 c.dim c.Carrier
      (c.metric s) (by omega) L
  exact (hF c.dim c.Carrier (c.metric s) _ (by omega) yinf hsm hgram hhess z).2

end RicciFlow.Bamler.Structure
