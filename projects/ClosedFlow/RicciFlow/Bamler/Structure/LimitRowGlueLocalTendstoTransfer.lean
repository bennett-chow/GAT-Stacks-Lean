/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueLocalTendstoProof
import RicciFlow.Bamler.Structure.LimitRowGlueLocalTendstoTransferCore

/-! # The window-to-slab transfer of point convergence, and point convergence of atlas members

Bamler II (Inventiones 2023), Definition 6.10, Theorems 6.13 and 6.15(a); the passage from a
window to the whole flow in the proof of Theorem 9.21(c) (arXiv v2 `Thm_smooth_convergence`).

`limitRowGlueLocalTendstoTransfer` proves the frozen `LimitRowGlueLocalTendstoTransferStatement E`
(`LimitRowGlueLocalTendstoProof.lean`). The tail of the limit-row slab family along
`k ↦ τ k + M` converges on compact time-intervals within the reindexed correspondence; the
window correspondence reindexed along `τ` is literally its restriction to `(a, 0)`, the limit
pair `R` is fully defined on `(-∞, 0]` and `H_n`-concentrated, and the window points agree with
the slab points (the limit by construction, the sources eventually). So
`pointConvergesWithin_of_restrictIndexedWindow` applies.

`limitRowGlueLocalTendsto` then closes `LimitRowGlueLocalTendstoStatement E` through
`limitRowGlueLocalTendsto_of_transfer`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The window-to-slab transfer of point convergence** (see the module docstring). -/
theorem limitRowGlueLocalTendstoTransfer : LimitRowGlueLocalTendstoTransferStatement.{u} E := by
  intro _ Y Z _ φ R C hZ a M _ _ τ hτ x hsw X hw xs hxs
  refine pointConvergesWithin_reindex_map_map (P := limitRowFamily Z φ R) (C := C)
    (σ := fun k => k + M) (κ := τ) x xs ?_
  have hM : StrictMono fun k : ℕ => k + M := fun _ _ h => Nat.add_lt_add_right h M
  have hR : R.times = Iic 0 := hZ.2.1
  refine pointConvergesWithin_of_restrictIndexedWindow
    ((hZ.2.2.2.2.2.2.2.comp_strictMono hM).comp_strictMono hτ) ordConnected_Iic hR
    (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated (a := a) (c := 0) (fun _ hs => hs.2.le)
    _ hw _ rfl ?_
  filter_upwards [hxs] with k hk
  exact LimitRow.slabPair_spaceTime_ext (Z (φ (τ k + M))) hk.1.symm hk.2.symm

/-- **Point convergence of one atlas member** (`LimitRowGlueLocalTendstoStatement E`). -/
theorem limitRowGlueLocalTendsto : LimitRowGlueLocalTendstoStatement.{u} E :=
  limitRowGlueLocalTendsto_of_transfer limitRowGlueLocalTendstoTransfer

end RicciFlow.Bamler.Structure
