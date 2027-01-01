/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatComponentChildren
import RicciFlow.Bamler.Structure.ClosedUnitSourceRegularPole
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Analysis.Heat.Evolving.KernelOverlapUniqueness

/-! # The entropy bound at the static point (`CentredBaseEntropyStatement`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7123 (the base rows), using Bamler I,
arXiv:2008.07093, Proposition 5.2(1) (`pointedNashEntropy_antitoneOn_scale`).

Write `s = zᵢ - δᵢ⁻¹` and `T = zᵢ`. On the regular-slab kernel `Xᵢ.atRegularPole s T`:

* it agrees with the supplied kernel on `[s, T]` (`atRegularPole_kernel_eq`, using
  `kernelStart ≤ s` and `T ≤ Xᵢ.time`), so the row binder gives `𝒩_s(pᵢ, T) ≥ -A`;
* monotonicity in the scale, with `1 ≤ 100 ≤ δᵢ⁻¹ = T - s`, gives
  `𝒩_{T-1}(pᵢ, T) ≥ 𝒩_s(pᵢ, T) ≥ -A`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`CentredBaseEntropyStatement`** (Bamler III line 7123; Bamler I Proposition 5.2(1)): the
regular-slab kernel at the static point `(pᵢ, zᵢ)` has `𝒩_{pᵢ,zᵢ}(1) ≥ -A`. -/
theorem centredBaseEntropy : CentredBaseEntropyStatement.{u} E := by
  intro _ _ A X e y w T₀ L z p B δ D h i
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  set s := splittingStart (z i).time (δ i) 1
  set T := (z i).time
  have hsT : s + 100 ≤ T := h.start_add i
  have hTX : T ≤ (X i).time := by linarith [h.time i]
  have hJ : Icc s T ⊆ (X i).domain.regular := h.base_slab i
  -- the regular-slab kernel
  set X' := h.basePole i
  have hK : IsEvolvingHeatKernel (X i).data.S.family.metric s T X'.kernel := X'.isKernel
  have hg := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo s T ⊆ (X i).domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcar : Icc s T ⊆ (X i).domain.carrier := hJ.trans (X i).domain.regular_subset
  -- transfer of the row entropy binder to the regular-slab kernel
  have hN' : -A ≤ pointedNashEntropy (X i).data.S.base.metric X'.kernel s T (p i) := by
    have hrow := pointedNashEntropy_eq_of_kernel_row_eq (X i).data.S.base.metric fun x =>
      (X i).atRegularPole_kernel_eq s T (h.base_lt i) (h.base_slab i) (h.kernelStart i) hTX
        (t := T) le_rfl (by linarith) le_rfl (p i) x
    exact hrow ▸ h.entropy i
  -- monotonicity in the scale at the pole `T`
  have hm := pointedNashEntropy_antitoneOn_scale (X i).data.S (X i).data.isSolution hK hg
    le_rfl hflow hcar hn (p i)
  have hmono := hm (show (1 : ℝ) ∈ Ioc 0 (T - s) from ⟨by norm_num, by linarith⟩)
    (show T - s ∈ Ioc 0 (T - s) from ⟨by linarith, le_rfl⟩) (by linarith)
  simp only [sub_sub_cancel] at hmono
  exact hN'.trans hmono

end RicciFlow.Bamler.Structure
