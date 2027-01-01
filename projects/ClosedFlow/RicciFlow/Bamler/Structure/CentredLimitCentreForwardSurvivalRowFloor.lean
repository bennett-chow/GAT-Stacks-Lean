/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitCentreSubconvergeProof

/-! # The row diagonal floor of the pole kernel on the forward window

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7112–7118 (the pole kernel near the
centre); the on-diagonal lower bound `terminalDensity_diagonal_lower` (Perelman's Harnack along a
fixed point, with the diagonal boundary law of the kernel).

`CentredPastRows.limitRow_centre_kernel_floor`: one `c > 0` with
`K(pᵢ, zᵢ + 1/2; pᵢ, zᵢ + 1/2 + t) ≥ c` for every row `i` and every `t ∈ [-1/2, 0)`. The row
kernel is the regular-slab kernel of `poleSource`, an `IsEvolvingHeatKernel` on
`[zᵢ - δᵢ⁻¹, zᵢ + 1/2]`; its `DiagonalBoundaryLaw` is `IsEvolvingHeatKernel.diagonalBoundaryLaw`
(and its weighted entropy law `IsEvolvingHeatKernel.weightedTerminalEntropyLaw`), both under the
smoothness of the metric on the regular slab. The scalar curvature along `pᵢ` on
`[zᵢ, zᵢ + 1/2)` is at most `C = n² (4/3)²` (`centre_scalar_le`, from `r_Rm(pᵢ, zᵢ) ≥ 1`), so at
age `τ = -t ∈ (0, 1/2]` the kernel is `≥ (4πτ)^{-n/2} e^{-Cτ/3} ≥ (2π)^{-n/2} e^{-C/6}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace CentredPastRows

variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
  {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
  {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
    (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
    (y i 0) (y i 1) (w i) (T₀ i) (L i)}
  {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}

variable [NeZero (Module.finrank ℝ E)]

/-- **The row diagonal floor on the forward window** (see the module docstring). -/
theorem limitRow_centre_kernel_floor (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ)
    (hent : h.PoleEntropy Y) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ t ∈ Ico (-1 / 2 : ℝ) 0,
      c ≤ (h.limitRow Y hent i).K (h.limitRow Y hent i).p (h.limitRow Y hent i).T (p i)
        ((h.limitRow Y hent i).T + t) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  set Cs : ℝ := centreScalarConstant E with hCs
  have hC0 : 0 ≤ Cs := centreScalarConstant_nonneg
  refine ⟨(2 * Real.pi) ^ (-n / 2) * Real.exp (-Cs / 6), by positivity, ?_⟩
  intro i t ht
  have hS : IsSolutionOn (X i).data.S := (X i).data.isSolution
  have hg : MetricFamilyLocallySmoothOn (X i).data.S.base.metric
      (splittingStart (z i).time (δ i) 1) ((z i).time + 1 / 2) :=
    hS.smoothMetric.locallySmoothOn_of_subset_regular (h.slab i)
  have hK : IsEvolvingHeatKernel (X i).data.S.base.metric
      (splittingStart (z i).time (δ i) 1) ((z i).time + 1 / 2) (h.poleSource i).kernel :=
    (h.poleSource i).isKernel
  have hflow : Ioo (splittingStart (z i).time (δ i) 1) ((z i).time + 1 / 2) ⊆
      (X i).domain.regular := Ioo_subset_Icc_self.trans (h.slab i)
  have hEnt := hK.weightedTerminalEntropyLaw hg
  have hdiag := hK.diagonalBoundaryLaw hg
  have haz := h.start_add i
  have hT : (z i).time + 1 / 2 ∈ Ioc (splittingStart (z i).time (δ i) 1) ((z i).time + 1 / 2) :=
    ⟨h.start_lt i, le_rfl⟩
  have hτ0 : 0 < -t := by linarith [ht.2]
  have hτ1 : -t ≤ 1 / 2 := by linarith [ht.1]
  have hτ : -t ∈ Ioc 0 ((z i).time + 1 / 2 - splittingStart (z i).time (δ i) 1) :=
    ⟨hτ0, by linarith⟩
  have hdg := (terminalDensity_diagonal_lower (X i).data.S hS hflow hg hK hEnt hdiag hT hτ
    (p i) Cs (fun ρ hρ => h.centre_scalar_le i ρ ⟨hρ.1, hρ.2.trans hτ1⟩)).2
  have hval : terminalDensity (h.poleSource i).kernel (p i) ((z i).time + 1 / 2) (-t) (p i) =
      (h.limitRow Y hent i).K (h.limitRow Y hent i).p (h.limitRow Y hent i).T (p i)
        ((h.limitRow Y hent i).T + t) := by
    unfold terminalDensity
    congr 1
    ring
  rw [← hval]
  refine le_trans ?_ hdg
  have h1 : (2 * Real.pi) ^ (-n / 2) ≤ (4 * Real.pi * -t) ^ (-n / 2) := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
    have : (0 : ℝ) ≤ n := by positivity
    linarith
  have h2 : Real.exp (-Cs / 6) ≤ Real.exp (-Cs * -t / 3) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

end CentredPastRows

end RicciFlow.Bamler.Structure
