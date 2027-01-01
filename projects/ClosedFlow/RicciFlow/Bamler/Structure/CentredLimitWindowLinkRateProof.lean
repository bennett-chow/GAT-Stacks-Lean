/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkEarlyDriftChildren

/-! # (κ1b-2-ii) proved, and (κ1b-2) over (κ1b-2-i) alone

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131. The child
`CentredLimitWindowLinkRateStatement` (`CentredLimitWindowLinkEarlyDriftChildren.lean`) holds
by the heat equation of the rows (`CentredPastRows.heat`) on the heat window
`[zᵢ - δᵢ⁻¹, zᵢ + 1]`, which contains the row times `T + σ ∈ [zᵢ - 1/8, zᵢ - ε]`
(`CentredPastRows.start_add`): `centredLimitWindowLinkRate`. Hence the frozen (κ1b-2)
`CentredLimitWindowLinkEarlyDriftStatement` rests on `CentredLimitWindowLinkRateDecayStatement`
alone: `centredLimitWindowLinkEarlyDrift_of_rateDecay`. (The same proof is kept as a check in
`Checks/ClaudeC/WindowLinkDriftToyRefute001.lean`.)
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] neZero_finrank_euclidean_four

/-- **(κ1b-2-ii) holds**: the coordinates along the link are differentiable in row time on
`J_ε`, with derivative `(Bₙ Δyₙ)_a`. -/
theorem centredLimitWindowLinkRate : CentredLimitWindowLinkRateStatement.{u} E := by
  intro _ hEps hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hflat κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hp κ' hκ' c q hq yinf hcd hci hcq hsm hid hy0 hconv hcpt hext Lc hreach ψ hψ yS hcoord
    hgram hhess Φ hΦ hΦ0 hadd hvec x q' hlink a ε hε hε8
  refine ⟨fun n s => ∑ j, B (φ ((κ ∘ κ' ∘ ψ) n)) a j *
      sliceLaplacian (X (φ ((κ ∘ κ' ∘ ψ) n))).data.S.base.metric
        ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s)
        (y (φ ((κ ∘ κ' ∘ ψ) n)) j ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s))
        (Lc.chart ((κ ∘ κ' ∘ ψ) n) x), Eventually.of_forall fun n s hs => ?_⟩
  set i := φ ((κ ∘ κ' ∘ ψ) n) with hi
  have hsub : ∀ σ ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε), (h.limitRow Y hent i).T + σ ∈
      Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) := by
    intro σ hσ
    have h100 := h.start_add i
    change (z i).time + 1 / 2 + σ ∈ _
    exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hterm : ∀ j : Fin 2, HasDerivWithinAt
      (fun σ => B i a j * (y i j ((h.limitRow Y hent i).T + σ) (Lc.chart ((κ ∘ κ' ∘ ψ) n) x) -
        y i j (z i).time (p i)))
      (B i a j * sliceLaplacian (X i).data.S.base.metric ((h.limitRow Y hent i).T + s)
        (y i j ((h.limitRow Y hent i).T + s)) (Lc.chart ((κ ∘ κ' ∘ ψ) n) x))
      (Icc (-5 / 8 : ℝ) (-1 / 2 - ε)) s := by
    intro j
    have hh := h.heat i j _ (hsub s hs) (Lc.chart ((κ ∘ κ' ∘ ψ) n) x)
    have hc := hh.comp s ((hasDerivAt_id s).const_add ((h.limitRow Y hent i).T)).hasDerivWithinAt
      (fun σ hσ => hsub σ hσ)
    rw [mul_one] at hc
    exact (hc.sub_const _).const_mul _
  have hsum := HasDerivWithinAt.sum (u := Finset.univ) fun j _ => hterm j
  convert hsum using 1
  funext σ
  simp only [Finset.sum_apply, centredPoleCoords, splittingLinearAction, poleShiftedCoordinates]
  rfl

/-- **(κ1b-2) over (κ1b-2-i)**, with (κ1b-2-ii) discharged by `centredLimitWindowLinkRate`. -/
theorem centredLimitWindowLinkEarlyDrift_of_rateDecay
    (h1 : CentredLimitWindowLinkRateDecayStatement.{u} E) :
    CentredLimitWindowLinkEarlyDriftStatement.{u} E :=
  centredLimitWindowLinkEarlyDrift_of_children h1 centredLimitWindowLinkRate

end RicciFlow.Bamler.Structure
