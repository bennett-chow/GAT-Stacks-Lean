/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173EveryScale
import RicciFlow.Bamler.Structure.Prop173WorkingAssumptionTwo

/-! # The working assumption at `Δ = 3` from Proposition 17.3 and `Prop_eps_reg_codim_2`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex` line ~6034: in dimension four the
working assumption `Aspt_working_ass` at `Δ = 3` follows from
`Prop_eps_reg_codim_4_weaker` (Proposition 17.3) and `Prop_eps_reg_codim_2`.

At `Δ = 3`, alternative (i) asks for `n` strong coordinates, which contain `n - 1`, so
`Prop_eps_reg_codim_2` (`EpsRegCodimTwoDomainStatement`) applies; alternative (ii) asks
for scale-normalized staticity and `n - 2 = 2` strong coordinates, which is the
every-scale form of Proposition 17.3 (`TwoSplitStaticRadiusBoundAllScales`). This file
only composes these; both inputs are hypotheses here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Working assumption at `Δ = 3`** in dimension four, from the every-scale
two-split static radius bound and the domain-correct codimension-two ε-regularity. -/
theorem workingAssumptionThree_of_allScales_of_codimTwo (hdim : Module.finrank ℝ E = 4)
    (h17 : ∀ A : ℝ, TwoSplitStaticRadiusBoundAllScales.{u} E A)
    (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E) :
    WorkingAssumptionStatement.{u} E 3 := by
  intro Y
  obtain ⟨η₀, hη₀, hstatic⟩ := h17 Y
  obtain ⟨ε₀, hε₀, hsplit⟩ := hCodim2 Y
  refine ⟨min η₀ ε₀, lt_min hη₀ hε₀, fun ε hε X r hr hstart hdom hN halt => ?_⟩
  have hεη : ε ∈ Ioc 0 η₀ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hεε : ε ∈ Ioc 0 ε₀ := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  rcases halt with h | ⟨hst, h⟩
  · exact hsplit ε hεε X r hr hstart hdom hN (h.mono_dimension (by push_cast; omega))
  · exact hstatic ε hεη X r hr hstart hN (h.mono_dimension (by rw [hdim]; norm_num)) hst

/-- **Working assumption at `Δ = 3`** from Proposition 17.3 itself. -/
theorem workingAssumptionThree_of_prop173 (hdim : Module.finrank ℝ E = 4)
    (h : Prop173Statement.{u} E) (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E) :
    WorkingAssumptionStatement.{u} E 3 :=
  workingAssumptionThree_of_allScales_of_codimTwo hdim
    (twoSplitStaticRadiusBoundAllScales_of_prop173 h hdim) hCodim2

end RicciFlow.Bamler.Structure
