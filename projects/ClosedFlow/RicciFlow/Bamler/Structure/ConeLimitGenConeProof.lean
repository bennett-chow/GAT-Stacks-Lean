/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenConeLinkManifold
import RicciFlow.Bamler.Structure.ConeLimitGenConeFieldsCommute
import RicciFlow.Bamler.Structure.ConeLimitGenConeFlowIsometryClosed
import RicciFlow.Bamler.Structure.ConeLimitGenConeLinkMeasure
import RicciFlow.Bamler.Structure.ConeLimitGenConeOrientation
import RicciFlow.Analysis.Manifold.FlowPreservesFieldProof

/-! # Hessian ⇒ cone in dimension `n`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (lines 5742–5856), last step: the four children of
`hessianConeStructureGen_of_children` (`ConeLimitGenHessianCone`) in dimension `n`, and
hence `HessianConeStructureStatementGen E n k m` for every `n k m` (the statement itself
carries `m ≤ 3`). The mirror of `hessianConeStructure_of_commutingFlowAction`
(`ConeChartsBootstrapFourProof`), with the commuting-flow action discharged by the proved
`RicciFlow.Analysis.Manifold.FlowPreservesFieldProof.commutingFlowAction`.
-/

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 1 in dimension `n` (link and cone map), proved.** -/
theorem hessianConeChartGen_proved {n k m : ℕ} : HessianConeChartStatementGen.{u} E n k m :=
  hessianConeChart_of_childrenGen unitLinkManifoldGen
    (radialTranslationFlow_of_commutingFlowActionGen
      RicciFlow.Analysis.Manifold.FlowPreservesFieldProof.commutingFlowAction)
    coneFlowIsometryGen

/-- **Child 2 in dimension `n` (Einstein link), proved** for every link dimension. -/
theorem coneLinkEinsteinGen_proved {n k m : ℕ} : ConeLinkEinsteinStatementGen.{u} E n k m :=
  coneLinkEinsteinGen n k m

/-- **Child 3 in dimension `n` (cone measure), proved.** -/
theorem coneMeasureGen_proved {n k m : ℕ} : ConeMeasureStatementGen.{u} E n k m :=
  coneMeasureGen n k m

/-- **Child 4 in dimension `n` (link orientation), proved.** -/
theorem coneLinkOrientationGen_proved {n k m : ℕ} :
    ConeLinkOrientationStatementGen.{u} E n k m :=
  coneLinkOrientationGen

/-- **Hessian ⇒ cone in dimension `n`, proved** (sub-child 4). -/
theorem hessianConeStructureGen_proved {n k m : ℕ} :
    HessianConeStructureStatementGen.{u} E n k m :=
  hessianConeStructureGen_of_children hessianConeChartGen_proved coneLinkEinsteinGen_proved
    coneMeasureGen_proved coneLinkOrientationGen_proved

end RicciFlow.Bamler.Structure
