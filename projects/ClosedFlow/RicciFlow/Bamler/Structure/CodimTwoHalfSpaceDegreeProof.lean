/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.ModTwoDegreeConstant
import RicciFlow.Analysis.Manifold.ImageVolumeBound
import RicciFlow.Bamler.Structure.CodimTwoHalfSpaceDegree
import RicciFlow.Bamler.Structure.CodimTwoFlatLimitScalarGeneric

/-! # The half-space degree child of Proposition 16.1, discharged

Bamler III, arXiv:2009.03243v2, `Prop_eps_reg_codim_2` (TeX lines 5947–5976). Both
children of `codimTwoHalfSpaceDegreeGen_of_children` are proved: the even-fibre
statement from the constancy of the mod-2 fibre parity (`modTwoDegreeConstant`) and
the image-volume bound (`smoothMapImageVolume`). Composition only.
-/

set_option autoImplicit false
universe u uE

namespace RicciFlow.Bamler.Structure

open RicciFlow.Analysis.Manifold

/-- Almost every value of a smooth map from a closed manifold to an equidimensional
half-space model has a finite fibre of even cardinality. -/
theorem smoothMapEvenFiber : SmoothMapEvenFiberStatement.{u, uE} := by
  intro E _ _ _ n k M _ _ _ _ _ hn hk φ hφ
  have : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × (Fin k → ℝ))).IsAddHaarMeasure :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  exact hφ.ae_finite_even_preimage_of_modTwoDegree modTwoDegreeConstant.{u, uE, 0} _
    (by rw [hn, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]; omega)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The half-space degree child, generic model, proved.** -/
theorem codimTwoHalfSpaceDegreeGen (n : ℕ) : CodimTwoHalfSpaceDegreeStatementGen.{u} E n :=
  codimTwoHalfSpaceDegreeGen_of_children n smoothMapEvenFiber smoothMapImageVolume

/-- **The half-space degree child, canonical frame, proved.** -/
theorem codimTwoHalfSpaceDegree (n : ℕ) : CodimTwoHalfSpaceDegreeStatement.{u} n :=
  codimTwoHalfSpaceDegree_of_children n smoothMapEvenFiber smoothMapImageVolume

/-- **`Prop_eps_reg_codim_2` on closed unit sources**, with the degree child discharged:
open in the good-region and cone-slice-limit children only. -/
theorem epsRegCodimTwoDomain_frontierGoodCone (hdim : Module.finrank ℝ E = 4)
    (hGood : CodimTwoGoodRegionStatementGen.{u} E 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} E 4) :
    EpsRegCodimTwoDomainStatement.{u} E :=
  epsRegCodimTwoDomain_frontierGen' hdim hGood hConeLimG (codimTwoHalfSpaceDegreeGen 4)

end RicciFlow.Bamler.Structure
