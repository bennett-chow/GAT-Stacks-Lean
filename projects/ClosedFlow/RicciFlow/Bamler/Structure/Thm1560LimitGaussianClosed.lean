/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560StarLowerBound
import RicciFlow.Bamler.Structure.Thm1560GaussGoodChildrenProof
import RicciFlow.Bamler.Structure.Thm1560RowSlabGaussianProof
import RicciFlow.Bamler.Structure.Thm1560RowNashFloorProof

/-! # Theorem 15.60: the limit Gaussian upper bound over the small-scale lower bound alone

Bamler III, arXiv:2009.03243v2, Lemma 15.9(a) (`Lem_limit_HK_bound`, l.4640–4666), on limit
rows. The good-time route (`thm1560LimitGaussianUpper_of_goodLowerBound`) with every child
discharged: the slab Gaussian (`limitRowSlabGaussian`), the Nash floors
(`thm1560RowNashFloor`, `thm1560RowNashFloorPStar`), the chart kernel concentration
(`thm1560ChartKernelConcentration`) and the good-time kernel transport
(`thm1560KernelTransportGood`). Only `ℛ ⊆ ℛ*` remains, through the primed small-scale Nash
lower bound.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The limit Gaussian upper bound over the small-scale Nash lower bound alone.** -/
theorem thm1560LimitGaussianUpper_of_lowerBound
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E) :
    Thm1560LimitGaussianUpperStatement.{u} E :=
  thm1560LimitGaussianUpper_of_goodLowerBound (hrow := limitRowSlabGaussian) (hlow := hlow)
    (hW := thm1560KernelTransportGood) (hN := thm1560RowNashFloor)
    (hconc := thm1560ChartKernelConcentration)

/-- **The uniform (`P*`) limit Gaussian upper bound over the small-scale Nash lower bound
alone.** -/
theorem thm1560LimitGaussianUpperPStar_of_lowerBound
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E) :
    Thm1560LimitGaussianUpperPStarStatement.{u} E :=
  thm1560LimitGaussianUpperPStar_of_goodLowerBound (hrow := limitRowSlabGaussian)
    (hlow := hlow) (hW := thm1560KernelTransportGood) (hN := thm1560RowNashFloorPStar)
    (hconc := thm1560ChartKernelConcentration)

end RicciFlow.Bamler.Structure
