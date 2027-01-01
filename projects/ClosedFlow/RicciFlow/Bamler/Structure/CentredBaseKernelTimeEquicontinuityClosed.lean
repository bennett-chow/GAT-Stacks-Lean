/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelTimeEquicontinuity
import RicciFlow.Bamler.Structure.LimitRowSliceEngineProved

/-! # (β-t) Time equicontinuity of the base-pole kernels, closed

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7125 (`SYNChangeBaseConv`).

* `centredBaseKernelTimeEquicontinuityLowDim` proves the child (β-t-low)
  `CentredBaseKernelTimeEquicontinuityLowDimStatement` (`CentredBaseKernelTimeEquicontinuity.lean`)
  by showing it is vacuous: a nonempty regular chart `c` of the limit `R` of the limit rows
  `h.limitRow Y hent`, at a chart time `s < -1/2 < 0`, has dimension `dim E = 4` by the proved
  slice engine `limitRowSliceEngine` (its first clause; Bamler II Theorem 9.31 through
  `ℛ ⊆ ℛ*`, Bamler III `Cor_RRstar_RR`, the repository's `limitRowRegularStar`). So `c.dim ≠ 4`
  forces `c.Carrier` to be empty, and then no sequence `xs` in `K ⊆ c.Carrier` exists.
* `centredBaseKernelTimeEquicontinuity` is the binder-free closing theorem for
  `CentredBaseKernelTimeEquicontinuityStatement`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(β-t-low), proved (vacuous).** A nonempty regular chart of the limit at a chart time
`s < 0` has dimension `dim E = 4` (`limitRowSliceEngine`); for `c.dim ≠ 4` the chart is empty
and the conclusion holds with `η₁ = 1`. -/
theorem centredBaseKernelTimeEquicontinuityLowDim :
    CentredBaseKernelTimeEquicontinuityLowDimStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ _ c₀ q₀ hq₀ _ _ _
    c hc4 s hs hs' _ K _ κ' _
  by_cases hne : Nonempty c.Carrier
  · exact absurd (((limitRowSliceEngine Y (h.limitRow Y hent)
      (h.limitRow_tolerance_tendsto Y hent) φ R C hlim c s hs (by linarith)).1 hne).trans
      hdim) hc4
  · exact ⟨1, one_pos, fun _ _ xs _ _ _ _ _ _ => absurd ⟨xs 0⟩ hne⟩

/-- **(β-t), closed.** `CentredBaseKernelTimeEquicontinuityStatement` with no open children. -/
theorem centredBaseKernelTimeEquicontinuity :
    CentredBaseKernelTimeEquicontinuityStatement.{u} E :=
  centredBaseKernelTimeEquicontinuity_of_lowDim centredBaseKernelTimeEquicontinuityLowDim

end RicciFlow.Bamler.Structure
