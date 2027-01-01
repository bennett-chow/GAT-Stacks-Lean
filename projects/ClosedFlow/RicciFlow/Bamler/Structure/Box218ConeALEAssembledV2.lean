/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ConeALEAssembled
import RicciFlow.Bamler.Structure.Thm1569SurvivorChartBoxProof
import RicciFlow.Bamler.Structure.Thm1569DilationKernelDerivProof
import RicciFlow.Analysis.Manifold.RiemannianVolumeHomothetyImageProof

/-! # Boxes 2.18 and 2.18(e): assembly sweep, second pass (job J587, 2026-12-09)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18 (ConeALE inputs #9, #10) and,
for `hVol`, the proof of Theorem 15.69 (TeX l.5722–5724). Composition only; no new mathematics.

* `hVol` `Thm1569SurvivorVolumeTransportStatement'` is proved here
  (`thm1569SurvivorVolumeTransport'`): `thm1569SurvivorVolumeTransport'_of_local` over
  `thm1569SurvivorVolumeLocal'_of_children` with (L-1) `thm1569SurvivorChartBox'` (J574) and
  (L-2) `RicciFlow.Analysis.Manifold.riemannianVolumeHomothetyImage` (J572).
* `hMap` by `thm1569SurvivorFlowMap'` (J563), `hPot` by `thm1569DilationPotential'` (J569),
  `hKer` by `thm1569SurvivorKernelScaling'` (J552).

`bamStruct_thm_2_18_coneALE''` and `bamStruct_thm_2_18e_coneALE''` are
`bamStruct_thm_2_18_coneALE'` / `bamStruct_thm_2_18e_coneALE'` (`Box218ConeALEAssembled.lean`)
with these four binders discharged: 15 and 21 binders remain (were 19 and 25).

## Remaining open hypotheses

`hDevWA`, `hT`, `hS`, `hK`, `hP`, `hcut`, `hEnd`, `h218W`, `hR2`, `hib`, `hdiam`, `hstruct`,
`htan`, `hrigid`, `hchart`; for 2.18(e) also `hex`, `hTFcone`, `hiso`, `hD`, `hF`, `hSt`. None of
their Statements has an unconditional closer in `lean/RicciFlow` at this commit.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **`hVol` of Theorem 15.69, PROVED** (child (iii), the survivor volume transport):
`thm1569SurvivorVolumeTransport'_of_local` over the local statement, itself closed by
`thm1569SurvivorVolumeLocal'_of_children` over (L-1) `thm1569SurvivorChartBox'` and (L-2)
`riemannianVolumeHomothetyImage`. -/
theorem thm1569SurvivorVolumeTransport' {n Δ : ℕ} :
    Thm1569SurvivorVolumeTransportStatement'.{u} E n Δ :=
  thm1569SurvivorVolumeTransport'_of_local
    (thm1569SurvivorVolumeLocal'_of_children E (thm1569SurvivorChartBox' E)
      RicciFlow.Analysis.Manifold.riemannianVolumeHomothetyImage)

/-- **ConeALE input #9, `bamStruct_thm_2_18`, over its remaining open hypotheses.**
`bamStruct_thm_2_18_coneALE'` with `hMap` (`thm1569SurvivorFlowMap'`), `hPot`
(`thm1569DilationPotential'`), `hKer` (`thm1569SurvivorKernelScaling'`) and `hVol`
(`thm1569SurvivorVolumeTransport'`) discharged; 15 binders. -/
theorem bamStruct_thm_2_18_coneALE''
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hT : ∀ (n : ℕ) [NeZero n], Thm1569TensorStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ (n : ℕ) [NeZero n], Thm1569ScalarStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hcut : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitCutoffStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hEnd : ∀ (n : ℕ) [NeZero n],
      Thm1569EndpointLimitStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (h218W : Box218SolitonWindowStatement)
    (hR2 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleTransportStatement n)
    (hib : SingularSliceTimeTransportStatement) (hdiam : SingularSlicePStarDiamStatement)
    (hstruct : Box218RegularStructureStatement) (htan : Box218TangentConeStatement)
    (hrigid : Box218ConeOfScalarZeroStatement) (hchart : Box218OrbifoldChartStatement) :
    BamStructBoxes.bamStruct_thm_2_18_Statement :=
  bamStruct_thm_2_18_coneALE' hDevWA hT hS hK hP hcut
    (fun n _ => thm1569SurvivorFlowMap' (EuclideanSpace ℝ (Fin n)))
    (fun n _ => thm1569DilationPotential' (EuclideanSpace ℝ (Fin n)))
    (fun _ _ => thm1569SurvivorKernelScaling')
    (fun n _ => thm1569SurvivorVolumeTransport' (EuclideanSpace ℝ (Fin n)))
    hEnd h218W hR2 hib hdiam hstruct htan hrigid hchart

/-- **ConeALE input #10, `bamStruct_thm_2_18e`, over its remaining open hypotheses.**
`bamStruct_thm_2_18e_coneALE'` with `hMap`, `hPot`, `hKer`, `hVol` discharged as in
`bamStruct_thm_2_18_coneALE''`; 21 binders. -/
theorem bamStruct_thm_2_18e_coneALE''
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hT : ∀ (n : ℕ) [NeZero n], Thm1569TensorStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ (n : ℕ) [NeZero n], Thm1569ScalarStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hcut : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitCutoffStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hEnd : ∀ (n : ℕ) [NeZero n],
      Thm1569EndpointLimitStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (h218W : Box218SolitonWindowStatement)
    (hR2 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleTransportStatement n)
    (hib : SingularSliceTimeTransportStatement) (hdiam : SingularSlicePStarDiamStatement)
    (hstruct : Box218RegularStructureStatement) (htan : Box218TangentConeStatement)
    (hrigid : Box218ConeOfScalarZeroStatement) (hchart : Box218OrbifoldChartStatement)
    (hex : Box218TFExistsStatement) (hTFcone : Box218TFStaticConeStatement)
    (hiso : Box218TFSliceIsoStatement) (hD : TFDiagonalRowsScalarL1Statement)
    (hF : RowScalarL1ScalarFlatStatement) (hSt : Box218ScalarTightStatement) :
    BamStructBoxes.bamStruct_thm_2_18e_Statement :=
  bamStruct_thm_2_18e_coneALE' hDevWA hT hS hK hP hcut
    (fun n _ => thm1569SurvivorFlowMap' (EuclideanSpace ℝ (Fin n)))
    (fun n _ => thm1569DilationPotential' (EuclideanSpace ℝ (Fin n)))
    (fun _ _ => thm1569SurvivorKernelScaling')
    (fun n _ => thm1569SurvivorVolumeTransport' (EuclideanSpace ℝ (Fin n)))
    hEnd h218W hR2 hib hdiam hstruct htan hrigid hchart hex hTFcone hiso hD hF hSt

end RicciFlow.Bamler.Structure
