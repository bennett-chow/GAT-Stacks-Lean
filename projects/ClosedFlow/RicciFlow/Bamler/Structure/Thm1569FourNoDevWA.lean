/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RiemannianChartJacobianPointwiseProof
import RicciFlow.Bamler.Structure.Thm1569ScalarChartClosedAndMap
import RicciFlow.Bamler.Structure.Thm1569TensorSplit
import RicciFlow.Bamler.Structure.Thm1569HcutClosedAndNashFloor
import RicciFlow.Bamler.Structure.Box218ConeALEAssembledV2

/-! # Theorem 15.69 at `Δ = 4` without `hDevWA` (J697)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581). Composition only.

## Closed here

* (Sc-i-w) `thm1569ChartSliceWeights`, (Sc-2) `thm1569ScalarLimitPassage`: J678's closers over
  (w3b-loc) with the proved `riemannianChartJacobianImageLocal` (J686).
* `hS` over CSR`(n, 3)` alone: `thm1569Scalar_of_csrThree`.

## CSR at the dimension of `E` only

`Thm1569Statement E n Δ` assumes `finrank E = n` and CSR`(n, Δ)` (Assumption 15.6). Inside
Theorem 15.69, CSR enters `hA`, `hS` and (T-1) of `hT` only through the pole singular-slice
nullity, and there only at `n = finrank E` (`Thm1569PoleTopSingularNullProof.lean:106`). The
closers below are the proved closers over CSR`(n, 3)` with the binder
`∀ n [NeZero n], CSR n 3` replaced by `CSR (finrank E) 3`; their proofs are the original ones.
`thm1569'_of_children_internalCSR` lowers the statement's own CSR`(n, Δ)` to `Δ = 3`
(`CanonicalSplittingRegularity.mono_delta`, `3 ≤ Δ`) and feeds it to `hA`, `hS` and (T-1).
The statements `Thm1569PoleTopSingularNullStatement` and `Thm1569PoleNashConvergenceStatement`
occur only as conclusions of the two proved closers over CSR`(finrank E, 3)`.

## Top theorems (Δ = 4, every dimension)

* `thm1569_four_coneALE_noCSR`: over `hT`, `hK`, `hP`, `hEnd` only.
* `thm1569_four_coneALE_noCSR_children`: over (T-1a) `Thm1569RowTensorBandStatement`, (T-2)
  `Thm1569TensorLimitPassageStatement`, `hK`, `hP` and (ER-fwd)
  `Thm1569SlabRadiusForwardExistenceStatement'`; `hT` and `hEnd` are composed from them with the
  statement's own CSR (J689's `hT` closer needs CSR in every dimension; this one does not).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Bamler.Entropy
open scoped Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure

section Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Task 1: (Sc-i-w), (Sc-2) and `hS` over CSR`(n, 3)` alone -/

variable (E) in
/-- **(Sc-i-w) CLOSED**: `thm1569ChartSliceWeights_of_imageLocal` with the proved (w3b-loc). -/
theorem thm1569ChartSliceWeights : Thm1569ChartSliceWeightsStatement.{u} E :=
  thm1569ChartSliceWeights_of_imageLocal E (riemannianChartJacobianImageLocal E)

variable (E) in
/-- **(Sc-2) CLOSED**: `thm1569ScalarLimitPassage_of_imageLocal` with the proved (w3b-loc). -/
theorem thm1569ScalarLimitPassage : Thm1569ScalarLimitPassageStatement.{u} E :=
  thm1569ScalarLimitPassage_of_imageLocal E (riemannianChartJacobianImageLocal E)

variable (E) in
/-- **Theorem 15.69 `hS` over CSR`(n, 3)` alone**. -/
theorem thm1569Scalar_of_csrThree
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{u} n 3) :
    Thm1569ScalarStatement.{u} E :=
  thm1569Scalar_of_csrThree_imageLocal E hcsr (riemannianChartJacobianImageLocal E)

/-! ## The pole closers over CSR at `finrank E` -/

variable (E) in
/-- **The pole singular-slice nullity over CSR`(finrank E, 3)`**: the proof of
`thm1569PoleTopSingularNull_of_nullSliceEvery`, which uses its CSR binder only at
`finrank E`, with Theorem 15.28(b) the proved `thm1528NullSliceEvery`. -/
theorem thm1569PoleTopSingularNull_of_csrThreeAt
    (hcsr : CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 3) :
    Thm1569PoleTopSingularNullStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ _ a ha M _ x hx r hr hbase
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hneg : (x.time : ℝ) - r ^ 2 < 0 := by rw [hx]; linarith
  have hts : (⟨(x.time : ℝ) - r ^ 2, hbase.2⟩ : R.times) < ⟨x.time, x.time.2.2⟩ := by
    change (x.time : ℝ) - r ^ 2 < x.time
    linarith
  have h0 := box216_singularSlice_null_of_nullEvery thm1528NullSliceEvery rfl
    hcsr le_rfl hlim hZ ⟨(x.time : ℝ) - r ^ 2, hbase.2⟩ hneg
    ⟨x.time, x.time.2.2⟩ hts x.point
  refine measure_mono_null ?_ h0
  intro y hy hreg
  exact hy (limitRowTopWindowPoint_mem_regularPart Z φ R hZ.2.1 M ha _ hreg)

variable (E) in
/-- **The pole Nash convergence over CSR`(finrank E, 3)`** (radius transfer from the proved
`nashTransferCore'`). -/
theorem thm1569PoleNashConvergence_of_csrThreeAt
    (hcsr : CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 3) :
    Thm1569PoleNashConvergenceStatement.{u} E :=
  thm1569PoleNashConvergence_of_poleSingularNull E
    (thm1569PoleTopSingularNull_of_csrThreeAt E hcsr)

variable (E) in
/-- **`hA` over CSR`(finrank E, 3)`**. -/
theorem thm1569SelfsimilarConstant_of_csrThreeAt
    (hcsr : CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 3) :
    Thm1569SelfsimilarConstantStatement.{u} E :=
  thm1569SelfsimilarConstant_of_pole (thm1569PoleNashConvergence_of_csrThreeAt E hcsr)

variable (E) in
/-- **`hS` over CSR`(finrank E, 3)`**: (Sc-1a) and (Sc-2) proved. -/
theorem thm1569Scalar_of_csrThreeAt
    (hcsr : CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 3) :
    Thm1569ScalarStatement.{u} E :=
  thm1569Scalar_of_leaves (thm1569PoleNashConvergence_of_csrThreeAt E hcsr)
    thm1569RowWEntropyOfNash (thm1569ScalarLimitPassage E)

variable (E) in
/-- **(T-1) over CSR`(finrank E, 3)` and (T-1a)**: the proof of
`thm1569RowTensorL2_of_csrThree` with the pole Nash convergence at `finrank E`. -/
theorem thm1569RowTensorL2_of_csrThreeAt
    (hcsr : CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 3)
    (hband : Thm1569RowTensorBandStatement.{u} E) :
    Thm1569RowTensorL2Statement.{u} E := by
  intro _ Y Z hlim φ R C hZ hW x₀ hx₀ W hB a b ha hab
  have hpole := thm1569PoleNashConvergence_of_csrThreeAt E hcsr
  have htol : Tendsto (fun k => (Z (φ k)).tolerance) atTop (𝓝 0) :=
    hlim.comp hZ.1.tendsto_atTop
  have hN : ∀ τ : ℝ, 0 < τ → Tendsto (fun k => pointedNashEntropy (Z (φ k)).S.base.metric
      (Z (φ k)).K ((Z (φ k)).T - τ) (Z (φ k)).T (Z (φ k)).p) atTop (𝓝 W) := by
    intro τ hτ
    have h := hpole Y Z hlim φ R C hZ hW x₀ hx₀ τ hτ
    rwa [hB τ hτ] at h
  have hWent := thm1569RowWEntropyOfNash (E := E) Y (fun k => Z (φ k)) htol W hN
  have hconv : ∀ τ : ℝ, 0 < τ → Tendsto (fun k => densityWEntropy
      ((Z (φ k)).S.base.metric ((Z (φ k)).T - τ)) τ
      (fun x => (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T x ((Z (φ k)).T - τ))) atTop (𝓝 W) := by
    intro τ hτ
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hδ : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
    have hmem : τ ∈ Icc (min (ε / 2) (1 / 2) * τ) τ :=
      ⟨mul_le_of_le_one_left hτ.le (by linarith [min_le_right (ε / 2) (1 / 2 : ℝ)]), le_rfl⟩
    filter_upwards [hWent τ hτ (min (ε / 2) (1 / 2)) hδ] with k hk
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hk τ hmem) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
  have hup : Tendsto (fun k => ENNReal.ofReal
      (densityWEntropy ((Z (φ k)).S.base.metric ((Z (φ k)).T - a)) a
          (fun x => (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T x ((Z (φ k)).T - a)) -
        densityWEntropy ((Z (φ k)).S.base.metric ((Z (φ k)).T - b)) b
          (fun x => (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T x ((Z (φ k)).T - b))))
      atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto (W - W)).comp
      ((hconv a ha).sub (hconv b (ha.trans_le hab)))
    rwa [sub_self, ENNReal.ofReal_zero] at h
  have hslab := thm1569_eventually_slab htol (show 0 < 2 * b by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hslab] with k hk
  exact hband Y (Z (φ k)) a b ha hab hk

variable (E) in
/-- **`hT` over CSR`(finrank E, 3)`, (T-1a) and (T-2)**: (T-3) `thm1569SolitonEq_of_frame`. -/
theorem thm1569Tensor_of_csrThreeAt_children
    (hcsr : CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 3)
    (hband : Thm1569RowTensorBandStatement.{u} E)
    (hpass : Thm1569TensorLimitPassageStatement.{u} E) :
    Thm1569TensorStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hW x₀ hx₀ W hB
  exact thm1569SolitonEq_of_frame (hpass Y Z hlim φ R C hZ hW x₀ hx₀
    (thm1569RowTensorL2_of_csrThreeAt E hcsr hband Y Z hlim φ R C hZ hW x₀ hx₀ W hB))

/-! ## Primed closers taking CSR from the statement -/

/-- **Theorem 15.69 over its children, `hA` and `hS` discharged by the statement's own
CSR`(n, Δ)`** (`3 ≤ Δ`, lowered to `Δ = 3` by `mono_delta`). Sibling of `thm1569'_of_children`. -/
theorem thm1569'_of_children_internalCSR {n Δ : ℕ} (h3 : 3 ≤ Δ)
    (hT : Thm1569TensorStatement.{u} E)
    (hK : Thm1569KernelStatement.{u} E)
    (hV : Thm1569CompletenessStatement'.{u} E n Δ)
    (hP : Thm1569StructureStatement.{u} E n Δ) :
    Thm1569Statement.{u} E n Δ := by
  intro _ hn hΔ
  have hcsr3 : CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 3 :=
    hn ▸ hΔ.mono_delta h3
  exact thm1569'_of_children (thm1569SelfsimilarConstant_of_csrThreeAt E hcsr3) hT
    (thm1569Scalar_of_csrThreeAt E hcsr3) hK hV hP hn hΔ

/-- **As `thm1569'_of_children_internalCSR`, with `hT` over (T-1a) and (T-2)**: (T-1) also takes
the statement's own CSR. -/
theorem thm1569'_of_tensorChildren_internalCSR {n Δ : ℕ} (h3 : 3 ≤ Δ)
    (hband : Thm1569RowTensorBandStatement.{u} E)
    (hpass : Thm1569TensorLimitPassageStatement.{u} E)
    (hK : Thm1569KernelStatement.{u} E)
    (hV : Thm1569CompletenessStatement'.{u} E n Δ)
    (hP : Thm1569StructureStatement.{u} E n Δ) :
    Thm1569Statement.{u} E n Δ := by
  intro _ hn hΔ
  have hcsr3 : CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 3 :=
    hn ▸ hΔ.mono_delta h3
  exact thm1569'_of_children (thm1569SelfsimilarConstant_of_csrThreeAt E hcsr3)
    (thm1569Tensor_of_csrThreeAt_children E hcsr3 hband hpass)
    (thm1569Scalar_of_csrThreeAt E hcsr3) hK hV hP hn hΔ

variable (E) in
/-- **The primed completeness child at `Δ = 4` over `hEnd` alone**: Theorem 15.28(a),(b)
(`thm1528Cover_four`), `hcut` (`thm1569LimitCutoff'_four`), `hmass` (over the proved
`hMetricLe`, `hE2`), `hTr` (`hMap`, `hPot`, `hMeas`, `hKer`, `hVol` proved) and
`nashTransferCore'`. -/
theorem thm1569Completeness'_four_of_endpointLimit {n : ℕ}
    (hEnd : Thm1569EndpointLimitStatement'.{u} E n 4) :
    Thm1569CompletenessStatement'.{u} E n 4 :=
  thm1569Completeness'_of_leaves thm1528Cover_four thm1569LimitCutoff'_four
    (thm1569BackwardCutoffMass'_coneALE (thm1569FlowBoxForwardMetricLe'_proved E)
      riemannianEDistLocallyNonexpandingOfMetricLe)
    (thm1569SurvivorTransport'_of_children (thm1569SurvivorFlowMap' E)
      (thm1569DilationPotential' E)
      (thm1569SurvivorMeasureTransport'_of_children (thm1569SurvivorFlowMeasurable' E)
        thm1569SurvivorKernelScaling' (thm1569SurvivorVolumeTransport' E)))
    hEnd nashTransferCore'

/-- **Theorem 15.69 at `Δ = 4` over `hT`, `hK`, `hP`, `hEnd` only** (no CSR binder). -/
theorem thm1569_four_noDevWA {n : ℕ}
    (hT : Thm1569TensorStatement.{u} E)
    (hK : Thm1569KernelStatement.{u} E)
    (hP : Thm1569StructureStatement.{u} E n 4)
    (hEnd : Thm1569EndpointLimitStatement'.{u} E n 4) :
    Thm1569Statement.{u} E n 4 :=
  thm1569'_of_children_internalCSR (by norm_num) hT hK
    (thm1569Completeness'_four_of_endpointLimit E hEnd) hP

/-- **Theorem 15.69 at `Δ = 4` over (T-1a), (T-2), `hK`, `hP` and (ER-fwd)** (no CSR binder). -/
theorem thm1569_four_noDevWA_children {n : ℕ}
    (hband : Thm1569RowTensorBandStatement.{u} E)
    (hpass : Thm1569TensorLimitPassageStatement.{u} E)
    (hK : Thm1569KernelStatement.{u} E)
    (hP : Thm1569StructureStatement.{u} E n 4)
    (hF : Thm1569SlabRadiusForwardExistenceStatement'.{u} E n 4) :
    Thm1569Statement.{u} E n 4 :=
  thm1569'_of_tensorChildren_internalCSR (by norm_num) hband hpass hK
    (thm1569Completeness'_four_of_endpointLimit E
      (thm1569EndpointLimit'_of_forwardExistence hF)) hP

end Generic

/-! ## Box 2.18 binder shape -/

/-- **Theorem 15.69 at `Δ = 4` in every dimension over `hT`, `hK`, `hP`, `hEnd` only.** Sibling
of `thm1569_four_coneALE` without `hcsr3` (and without `hS`, `hcut`, `hMetricLe`, `hE2`, `hMap`,
`hPot`, `hMeas`, `hKer`, `hVol`, all discharged). -/
theorem thm1569_four_coneALE_noCSR
    (hT : ∀ (n : ℕ) [NeZero n], Thm1569TensorStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hEnd : ∀ (n : ℕ) [NeZero n],
      Thm1569EndpointLimitStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4) :
    ∀ (n : ℕ) [NeZero n], Thm1569Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  fun n _ => thm1569_four_noDevWA (hT n) (hK n) (hP n) (hEnd n)

/-- **Theorem 15.69 at `Δ = 4` in every dimension over (T-1a), (T-2), `hK`, `hP`, (ER-fwd).** -/
theorem thm1569_four_coneALE_noCSR_children
    (hband : ∀ (n : ℕ) [NeZero n],
      Thm1569RowTensorBandStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hpass : ∀ (n : ℕ) [NeZero n],
      Thm1569TensorLimitPassageStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hF : ∀ (n : ℕ) [NeZero n],
      Thm1569SlabRadiusForwardExistenceStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4) :
    ∀ (n : ℕ) [NeZero n], Thm1569Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  fun n _ => thm1569_four_noDevWA_children (hband n) (hpass n) (hK n) (hP n) (hF n)

end RicciFlow.Bamler.Structure
