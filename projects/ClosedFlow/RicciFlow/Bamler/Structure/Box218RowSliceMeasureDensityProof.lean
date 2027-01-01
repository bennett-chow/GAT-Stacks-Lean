/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218RowSliceDefectContinuityProof
import RicciFlow.Bamler.Structure.Box218RowPerelmanWDerivSplit
import RicciFlow.Analysis.Heat.EvolvingHeatPDEConjugate
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityContinuity
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

/-! # Box 2.18, child (F-m-ρ): the row slice measures have jointly measurable densities

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18 (l.746–772), via Theorem 15.69
(l.5581), proof second paragraph (l.5607–5614).

* `box218Row_probability_eq_withDensity`: for `t < s` in `(-T_i, 0)`, reproduction from time `s`
  gives `μ_{i,t} = vₛ(t, ·) dg_{i,t}` with `vₛ(t, z) = ∫ K_i(y, s; z, t) dμ_{i,s}(y)`
  (`metricFlowOfRicciFlowOn_kernel`, `timeKernel_comp_eq_withDensity_conjugateKernelDensity`).
* `box218RowSliceMeasureDensity`: (F-m-ρ) `Box218RowSliceMeasureDensityStatement`, with
  `ν = dg_{i,s}` and `w = ρ vₛ` on `((-T_i, 0) ∩ (-∞, s)) × M_i`, `0` off it, where `ρ` is the
  volume density of `g_{i,t}` against `g_{i,s}`. Both factors are jointly continuous on the open
  window (`riemannianVolumeDensity_family_continuousOn`,
  `isConjugateHeatOn_conjugateKernelDensity`), so `w` is measurable.
* `box218RowDensityMeasure`: J482's child (Wb-1) `Box218RowDensityMeasureStatement`, the case
  `s = -σ/2`, `t = -σ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff NNReal ENNReal

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}

/-- **Reproduction density of a row.** For `t < s` in `(-T_i, 0)`,
`μ_{i,t} = (∫ K_i(y, s; ·, t) dμ_{i,s}(y)) dg_{i,t}`. -/
theorem box218Row_probability_eq_withDensity (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ)
    {t s : ℝ} (ht : t ∈ limitTimes (L.toSmoothSeq.T i))
    (hs : s ∈ limitTimes (L.toSmoothSeq.T i)) (hts : t < s) :
    (ProbabilityMeasure.toMeasure ((L.toSmoothSeq.μ i).probability ⟨t, ht⟩) :
        Measure (L.toSmoothSeq.M i)) =
      (riemannianVolumeMeasure (𝓡 n) (L.toSmoothSeq.M i) (L.g i t)).withDensity
        fun z => ENNReal.ofReal (∫ y : (L.toSmoothSeq.rowFlow i).Slice ⟨s, hs⟩, L.K i y s z t
          ∂((L.toSmoothSeq.μ i).probability ⟨s, hs⟩ : Measure _)) := by
  have := borelSpace_borelOf (L.toSmoothSeq.M i)
  have : ∀ r, IsFiniteMeasure (sliceVolume (L.toSmoothSeq.g i) r) := fun r =>
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hK : IsEvolvingHeatKernel (L.toSmoothSeq.g i) t s (L.toSmoothSeq.K i) :=
    L.toSmoothSeq.isKernel i t s hts ((limitTimes_ordConnected _).out ht hs)
  have : IsProbabilityMeasure (ProbabilityMeasure.toMeasure
      ((L.toSmoothSeq.μ i).probability ⟨s, hs⟩) : Measure (L.toSmoothSeq.M i)) :=
    ((L.toSmoothSeq.μ i).probability ⟨s, hs⟩).prop
  have hker : ∀ p : L.toSmoothSeq.M i,
      (L.toSmoothSeq.rowFlow i).kernel ⟨t, ht⟩ ⟨s, hs⟩ hts.le p =
        timeKernel (sliceVolume (L.toSmoothSeq.g i)) (L.toSmoothSeq.K i) t s p := by
    intro p
    rw [metricFlowOfRicciFlowOn_kernel, conjugateKernelMeasure_of_lt _ _ hts,
      timeKernel_eq_withDensity hK le_rfl hts le_rfl]
  calc (ProbabilityMeasure.toMeasure ((L.toSmoothSeq.μ i).probability ⟨t, ht⟩) :
        Measure (L.toSmoothSeq.M i))
      = timeKernel (sliceVolume (L.toSmoothSeq.g i)) (L.toSmoothSeq.K i) t s ∘ₘ
          (ProbabilityMeasure.toMeasure ((L.toSmoothSeq.μ i).probability ⟨s, hs⟩) :
            Measure (L.toSmoothSeq.M i)) := by
        exact ((L.toSmoothSeq.μ i).reproduction ⟨t, ht⟩ ⟨s, hs⟩ hts.le).trans
          (congrArg _ (funext hker))
    _ = _ := timeKernel_comp_eq_withDensity_conjugateKernelDensity hK le_rfl hts le_rfl _

/-- **(Wb-1) `Box218RowDensityMeasureStatement`** (J482): `μ_{i,-σ} = uᵢ(σ, ·) dg_{i,-σ}`,
reproduction from `-σ/2`. -/
theorem box218RowDensityMeasure : Box218RowDensityMeasureStatement := by
  intro n _ Y₀ τ₀ Tinf L i σ hσ
  have h1 := neg_mem_limitTimes_of_rowTau hσ
  have h2 := neg_div_two_mem_limitTimes_of_rowTau hσ
  refine (box218Row_probability_eq_withDensity L i h1 h2 (by linarith [hσ.1])).trans ?_
  congr 1
  funext z
  rw [box218RowDensity, dite_eq_left ⟨h1, h2⟩]

/-- **(F-m-ρ) `Box218RowSliceMeasureDensityStatement`**: `ν = dg_{i,s}` and
`w(t, p) = ρ(t, p) vₛ(t, p)` on `((-T_i, 0) ∩ (-∞, s)) × M_i`, `0` off it. -/
theorem box218RowSliceMeasureDensity : Box218RowSliceMeasureDensityStatement := by
  classical
  intro n _ Y₀ τ₀ Tinf L i s hs0
  have := borelSpace_borelOf (L.toSmoothSeq.M i)
  by_cases hsT : s ∈ limitTimes (L.toSmoothSeq.T i)
  swap
  · refine ⟨0, 0, inferInstance, measurable_const, fun t ht hts => absurd ?_ hsT⟩
    exact ⟨hs0, (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt ht.2⟩
  have : IsProbabilityMeasure (ProbabilityMeasure.toMeasure
      ((L.toSmoothSeq.μ i).probability ⟨s, hsT⟩) : Measure (L.toSmoothSeq.M i)) :=
    ((L.toSmoothSeq.μ i).probability ⟨s, hsT⟩).prop
  set μs : Measure (L.toSmoothSeq.M i) := ProbabilityMeasure.toMeasure
    ((L.toSmoothSeq.μ i).probability ⟨s, hsT⟩) with hμs
  set U : Set ℝ := limitTimes (L.toSmoothSeq.T i) ∩ Iio s with hU
  set F : ℝ × L.toSmoothSeq.M i → ℝ := fun q =>
    riemannianVolumeDensity (L.g i s) (L.g i q.1) q.2 *
      conjugateKernelDensity (L.K i) μs s q.1 q.2 with hF
  refine ⟨riemannianVolumeMeasure (𝓡 n) (L.toSmoothSeq.M i) (L.g i s),
    (U ×ˢ (univ : Set (L.toSmoothSeq.M i))).indicator (fun q => ENNReal.ofReal (F q)),
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _, ?_, fun t ht hts => ?_⟩
  · have hUo : IsOpen U := (isOpen_limitTimes_fm _).inter isOpen_Iio
    have hc : ContinuousOn (fun q => ENNReal.ofReal (F q))
        (U ×ˢ (univ : Set (L.toSmoothSeq.M i))) := by
      rintro ⟨t, p⟩ ⟨htU, -⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo t htU
      have hab : Icc (t - ε / 2) (t + ε / 2) ⊆ U := fun x hx => hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2])
      have ha : t - ε / 2 ∈ U := hab ⟨le_rfl, by linarith⟩
      have hb : t + ε / 2 ∈ U := hab ⟨by linarith, le_rfl⟩
      have hIcc : Icc (t - ε / 2) (t + ε / 2) ⊆ limitTimes (L.toSmoothSeq.T i) :=
        hab.trans inter_subset_left
      have hgs := (L.toSmoothSeq.isRicciFlowOn i).metric_local_extension.mono hIcc
      have hρ := riemannianVolumeDensity_family_continuousOn (L.g i s) (L.g i) fun α j k =>
        (chartGramMatrix_joint_contMDiffOn (L.g i) (Icc _ _) hgs.contMDiffOn α j k).continuousOn
      have hK : IsEvolvingHeatKernel (L.toSmoothSeq.g i) (t - ε / 2) s (L.toSmoothSeq.K i) :=
        L.toSmoothSeq.isKernel i _ s (show t - ε / 2 < s from ha.2)
          ((limitTimes_ordConnected _).out ha.1 hsT)
      have hV := (isConjugateHeatOn_conjugateKernelDensity hK μs le_rfl hb.2 le_rfl).jointCont
      have hnhd : Icc (t - ε / 2) (t + ε / 2) ×ˢ (univ : Set (L.toSmoothSeq.M i)) ∈ 𝓝 (t, p) :=
        prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) univ_mem
      exact (ENNReal.continuous_ofReal.continuousAt.comp
        ((hρ.mul hV).continuousAt hnhd)).continuousWithinAt
    rw [← piecewise_eq_indicator]
    exact hc.measurable_piecewise continuousOn_const (hUo.prod isOpen_univ).measurableSet
  · have hK : IsEvolvingHeatKernel (L.toSmoothSeq.g i) t s (L.toSmoothSeq.K i) :=
      L.toSmoothSeq.isKernel i t s hts ((limitTimes_ordConnected _).out ht hsT)
    have hρm : Measurable fun p => ENNReal.ofReal (riemannianVolumeDensity (L.g i s) (L.g i t) p) :=
      ENNReal.measurable_ofReal.comp
        (riemannianVolumeDensity_contMDiff (L.g i s) (L.g i t)).continuous.measurable
    have hVm : Measurable fun p => ENNReal.ofReal (conjugateKernelDensity (L.K i) μs s t p) :=
      ENNReal.measurable_ofReal.comp
        ((isConjugateHeatOn_conjugateKernelDensity hK μs le_rfl hts le_rfl).sliceSmooth t
          ⟨le_rfl, le_rfl⟩).continuous.measurable
    refine (box218Row_probability_eq_withDensity L i ht hsT hts).trans ?_
    rw [riemannianVolumeMeasure_eq_withDensity (L.g i s) (L.g i t)]
    refine (withDensity_mul _ hρm hVm).symm.trans ?_
    congr 1
    funext p
    have hp : ((t, p) : ℝ × L.toSmoothSeq.M i) ∈ U ×ˢ (univ : Set (L.toSmoothSeq.M i)) :=
      ⟨⟨ht, hts⟩, trivial⟩
    rw [indicator_of_mem hp, Pi.mul_apply, hF,
      ENNReal.ofReal_mul (riemannianVolumeDensity_pos _ _ _).le]

end RicciFlow.Bamler.Structure
