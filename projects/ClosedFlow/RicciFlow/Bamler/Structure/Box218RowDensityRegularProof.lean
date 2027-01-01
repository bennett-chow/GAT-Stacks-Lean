/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218RowSliceMeasureDensityProof
import RicciFlow.Bamler.Structure.RowPerelmanWDerivGenericProof

/-! # Box 2.18, child (Wb-2): the row density is a smooth conjugate heat solution

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18 (l.746–772), Perelman's
monotonicity along a row (`eq_ddt_2_NN`, l.1864–1866).

* `box218RowDensity_eq_conjugateKernelDensity`: for `-σ < s` in `(-T_i, 0)`,
  `uᵢ(σ, ·) = ∫ K_i(y, s; ·, -σ) dμ_{i,s}(y)`. Both sides are continuous densities of `μ_{i,-σ}`
  against `dg_{i,-σ}` (`box218RowDensityMeasure`, `box218Row_probability_eq_withDensity`), and the
  Riemannian volume charges every nonempty open set.
* `box218RowDensityRegular`: (Wb-2) `Box218RowDensityRegularStatement`. Near `σ₀` the base time
  `-σ₀/2` is fixed, so `uᵢ(σ, z) = V(-σ, z)` with `V` the backward evolution of `μ_{i,-σ₀/2}`,
  which solves `-∂_t V = ΔV + (1/2) tr(∂_t g) V` (`isConjugateHeatOn_conjugateKernelDensity`);
  along the Ricci flow `tr(∂_t g) = -2R`, so `∂_σ uᵢ = Δuᵢ - R uᵢ`.
* `box218RowPerelmanWDeriv`: (W-2b) `Box218RowPerelmanWDerivStatement`, from (Wb-1) (J498),
  (Wb-2) and (Wb-3) (J500).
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

/-- **The row density read from a fixed base time.** For `0 < σ < T_i` and `-σ < s` in
`(-T_i, 0)`, `uᵢ(σ, ·) = ∫ K_i(y, s; ·, -σ) dμ_{i,s}(y)`. -/
theorem box218RowDensity_eq_conjugateKernelDensity (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (i : ℕ) {σ s : ℝ} (hσ : σ ∈ box218RowTau (L.toSmoothSeq.T i))
    (hs : s ∈ limitTimes (L.toSmoothSeq.T i)) (hσs : -σ < s) :
    box218RowDensity L i σ = conjugateKernelDensity (L.K i)
      (ProbabilityMeasure.toMeasure ((L.toSmoothSeq.μ i).probability ⟨s, hs⟩) :
        Measure (L.toSmoothSeq.M i)) s (-σ) := by
  have := borelSpace_borelOf (L.toSmoothSeq.M i)
  have : IsFiniteMeasure (riemannianVolumeMeasure (𝓡 n) (L.toSmoothSeq.M i) (L.g i (-σ))) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have : (riemannianVolumeMeasure (𝓡 n) (L.toSmoothSeq.M i) (L.g i (-σ))).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure _
  have h1 := neg_mem_limitTimes_of_rowTau hσ
  have h2 := neg_div_two_mem_limitTimes_of_rowTau hσ
  have hlt2 : -σ < -σ / 2 := by linarith [hσ.1]
  set μs : Measure (L.toSmoothSeq.M i) := ProbabilityMeasure.toMeasure
    ((L.toSmoothSeq.μ i).probability ⟨s, hs⟩) with hμs
  set μh : Measure (L.toSmoothSeq.M i) := ProbabilityMeasure.toMeasure
    ((L.toSmoothSeq.μ i).probability ⟨-σ / 2, h2⟩) with hμh
  have : IsProbabilityMeasure μs := ((L.toSmoothSeq.μ i).probability ⟨s, hs⟩).prop
  have : IsProbabilityMeasure μh := ((L.toSmoothSeq.μ i).probability ⟨-σ / 2, h2⟩).prop
  have hKs : IsEvolvingHeatKernel (L.toSmoothSeq.g i) (-σ) s (L.toSmoothSeq.K i) :=
    L.toSmoothSeq.isKernel i _ _ hσs ((limitTimes_ordConnected _).out h1 hs)
  have hKh : IsEvolvingHeatKernel (L.toSmoothSeq.g i) (-σ) (-σ / 2) (L.toSmoothSeq.K i) :=
    L.toSmoothSeq.isKernel i _ _ hlt2 ((limitTimes_ordConnected _).out h1 h2)
  have hu : box218RowDensity L i σ = conjugateKernelDensity (L.K i) μh (-σ / 2) (-σ) := by
    funext z
    rw [box218RowDensity, dite_eq_left ⟨h1, h2⟩]
    rfl
  have hcu : Continuous (box218RowDensity L i σ) := by
    rw [hu]
    exact ((isConjugateHeatOn_conjugateKernelDensity hKh μh le_rfl hlt2 le_rfl).sliceSmooth
      (-σ) ⟨le_rfl, le_rfl⟩).continuous
  have hcv : Continuous (conjugateKernelDensity (L.K i) μs s (-σ)) :=
    ((isConjugateHeatOn_conjugateKernelDensity hKs μs le_rfl hσs le_rfl).sliceSmooth
      (-σ) ⟨le_rfl, le_rfl⟩).continuous
  have hmeas : (riemannianVolumeMeasure (𝓡 n) (L.toSmoothSeq.M i) (L.g i (-σ))).withDensity
        (fun z => ENNReal.ofReal (box218RowDensity L i σ z)) =
      (riemannianVolumeMeasure (𝓡 n) (L.toSmoothSeq.M i) (L.g i (-σ))).withDensity
        (fun z => ENNReal.ofReal (conjugateKernelDensity (L.K i) μs s (-σ) z)) :=
    (box218RowDensityMeasure L i σ hσ).symm.trans
      (box218Row_probability_eq_withDensity L i h1 hs hσs)
  have hae := (withDensity_eq_iff_of_sigmaFinite hcu.measurable.ennreal_ofReal.aemeasurable
    hcv.measurable.ennreal_ofReal.aemeasurable).mp hmeas
  have hfun := (Continuous.ae_eq_iff_eq _ (ENNReal.continuous_ofReal.comp hcu)
    (ENNReal.continuous_ofReal.comp hcv)).mp hae
  funext z
  exact (ENNReal.ofReal_eq_ofReal_iff (box218RowDensity_pos L i hσ z).le
    (conjugateKernelDensity_nonneg hKs μs le_rfl hσs le_rfl z)).mp (congrFun hfun z)

/-- Near `σ₀`, the row density is read from the fixed base time `-σ₀/2`. -/
theorem box218RowDensity_eventuallyEq (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ) {σ₀ : ℝ}
    (hσ₀ : σ₀ ∈ box218RowTau (L.toSmoothSeq.T i)) :
    box218RowDensity L i =ᶠ[𝓝 σ₀] fun σ => conjugateKernelDensity (L.K i)
      (ProbabilityMeasure.toMeasure ((L.toSmoothSeq.μ i).probability
        ⟨-σ₀ / 2, neg_div_two_mem_limitTimes_of_rowTau hσ₀⟩) : Measure (L.toSmoothSeq.M i))
      (-σ₀ / 2) (-σ) := by
  filter_upwards [(box218RowTau_isOpen _).mem_nhds hσ₀,
    Ioi_mem_nhds (show σ₀ / 2 < σ₀ by linarith [hσ₀.1])] with σ hσ hσ'
  exact box218RowDensity_eq_conjugateKernelDensity L i hσ _ (by linarith [mem_Ioi.mp hσ'])

/-- The backward evolution of `μ_{i,-σ₀/2}` solves the conjugate heat equation on a closed
interval whose interior contains `-σ₀`. -/
theorem box218Row_exists_isConjugateHeatOn (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ box218RowTau (L.toSmoothSeq.T i)) :
    ∃ a d : ℝ, -σ₀ ∈ Ioo a d ∧ IsConjugateHeatOn (L.g i) a d (fun r => conjugateKernelDensity
      (L.K i) (ProbabilityMeasure.toMeasure ((L.toSmoothSeq.μ i).probability
        ⟨-σ₀ / 2, neg_div_two_mem_limitTimes_of_rowTau hσ₀⟩) : Measure (L.toSmoothSeq.M i))
      (-σ₀ / 2) r) := by
  have := borelSpace_borelOf (L.toSmoothSeq.M i)
  obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds
    ((box218RowTau_isOpen _).mem_nhds hσ₀) ⟨σ₀ + 1, by linarith⟩
  have hσ₁ : (σ₀ + u) / 2 ∈ box218RowTau (L.toSmoothSeq.T i) :=
    hsub ⟨by linarith, by linarith⟩
  have h1 := neg_mem_limitTimes_of_rowTau hσ₁
  have h2 := neg_div_two_mem_limitTimes_of_rowTau hσ₀
  have hlt : -((σ₀ + u) / 2) < -σ₀ / 2 := by linarith [hσ₀.1]
  have hK : IsEvolvingHeatKernel (L.toSmoothSeq.g i) (-((σ₀ + u) / 2)) (-σ₀ / 2)
      (L.toSmoothSeq.K i) :=
    L.toSmoothSeq.isKernel i _ _ hlt ((limitTimes_ordConnected _).out h1 h2)
  have : IsProbabilityMeasure (ProbabilityMeasure.toMeasure
      ((L.toSmoothSeq.μ i).probability ⟨-σ₀ / 2, h2⟩) : Measure (L.toSmoothSeq.M i)) :=
    ((L.toSmoothSeq.μ i).probability ⟨-σ₀ / 2, h2⟩).prop
  refine ⟨-((σ₀ + u) / 2), -(3 * σ₀ / 4), ⟨by linarith, by linarith [hσ₀.1]⟩, ?_⟩
  exact isConjugateHeatOn_conjugateKernelDensity hK _ le_rfl (by linarith [hσ₀.1]) le_rfl

/-- **(Wb-2) `Box218RowDensityRegularStatement`** (J482): `uᵢ` is jointly smooth on
`(0, T_i) × M_i` and `∂_σ uᵢ = Δuᵢ - R uᵢ`. -/
theorem box218RowDensityRegular : Box218RowDensityRegularStatement := by
  intro n _ Y₀ τ₀ Tinf L i
  have := borelSpace_borelOf (L.toSmoothSeq.M i)
  constructor
  · rintro ⟨σ₀, z₀⟩ ⟨hσ₀, -⟩
    obtain ⟨a, d, had, hV⟩ := box218Row_exists_isConjugateHeatOn L i hσ₀
    have hsm := hV.jointSmooth.contMDiffAt
      (prod_mem_nhds (Ioo_mem_nhds had.1 had.2)
        (univ_mem : (univ : Set (L.toSmoothSeq.M i)) ∈ 𝓝 z₀))
    have hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun q : ℝ × L.toSmoothSeq.M i => (-q.1, q.2)) :=
      ((contDiff_neg (𝕜 := ℝ) (F := ℝ)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    have hcomp := hsm.comp (σ₀, z₀) hφ.contMDiffAt
    refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(box218RowDensity_eventuallyEq L i hσ₀).comp_tendsto
      (continuous_fst.tendsto (σ₀, z₀))] with q hq
    exact congrFun hq q.2
  · intro σ₀ hσ₀ x
    obtain ⟨a, d, had, hV⟩ := box218Row_exists_isConjugateHeatOn L i hσ₀
    have hev := box218RowDensity_eventuallyEq L i hσ₀
    have h1 := neg_mem_limitTimes_of_rowTau hσ₀
    have hd := (hV.equation (-σ₀) had x).comp σ₀ (hasDerivAt_neg σ₀)
    have htr : traceTimeDerivMetric (𝓡 n) (L.g i) (-σ₀) x =
        -2 * metricScalarAt (L.g i (-σ₀)) x :=
      DifferentialGeometry.PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow
        (L.g i) (fun y v w => ((L.toSmoothSeq.isRicciFlowOn i).equation (-σ₀) h1 y v w).hasDerivAt
          ((isOpen_limitTimes_fm _).mem_nhds h1)) x
    have hu := hev.eq_of_nhds
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hev] with σ hσ
      exact congrFun hσ x
    · rw [← hu, htr]
      simp only [sliceLaplacian]
      ring

/-- **(W-2b) `Box218RowPerelmanWDerivStatement`**: Perelman's monotonicity along a row,
`𝒲ᵢ'(τ) = -2τ ∫ |Ric + ∇²fᵢ - g/(2τ)|² dμ_{i,-τ}`, from (Wb-1), (Wb-2) and (Wb-3). -/
theorem box218RowPerelmanWDeriv : Box218RowPerelmanWDerivStatement :=
  box218RowPerelmanWDeriv_of_children box218RowDensityMeasure box218RowDensityRegular
    rowPerelmanWDerivGeneric

end RicciFlow.Bamler.Structure
