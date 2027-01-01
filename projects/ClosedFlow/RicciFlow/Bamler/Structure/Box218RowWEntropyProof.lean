/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218RowDensityRegularProof

/-! # Box 2.18, child (A1-row-W): Perelman's identities on a row, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_NN_basic_properties` (l.1851–1873),
(`eq_NN_basic_2`) and (`eq_ddt_2_NN`), for the conjugate heat flow `μᵢ` of a compact smooth row.

* `box218RowDefectRateFinite`: (W-2a) `Box218RowDefectRateFiniteStatement`. By (Wb-1) the rate
  at `-τ` is `∫⁻ uᵢ · 2τ · |Ric + ∇²fᵢ - g/(2τ)|² dg_{i,-τ}`; the frame supremum is the tensor
  norm `normSq0S` (`frameSolitonDefect_eq_ofReal_normSq0S`), which is continuous, so the integrand
  is a continuous real function on the compact row and the volume is finite.
* `box218RowNashScaleDeriv`: (W-1) `Box218RowNashScaleDerivStatement`. The row Nash entropy is the
  density Nash entropy of `uᵢ` (`box218RowNash_eq_densityNashEntropy`), `uᵢ` has mass one
  (`box218RowDensity_integral_eq_one`), and the library identity
  `scale_densityNashEntropy_hasDerivAt` (`(τ𝒩)' = 𝒲` for a positive mass-one conjugate density)
  applies on a local window, as in `rowPerelmanWDerivGeneric`.
* `box218RowWEntropy`: `Box218RowWEntropyStatement`, from (W-1), (W-2a) and (W-2b)
  (`box218RowPerelmanWDeriv`, J513).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff NNReal ENNReal

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

/-! ## Generic statements on a closed manifold -/

section Generic

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
  [CompactSpace M]

/-- The weighted defect lintegral of a continuous nonnegative weight is finite. -/
theorem lintegral_frameSolitonDefect_lt_top (g : SmoothRiemannianMetric (𝓡 n) M)
    {w f : M → ℝ} (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {σ : ℝ} (hσ : 0 ≤ σ) (c : ℝ) :
    ∫⁻ x, ENNReal.ofReal (w x) * (ENNReal.ofReal (2 * σ) * frameSolitonDefect g f c x)
      ∂riemannianVolumeMeasure (𝓡 n) M g < ⊤ := by
  have : BorelSpace M := borelSpace_borelOf M
  have : IsFiniteMeasure (riemannianVolumeMeasure (𝓡 n) M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hNc := solitonTensor_normSq0S_continuous g hf c
  have h2σ : (0 : ℝ) ≤ 2 * σ := by positivity
  have h1 : ∀ x, ENNReal.ofReal (w x) * (ENNReal.ofReal (2 * σ) * frameSolitonDefect g f c x) =
      ENNReal.ofReal (w x * (2 * σ * normSq0S g x 2
        (metricRicciAt g x + hessianSec (metricCov g) (metricCov_smooth g) f hf x -
          c • metricTensor0S g x))) := by
    intro x
    rw [frameSolitonDefect_eq_ofReal_normSq0S g hf, ← ENNReal.ofReal_mul h2σ,
      ← ENNReal.ofReal_mul (hw0 x)]
  rw [lintegral_congr h1]
  exact ((hw.mul (continuous_const.mul hNc)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).lintegral_lt_top

/-- **`(σ𝒩)' = 𝒲` on a closed manifold** for a positive smooth mass-one solution `u` of
`∂_σ u = Δu - Ru` along a Ricci flow on `(-T, 0)`, `σ = -t`. -/
theorem rowScaleNashDerivGeneric (g : ℝ → SmoothRiemannianMetric (𝓡 n) M) (T : ℝ≥0∞)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g (limitTimes T)) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (box218RowTau T ×ˢ univ))
    (hpos : ∀ σ ∈ box218RowTau T, ∀ x, 0 < u σ x)
    (heq : ∀ σ ∈ box218RowTau T, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g (-σ))) (g (-σ)) (u σ) x - metricScalarAt (g (-σ)) x * u σ x) σ)
    (hmass : ∀ σ ∈ box218RowTau T,
      ∫ x, u σ x ∂riemannianVolumeMeasure (𝓡 n) M (g (-σ)) = 1)
    {σ : ℝ} (hσ : σ ∈ box218RowTau T) :
    HasDerivAt (fun s => s * densityNashEntropy (g (-s)) s (u s))
      (densityWEntropy (g (-σ)) σ (u σ)) σ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (box218RowTau_isOpen T) σ hσ
  have hσ'mem : σ + ε / 2 ∈ box218RowTau T := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    linarith)
  set σ' := σ + ε / 2 with hσ'
  have hσσ' : σ < σ' := by linarith
  have hsub : Ioo 0 σ' ⊆ box218RowTau T := fun r hr =>
    ⟨hr.1, (ENNReal.ofReal_le_ofReal hr.2.le).trans_lt hσ'mem.2⟩
  have hcar : Ioo (-σ') 0 ⊆ limitTimes T := fun t ht =>
    ⟨ht.2, (ENNReal.ofReal_le_ofReal (by linarith [ht.1])).trans_lt hσ'mem.2⟩
  have hD : -σ ∈ Ioo (-σ') 0 := ⟨by linarith, by linarith [hσ.1]⟩
  let D := RealTimeInterval.openInterval (-σ') 0 (-σ) hD
  let S : SolutionOn (I := 𝓡 n) (M := M) D := { base := { metric := g } }
  have hS : IsSolutionOn S :=
    RicciFlow.Geometry.Flow.IsRicciFlowOn.isSolutionOn_of_ordConnected (S := S)
      (hflow.mono hcar) ordConnected_Ioo (a := -σ) (b := -σ / 2) (by linarith [hσ.1])
      (Icc_subset_Ioo (by linarith) (by linarith [hσ.1]))
  have hσ0 : σ ∈ Ioo 0 (0 - -σ') := ⟨hσ.1, by linarith⟩
  have hU := RicciFlow.Analysis.Entropy.isHeatPotOn_of_conjugate_equation S (a := -σ')
    (T := 0) hσ0 u
    (hu.mono (prod_mono (fun r hr => hsub ⟨hr.1, by linarith [hr.2]⟩) subset_rfl))
    (fun τ hτ x => by
      change HasDerivAt _ (laplacian (LeviCivita (g (0 - τ))) (g (0 - τ)) (u τ) x -
        metricScalarAt (g (0 - τ)) x * u τ x) τ
      rw [zero_sub]
      exact heq τ (hsub ⟨hτ.1, by linarith [hτ.2]⟩) x)
  have hN := scale_densityNashEntropy_hasDerivAt S hS 0 u hU
    (fun r hr x => hpos r (hsub ⟨hr.2, by linarith [hr.1.2]⟩) x) hσ0 hσ.1
    (show (0 : ℝ) - σ ∈ Ioo (-σ') 0 from ⟨by linarith, by linarith [hσ.1]⟩)
    (by
      change ∫ x, u σ x ∂riemannianVolumeMeasure (𝓡 n) M (g (0 - σ)) = 1
      rw [zero_sub]
      exact hmass σ hσ)
  have hfun : (fun r => r * densityNashEntropy ((reverseFamily (flowG S) 0).metric r) r (u r)) =
      fun s => s * densityNashEntropy (g (-s)) s (u s) := by
    funext r
    change r * densityNashEntropy (g (0 - r)) r (u r) = _
    rw [zero_sub]
  have hgσ : (reverseFamily (flowG S) 0).metric σ = g (-σ) := by
    change g (0 - σ) = g (-σ)
    rw [zero_sub]
  rw [hfun, hgσ] at hN
  exact hN

end Generic

/-! ## The row identifications -/

section Row

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}

/-- The row density has mass one. -/
theorem box218RowDensity_integral_eq_one (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ)
    {σ : ℝ} (hσ : σ ∈ box218RowTau (L.toSmoothSeq.T i)) :
    ∫ x, box218RowDensity L i σ x
      ∂riemannianVolumeMeasure (𝓡 n) (L.toSmoothSeq.M i) (L.g i (-σ)) = 1 := by
  have := borelSpace_borelOf (L.toSmoothSeq.M i)
  have hc := box218RowDensity_continuous box218RowDensityRegular L i hσ
  have : IsProbabilityMeasure (ProbabilityMeasure.toMeasure ((L.toSmoothSeq.μ i).probability
      ⟨-σ, neg_mem_limitTimes_of_rowTau hσ⟩) : Measure (L.toSmoothSeq.M i)) :=
    ((L.toSmoothSeq.μ i).probability ⟨-σ, neg_mem_limitTimes_of_rowTau hσ⟩).prop
  have hP : (ProbabilityMeasure.toMeasure ((L.toSmoothSeq.μ i).probability
      ⟨-σ, neg_mem_limitTimes_of_rowTau hσ⟩) : Measure (L.toSmoothSeq.M i)) univ = 1 :=
    measure_univ
  rw [box218RowDensityMeasure L i σ hσ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hP
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => (box218RowDensity_pos L i hσ x).le) hc.aestronglyMeasurable, hP,
    ENNReal.toReal_one]

/-- The row Nash entropy `𝒩ᵢ(σ)` is the density Nash entropy of `uᵢ(σ, ·)`. -/
theorem box218RowNash_eq_densityNashEntropy (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ)
    {σ : ℝ} (hσ : σ ∈ box218RowTau (L.toSmoothSeq.T i)) :
    L.toSmoothSeq.rowNash i σ =
      densityNashEntropy (L.g i (-σ)) σ (box218RowDensity L i σ) := by
  have h1 := neg_mem_limitTimes_of_rowTau hσ
  have h2 := neg_div_two_mem_limitTimes_of_rowTau hσ
  have h2' : -(σ / 2) ∈ limitTimes (L.toSmoothSeq.T i) := by rw [← neg_div]; exact h2
  have hc := box218RowDensity_continuous box218RowDensityRegular L i hσ
  have := borelSpace_borelOf (L.toSmoothSeq.M i)
  have hinner : ∀ z, (∫ y : (L.toSmoothSeq.rowFlow i).Slice ⟨-(σ / 2), h2'⟩,
      L.toSmoothSeq.K i y (-(σ / 2)) z (-σ)
        ∂((L.toSmoothSeq.μ i).probability ⟨-(σ / 2), h2'⟩ : Measure _)) =
      box218RowDensity L i σ z := by
    intro z
    rw [box218RowDensity, dite_eq_left ⟨h1, h2⟩]
    have key : ∀ (s : ℝ) (hs : s ∈ limitTimes (L.toSmoothSeq.T i)), s = -σ / 2 →
        (∫ y : (L.toSmoothSeq.rowFlow i).Slice ⟨s, hs⟩, L.toSmoothSeq.K i y s z (-σ)
          ∂((L.toSmoothSeq.μ i).probability ⟨s, hs⟩ : Measure _)) =
        ∫ y : (L.toSmoothSeq.rowFlow i).Slice ⟨-σ / 2, h2⟩, L.K i y (-σ / 2) z (-σ)
          ∂((L.toSmoothSeq.μ i).probability ⟨-σ / 2, h2⟩ : Measure _) := by
      rintro s hs rfl
      rfl
    exact key _ h2' (neg_div 2 σ).symm
  have hout : (∫ z : (L.toSmoothSeq.rowFlow i).Slice ⟨-σ, h1⟩,
      (-Real.log (∫ y : (L.toSmoothSeq.rowFlow i).Slice ⟨-(σ / 2), h2'⟩,
        L.toSmoothSeq.K i y (-(σ / 2)) z (-σ)
          ∂((L.toSmoothSeq.μ i).probability ⟨-(σ / 2), h2'⟩ : Measure _)) -
        (n : ℝ) / 2 * Real.log (4 * Real.pi * σ))
      ∂((L.toSmoothSeq.μ i).probability ⟨-σ, h1⟩ : Measure _)) =
      ∫ z : (L.toSmoothSeq.rowFlow i).Slice ⟨-σ, h1⟩,
        (-Real.log (box218RowDensity L i σ z) - (n : ℝ) / 2 * Real.log (4 * Real.pi * σ))
        ∂((L.toSmoothSeq.μ i).probability ⟨-σ, h1⟩ : Measure _) :=
    integral_congr_ae (ae_of_all _ fun z =>
      congrArg (fun X => -Real.log X - (n : ℝ) / 2 * Real.log (4 * Real.pi * σ)) (hinner z))
  rw [SmoothSeq.rowNash, dite_eq_left ⟨hσ.1, h1, h2'⟩]
  refine (congrArg (fun a => a - (n : ℝ) / 2) hout).trans ?_
  change (∫ z : L.toSmoothSeq.M i,
      (-Real.log (box218RowDensity L i σ z) - (n : ℝ) / 2 * Real.log (4 * Real.pi * σ))
      ∂(ProbabilityMeasure.toMeasure ((L.toSmoothSeq.μ i).probability ⟨-σ, h1⟩) :
        Measure (L.toSmoothSeq.M i))) - (n : ℝ) / 2 = _
  rw [box218RowDensityMeasure L i σ hσ, integral_withDensity_eq_integral_toReal_smul
    hc.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold densityNashEntropy
  rw [finrank_euclideanSpace_fin, RicciFlow.Analysis.Entropy.perelmanPotential_eq_neg_log hσ.1
    (box218RowDensity_pos L i hσ)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal (box218RowDensity_pos L i hσ z).le, smul_eq_mul]

end Row

/-! ## The children and the closer -/

/-- **(W-2a) `Box218RowDefectRateFiniteStatement`**: the weighted defect rate of a row is
finite. -/
theorem box218RowDefectRateFinite : Box218RowDefectRateFiniteStatement := by
  intro n _ Y₀ τ₀ Tinf L i τ hτ hτT
  have hτ' : τ ∈ box218RowTau (L.toSmoothSeq.T i) := ⟨hτ, hτT⟩
  have hus : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (box218RowDensity L i τ) :=
    (box218RowDensityRegular L i).1.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨hτ', mem_univ x⟩)
  have hpos := box218RowDensity_pos L i hτ'
  rw [box218RowDefectRate_neg_eq box218RowDensityMeasure box218RowDensityRegular L i hτ']
  exact (lintegral_frameSolitonDefect_lt_top (L.g i (-τ)) hus.continuous (fun x => (hpos x).le)
    (perelmanPotential_contMDiff n hτ hus hpos) hτ.le (τ⁻¹ / 2)).ne

/-- **(W-1) `Box218RowNashScaleDerivStatement`**: `(τ𝒩ᵢ)' = 𝒲ᵢ` on a row. -/
theorem box218RowNashScaleDeriv : Box218RowNashScaleDerivStatement := by
  intro n _ Y₀ τ₀ Tinf L i τ hτ hτT
  have hτ' : τ ∈ box218RowTau (L.toSmoothSeq.T i) := ⟨hτ, hτT⟩
  have hd := rowScaleNashDerivGeneric (L.g i) (L.toSmoothSeq.T i)
    (L.toSmoothSeq.isRicciFlowOn i) (box218RowDensity L i) (box218RowDensityRegular L i).1
    (fun σ hσ x => box218RowDensity_pos L i hσ x) (box218RowDensityRegular L i).2
    (fun σ hσ => box218RowDensity_integral_eq_one L i hσ) hτ'
  have hev : (fun σ => σ * L.toSmoothSeq.rowNash i σ) =ᶠ[𝓝 τ]
      fun s => s * densityNashEntropy (L.g i (-s)) s (box218RowDensity L i s) := by
    filter_upwards [(box218RowTau_isOpen _).mem_nhds hτ'] with σ hσ
    rw [box218RowNash_eq_densityNashEntropy L i hσ]
  rw [box218RowPerelmanW_eq_densityWEntropy box218RowDensityMeasure box218RowDensityRegular L i
    hτ']
  exact hd.congr_of_eventuallyEq hev

/-- **(A1-row-W) `Box218RowWEntropyStatement`**, unconditionally: Perelman's identities on a
row, with the witness `W = 𝒲ᵢ`. -/
theorem box218RowWEntropy : Box218RowWEntropyStatement :=
  box218RowWEntropy_of_children box218RowNashScaleDeriv box218RowDefectRateFinite
    box218RowPerelmanWDeriv

end RicciFlow.Bamler.Structure
