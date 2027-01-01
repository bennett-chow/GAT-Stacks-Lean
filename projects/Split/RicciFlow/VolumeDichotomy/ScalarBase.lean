/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.HighPowerBand
import RicciFlow.VolumeDichotomy.ScalarBasePolynomial
import RicciFlow.VolumeDichotomy.ScalarBaseError
import RicciFlow.VolumeDichotomy.ScalarBaseIntegral
import RicciFlow.VolumeDichotomy.ScalarTailCutoffGrowth
import RicciFlow.VolumeDichotomy.ScalarTailProductIdentity
import RicciFlow.VolumeDichotomy.ScalarTailGlobalIdentity
import RicciFlow.VolumeDichotomy.ScalarGaussianTranspose
import RicciFlow.VolumeDichotomy.ScalarTailDivergenceIntegrable
import RicciFlow.VolumeDichotomy.BallMoment
import RicciFlow.VolumeDichotomy.CalibrationIntegrability

/-! # The scalar-base estimate with the outer cutoff removed

Source: `VolumeDichotomy02.tex`, §3, Lemma `lem:tail` and equations
`eq:scalar-cut`, `eq:scalar-base`.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal Matrix.Norms.Frobenius
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
namespace RicciFlow.VolumeDichotomy

universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The smooth tail weight and the scalar-base bound as used in the signed estimate.
The same weight and all three constants work at every temperature T ≥ 4. -/
structure ScalarBaseEstimate (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (p : ℝ) (h : ℝ → ℝ) (W : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : Prop where
  formula : ∀ x, W x = scalarTailWeight h (metricScalarAt g x) (f x)
  bounds : ∃ c C : ℝ, WeightBounds (metricScalarAt g) (W : M → ℝ) p c C
  exterior : ∃ K : Set M, IsCompact K ∧
    ∀ x ∉ K, metricScalarAt g x ≤ 4 → W x = h (metricScalarAt g x) * metricScalarAt g x / 2
  gaussian : ∃ ξ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
    (∀ x, ξ x = scalarTailCutoff (metricScalarAt g x / Real.sqrt (1 + f x))) ∧
    ∃ Cₚ : ℝ, 0 < Cₚ ∧ ∀ T : ℝ, 4 ≤ T →
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    let w := gaussianWeight (f : M → ℝ) T
    let S := scalarCurvatureMap g
    let b := fun x => ξ x * (S x/2) * deriv h (S x)
    Tendsto (fun n => ∫ x, scalarTailExteriorFlux g f S b n x * w x ∂μ) atTop (𝓝 0) ∧
    Integrable (fun x => calibrationOperator g f W x * w x) μ ∧
    IntegrableOn (fun x => scalarWeightDensity g f h T x * w x) {x | metricScalarAt g x ≤ 4} μ ∧
    (∫ x, calibrationOperator g f W x * w x ∂μ) =
      transposePairing μ (f : M → ℝ) (metricScalarAt g) (W : M → ℝ) T ∧
    (∫ x, calibrationOperator g f W x * w x ∂μ) =
      (∫ x, scalarBaseDensity g f ξ h T x * w x ∂μ) ∧
    (∫ x, calibrationOperator g f W x * w x ∂μ) ≤
      (∫ x in {x | metricScalarAt g x ≤ 4}, scalarWeightDensity g f h T x * w x ∂μ) +
        Cₚ * T ^ (1 - p / 4)

/-- Lemma `lem:tail` for every smooth positive multiplier with the prescribed power tail.
The threshold for p is independent of the choice of multiplier. -/
theorem scalar_base_of_zero_avr
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (hLu : PengLuConjugateKernelCompactness E M N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hline : ClosedFourDimensionalStrongLimitLine E N)
    (hcodim : ClosedFourDimensionalSingularDimension E N)
    (hsmooth : ClosedFourDimensionalRegularSliceComparison E N)
    (hgeometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedTangentGeometryStatement E N)
    (hcharts : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedLimitRegularSliceExistenceStatement E N)
    (hCMZ : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      CMZInteriorRescalingStatement (E := E) (N := N))
    (hCN : CarrilloNiFourDimensionalStatement.{u})
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    (hCV : CohnVossenSurfaceStatement.{u})
    (hball : LiWangBallMomentStatement g f) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ →
      ∀ (h : ℝ → ℝ), ContDiff ℝ ∞ h → (∀ s, 0 < h s) →
        (∃ c : ℝ, 0 < c ∧ ∀ s ≥ 3, h s = c * s ^ (-p)) →
        ∃ U : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ScalarBaseEstimate g f p h U := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨p₁, _, hp₁, _, hpower⟩ := high_power_scalar_weight_of_zero_avr W hdim hzero κ
    hcompare hreg hexclude hvol hLu hmin hline hcodim hsmooth hgeometry hcharts hCMZ hCN hex hCV
  obtain ⟨m, hm, hfloor⟩ := scalar_lower_bound_of_zero_avr_at_center hn hdim hzero κ
    hcompare hreg hexclude
  obtain ⟨A, hA, hq⟩ := scalar_quotients_on_tail_support_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hm hfloor
  have hpos (x : M) := hm.trans_le (hfloor x)
  have hSf (x : M) : metricScalarAt g x ≤ f x := by
    linarith [hn.2.2 x, normGradSqFun_nonneg g f x]
  have hf := normalizedGradientRicciSoliton_potential_nonneg hn
  obtain ⟨ξ, K, hK, hξ, hcut⟩ :=
    exists_scalar_cutoff_with_contraction_bound hn hdim hpos hA hq
  have hsupp (x : M) (hx : ξ x ≠ 0) : metricScalarAt g x ≤ 2 * Real.sqrt (1 + f x) := by
    by_contra! hz
    exact hx ((hξ x).trans (scalarTailCutoff_zero
      ((le_div_iff₀ (Real.sqrt_pos.mpr (by linarith [hf x]))).mpr hz.le)))
  have hξabs (x : M) : |ξ x| ≤ 1 := by
    rw [hξ, abs_of_nonneg (scalarTailCutoff_mem _).1]
    exact (scalarTailCutoff_mem _).2
  have hgrad (x : M) (hx : ξ x ≠ 0) :
      normGradSqFun g (metricScalarAt g) x ≤ A * metricScalarAt g x^3 :=
    (div_le_iff₀ (pow_pos (hpos x) 3)).mp ((le_abs_self _).trans (hq x (Or.inl (hsupp x hx))).2.1)
  have hLW := liWangMoment_of_ballMoment g f hn hdim hball
  have hmom := integrable_potential_pow_gaussian_of_liWangMoment hn hLW hm hfloor
  refine ⟨min p₁ (1/2), lt_min hp₁ (by norm_num), ?_⟩
  rintro p hp hsmall h hh hhpos ⟨c, hc, htail⟩
  have hp1 : p < 1 := lt_of_le_of_lt (hsmall.trans (min_le_right _ _)) (by norm_num)
  obtain ⟨F, hband⟩ := hpower p hp (hsmall.trans (min_le_left _ _))
  have hsign (x : M) (hx : F ≤ f x) (hs : 4 < metricScalarAt g x) (hz : 0 < ξ x)
      (T : ℝ) (hT : 4 ≤ T) : scalarWeightDensity g f h T x ≤ 0 := by
    have hb := (hband h c hc htail x T hx hs.le (hsupp x hz.ne') hT).1
    exact hb.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (mul_nonneg (mul_nonneg (hhpos _).le (by linarith [hpos x])) (hpos x).le))
  obtain ⟨H, hH, hj⟩ := bounded_scalar_multiplier_jets hh hp.le htail
  obtain ⟨D, hD, hdens⟩ := scalar_base_integral_of_zero_avr hn hdim hzero κ hcompare hreg
    hexclude hLW hm hfloor hp hp1 hc.le h hh htail ξ hξ hq ⟨F, hsign⟩
  let U := gluedScalarBaseWeight g ξ h hh
  have hu (x : M) : U x = scalarTailWeight h (metricScalarAt g x) (f x) := by
    change ξ x * (h (metricScalarAt g x) * halfScalarWeight g x) + (1-ξ x) = _
    rw [halfScalarWeight_apply, hξ, scalarTailWeight]
    ring
  obtain ⟨lo, hi, hlo, hhi, ha⟩ := scalarAmplitude_bounds hh.continuous hhpos hp1.le hm hc htail
  have hw : WeightBounds (metricScalarAt g) (U : M → ℝ) p (min lo 1) (max hi 1) := by
    have hboth (x : M) := scalarTailWeight_bounds (f := f x) ha (hpos x).le (hfloor x)
    exact ⟨hp, hp1, lt_min hlo zero_lt_one, hhi.trans_le (le_max_left _ _),
      fun x => (hu x).symm ▸ (hboth x).1, fun x => (hu x).symm ▸ (hboth x).2⟩
  refine ⟨U, hu, ⟨_, _, hw⟩, ?_, ξ, hξ, D, hD, ?_⟩
  · obtain ⟨J, hJ, hout⟩ := mem_cocompact.mp
      ((normalizedGradientRicciSoliton_potential_tendsto_cocompact_atTop hn).eventually_gt_atTop 15)
    refine ⟨J, hJ, ?_⟩
    intro x hx hs
    have hlarge : 15 < f x := hout hx
    exact (hu x).trans (scalarTailWeight_eq_amplitude (hf x)
      (hs.trans (Real.le_sqrt_of_sq_le (by linarith))))
  intro T hT
  have h1 : 1 ≤ T := by linarith
  obtain ⟨hiD, hiLow, hest⟩ := hdens T hT
  obtain ⟨hiU, _, hiSU, hifU⟩ := calibration_integrability_of_weightBounds hn hLW hm hfloor
    U.contMDiff.continuous hw h1
  let S := scalarCurvatureMap g
  let b := scalarTailFluxCoefficient g ξ h hh
  have heqb : (b : M → ℝ) = fun x => ξ x * (S x/2) * deriv h (S x) := by
    funext x
    change ξ x * halfScalarWeight g x * deriv h (metricScalarAt g x) = _
    rw [halfScalarWeight_apply]
    rfl
  have hflux := scalar_tail_boundary_flux_tendsto_zero hn ξ h hh hA.le hH.le
    (fun x => (hpos x).le) hξabs (fun x => (hj _ (hpos x).le).2.1) hgrad T (hmom 3 h1)
  have hpt := calibrationOperator_gluedScalarBaseWeight g f ξ h hh T
  have htD := transposePairing_eq_integral_density_of_boundary_limit hn hdim U S b
    (scalarBaseDensity g f ξ h T) T hpt hiU hifU hiSU hiD
    (by rw [heqb]; exact hflux.1) (by rw [heqb]; exact hflux.2)
  let L := max A K
  have hL : 0 ≤ L := hA.le.trans (le_max_left _ _)
  have hgL (x : M) (hz : ξ x ≠ 0) :
      normGradSqFun g (metricScalarAt g) x ≤ L * metricScalarAt g x^3 :=
    (hgrad x hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (hpos x).le _))
  have hlL (x : M) (hz : ξ x ≠ 0) :
      |laplacian (LeviCivita g) g (metricScalarAt g) x| ≤ L * (1 + f x)^2 := by
    have hb := (hq x (Or.inl (hsupp x hz))).1
    rw [scalarLaplacianRatio, abs_div, abs_sq] at hb
    exact ((div_le_iff₀ (sq_pos_of_pos (hpos x))).mp hb).trans
      (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (hpos x).le (by linarith [hSf x]) 2)
        (sq_nonneg _) hL)
  have hcL (x : M) := (hcut x).trans (mul_le_mul_of_nonneg_right (le_max_right A K)
    (pow_nonneg (by linarith [hf x] : 0 ≤ 1 + f x) 3))
  have hdiv := integrable_scalar_tail_divergence hn ξ b h hh (fun x => congrFun heqb x)
    hL hH.le (fun x => (hpos x).le) hξabs (fun x => (hj _ (hpos x).le).2.1)
    (fun x => (hj _ (hpos x).le).2.2) hgL hlL hcL T (hmom 4 h1)
  have hiQ : Integrable (fun x => calibrationOperator g f U x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by
    apply (hiD.sub (hdiv.const_mul 2)).congr
    filter_upwards with x
    rw [hpt]
    let w := gaussianWeight (f : M → ℝ) T x
    let div := gaussianWeightedDivergence g f T
      ((b : M → ℝ) • fun y => gradientFun g (metricScalarAt g) y) x
    change scalarBaseDensity g f ξ h T x * w - 2 * (div * w) =
      (scalarBaseDensity g f ξ h T x - 2 * div) * w
    ring
  have he := integral_calibrationOperator_eq_transposePairing hn hdim U T hiQ hiU hifU hiSU
  exact ⟨hflux.2, hiQ, hiLow, he, he.trans htD, (he.trans htD).le.trans hest⟩

end RicciFlow.VolumeDichotomy
