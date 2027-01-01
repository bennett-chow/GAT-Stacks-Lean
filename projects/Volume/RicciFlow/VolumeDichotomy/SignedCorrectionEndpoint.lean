/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedFlowEstimates
import RicciFlow.VolumeDichotomy.ShrinkerVolumeEstimates
import RicciFlow.VolumeDichotomy.SignedBandAssembly
import RicciFlow.VolumeDichotomy.AnalyticWeightEstimates

/-! # The classical volume endpoint from the signed low-scalar correction -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- The scalar test from the signed-correction lemma. Its logarithmic slope
increases on [2,3] and is the fixed exponent thereafter. -/
structure SignedBandMultiplier (p : ℝ) (h : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ h
  positive : ∀ s, 0 < h s
  low : ∀ s ≤ 2, h s = 1
  monotone_slope : MonotoneOn (fun s => -s * deriv h s / h s) (Icc 2 3)
  tail_slope : ∀ s ≥ 3, -s * deriv h s / h s = p

/-- One and the same multiplier meets the §3 exact power tail and the §4
logarithmic slope requirements, for every nonnegative exponent. -/
theorem exists_common_signed_band_multiplier {p : ℝ} (hp : 0 ≤ p) :
    ∃ h : ℝ → ℝ, SignedBandMultiplier p h ∧ ∃ C : ℝ, 0 < C ∧ ∀ s ≥ 3, h s = C*s^(-p) := by
  let m := fun s => p * Real.smoothTransition (s-2)
  have hm : ContDiff ℝ ∞ m := contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have h0 (s : ℝ) (hs : s ≤ 2) : m s = 0 := by
    simp only [m, Real.smoothTransition.zero_of_nonpos (by linarith : s-2 ≤ 0), mul_zero]
  have h3 (s : ℝ) (hs : 3 ≤ s) : m s = p := by
    simp only [m, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s-2), mul_one]
  let q := fun s => m s / s
  let h := scalarPrimitiveWeight q
  have hq : ContDiff ℝ ∞ q := contDiff_scalar_log_slope hm h0
  have hpos (s : ℝ) : 0 < h s := scalarPrimitiveWeight_pos q s
  have hslope (s : ℝ) (hs : 0 < s) : -s * deriv h s / h s = m s := by
    rw [(hasDerivAt_scalarPrimitiveWeight hq.continuous s).deriv]
    change -s * (-(m s/s) * h s) / h s = m s
    field_simp [hs.ne', (hpos s).ne']
  refine ⟨h, ⟨contDiff_scalarPrimitiveWeight hq, hpos, ?_, ?_, ?_⟩,
    h 3 * 3^p, mul_pos (hpos 3) (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  · intro s hs
    have hz : (∫ t in (0:ℝ)..s, q t) = 0 := by
      calc
        _ = ∫ _t in (0:ℝ)..s, (0:ℝ) := intervalIntegral.integral_congr (by
          intro t ht
          simp only [q, h0 t (ht.2.trans (max_le (by norm_num) hs)), zero_div])
        _ = 0 := intervalIntegral.integral_zero
    simp only [h, scalarPrimitiveWeight, hz, neg_zero, Real.exp_zero]
  · intro a ha b hb hab
    change -a * deriv h a / h a ≤ -b * deriv h b / h b
    rw [hslope a (by linarith [ha.1]), hslope b (by linarith [hb.1])]
    exact mul_le_mul_of_nonneg_left
      (Real.smoothTransition.monotone (sub_le_sub_right hab 2)) hp
  · intro s hs
    exact (hslope s (by linarith)).trans (h3 s hs)
  · intro s hs
    exact scalarPrimitiveWeight_eq_power_on_tail hm h0 h3 hs

universe u
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Manuscript Lemma (signed low-scalar correction), for the fixed shrinker.
The same correction, supported on S ≤ 4, works at every large temperature. -/
def SignedBandCorrectionStatement (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : Prop :=
  ∃ p₁ : ℝ, 0 < p₁ ∧ ∀ p : ℝ, 0 < p → p ≤ p₁ →
    ∀ h : ℝ → ℝ, SignedBandMultiplier p h →
    ∃ (ρ C T₀ : ℝ) (V : M → ℝ), 0 < ρ ∧ ρ < 1/2 ∧ 0 < C ∧ 4 ≤ T₀ ∧
      RiemannianLocallyLipschitz g V ∧ (∀ x, 0 ≤ V x ∧ V x ≤ C*ρ) ∧
      Function.support V ⊆ {x | metricScalarAt g x ≤ 4} ∧ ∀ T : ℝ, T₀ ≤ T →
      let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
      let band := {x | metricScalarAt g x ≤ 4}
      let a := gaussianWeight (f : M → ℝ) T
      transposePairing μ (f : M → ℝ) (metricScalarAt g) V T +
        (1-ρ) * (∫ x in band, scalarWeightDensity g f h T x * a x ∂μ) ≤
        C + C * ∫ x in band, ((1+f x)^(-(1/2:ℝ)) + T⁻¹)*a x ∂μ

variable [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The classical volume dichotomy follows from the signed-band lemma and the
listed analytic and limit inputs. Scalar base, common weight, AVR existence,
scalar noncollapse and the three tangent/cylinder replacements are supplied. -/
theorem volumeDichotomy_of_closed_flow_and_signed_band
    (h : FourDimensionalShrinker g f) {o : M}
    (W : CandidateCanonicalLimitWitness (N := N) g f h.normalized o)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (e : DirichletDensityExhaustion (fun x t => κ x t))
    (hfinite : FiniteDirichletSourceComparisonStatement h.normalized (fun x t => κ x t) e)
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      LiWangRegularityStatement h.normalized (fun x t => κ x t) ε)
    (hLu : PengLuConjugateKernelCompactness E M N)
    (hmin : HasMinimalRescaledPoleKernels h.normalized (fun y t => κ y t))
    (hline : ClosedFourDimensionalStrongLimitLine E N)
    (hcodim : ClosedFourDimensionalSingularDimension E N)
    (hsmooth : ClosedFourDimensionalRegularSliceComparison E N)
    (hgeometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedTangentGeometryStatement E N)
    (hcharts : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedLimitRegularSliceExistenceStatement E N)
    (hCMZ : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      CMZInteriorRescalingStatement (E := E) (N := N))
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    (hball : LiWangBallMomentStatement g f)
    (hsigned : BallVolumeRatioLimit g o 0 → SignedBandCorrectionStatement g f) :
    VolumeDichotomyConclusion g := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [h.dimension]; decide⟩
  apply volumeDichotomy_of_dirichlet_and_signed_weight h hball κ e hfinite hreg
  intro hz
  have hcompare := positiveSourceComparison_of_dirichletDensityExhaustion h.normalized
    (fun x t => κ x t) e hfinite
  obtain ⟨p₀, hp₀, hbase⟩ := scalar_base_of_closed_flow W h.dimension (hz o) κ hcompare
    hreg hLu hmin hline hcodim hsmooth hgeometry hcharts hCMZ hex hball
  obtain ⟨p₁, hp₁, hc⟩ := hsigned (hz o)
  let p := min p₀ p₁
  have hp : 0 < p := lt_min hp₀ hp₁
  obtain ⟨m, hm, hfloor⟩ := scalar_lower_bound_of_zero_avr_at_center h.normalized h.dimension
    (hz o) κ hcompare hreg (zeroAVRCylinderExclusion_of_shrinker h.normalized h.dimension)
  obtain ⟨φ, hφ, htail⟩ := exists_common_signed_band_multiplier hp.le
  obtain ⟨U, hU⟩ := hbase p hp (min_le_left _ _) φ hφ.smooth hφ.positive htail
  obtain ⟨ρ, C, T₀, V, hρ, hρ', hC, hT₀, hV, hsize, _, hband⟩ :=
    hc p hp (min_le_right _ _) φ hφ
  exact signedWeightStatement_of_scalar_base_and_signed_band h.normalized
    (liWangMoment_of_ballMoment g f h.normalized h.dimension hball) hm hfloor hU hV
    (mul_nonneg hC.le hρ.le) hsize hρ hρ' hT₀ hC.le hband

end RicciFlow.VolumeDichotomy
