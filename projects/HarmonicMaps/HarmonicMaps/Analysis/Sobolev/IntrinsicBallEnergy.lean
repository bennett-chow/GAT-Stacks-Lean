/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.IntrinsicCorrectedEnergy

/-! # Original ball energy from the doubled radial cutoff

The cutoff is at least three quarters on the half-radius ball. The same
original metric volume and the original weak-gradient energy are retained.

Source: Chow--Jiang--Naber, Chapter4,
`e:regularized_energy:curved_uniform_budget`, V161.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : SmoothRiemannianMetric I M} {n : ℕ} {u : M → Fin n → ℝ}

/-- The full intrinsic energy on the smaller actual ball is controlled by the
regularized energy at twice its radius. No stationarity or curvature is used. -/
theorem integral_energy_ball_le_regularizedIntrinsicDirichletEnergy_double
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun q => u q a)) (p : M)
    {r : ℝ} (hr : 0 < r) :
    (∫ q in riemannianBallOf g p r, weakIntrinsicEnergyDensity hu q
      ∂riemannianVolumeMeasure I M g) ≤
      (4 / 3 : ℝ) * (2 * r) ^ ((Module.finrank ℝ E : ℝ) - 2) *
        regularizedIntrinsicDirichletEnergy hu p (2 * r) := by
  let χ := fun q => max (1 - 2 * (((1 / 2 : ℝ) *
    (riemannianEDistOf g p q).toReal ^ 2) / (2 * r) ^ 2)) 0
  have hχ : Measurable χ := by
    have hd : Measurable (fun q => (riemannianEDistOf g p q).toReal) :=
      ENNReal.measurable_toReal.comp (continuous_riemannianEDist g p).measurable
    dsimp only [χ]
    fun_prop
  have hχ0 (q : M) : 0 ≤ χ q := le_max_right _ _
  have hχ1 (q : M) : χ q ≤ 1 := by
    apply max_le _ (by norm_num)
    have hh : 0 ≤ ((1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2) /
        (2 * r) ^ 2 := by positivity
    linarith
  have he := integrable_weakIntrinsicEnergyDensity hu
  have hi : Integrable (fun q => weakIntrinsicEnergyDensity hu q * χ q)
      (riemannianVolumeMeasure I M g) := by
    apply he.mono' (he.aestronglyMeasurable.mul hχ.aestronglyMeasurable)
    exact Eventually.of_forall fun q => by
      change ‖weakIntrinsicEnergyDensity hu q * χ q‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (weakIntrinsicEnergyDensity_nonneg hu q) (hχ0 q))]
      exact mul_le_of_le_one_right (weakIntrinsicEnergyDensity_nonneg hu q) (hχ1 q)
  have hlow : ∀ q ∈ riemannianBallOf g p r, (3 / 4 : ℝ) ≤ χ q := by
    intro q hq
    have hd : (riemannianEDistOf g p q).toReal < r := ENNReal.toReal_lt_of_lt_ofReal hq
    have hd0 : 0 ≤ (riemannianEDistOf g p q).toReal := ENNReal.toReal_nonneg
    apply le_trans _ (le_max_left _ _)
    have hs : (riemannianEDistOf g p q).toReal ^ 2 ≤ r ^ 2 :=
      (sq_le_sq₀ hd0 hr.le).mpr hd.le
    have hden : 0 < (2 * r) ^ 2 := sq_pos_of_pos (by positivity)
    have hfrac : ((1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2) /
        (2 * r) ^ 2 ≤ 1 / 8 := (div_le_iff₀ hden).mpr (by nlinarith)
    linarith
  have hsub : riemannianBallOf g p r ⊆ riemannianBallOf g p (2 * r) :=
    riemannianBallOf_mono g p (by linarith)
  have hh := setIntegral_mono_on (he.integrableOn.const_mul (3 / 4 : ℝ))
    hi.integrableOn (isOpen_lt (continuous_riemannianEDist g p) continuous_const).measurableSet
    (fun q hq => by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hlow q hq)
        (weakIntrinsicEnergyDensity_nonneg hu q))
  change (∫ q in riemannianBallOf g p r, (3 / 4 : ℝ) * weakIntrinsicEnergyDensity hu q
    ∂riemannianVolumeMeasure I M g) ≤
    ∫ q in riemannianBallOf g p r, weakIntrinsicEnergyDensity hu q * χ q
      ∂riemannianVolumeMeasure I M g at hh
  rw [integral_const_mul] at hh
  have hbig := setIntegral_mono_set (hi.integrableOn (s := riemannianBallOf g p (2 * r)))
    (Eventually.of_forall fun q => mul_nonneg (weakIntrinsicEnergyDensity_nonneg hu q) (hχ0 q))
    (Eventually.of_forall fun q hq => hsub hq)
  have hb : (∫ q in riemannianBallOf g p r, weakIntrinsicEnergyDensity hu q
      ∂riemannianVolumeMeasure I M g) ≤ (4 / 3 : ℝ) *
      ∫ q in riemannianBallOf g p (2 * r), weakIntrinsicEnergyDensity hu q * χ q
        ∂riemannianVolumeMeasure I M g := by linarith
  have hp : (2 * r) ^ ((Module.finrank ℝ E : ℝ) - 2) *
      (2 * r) ^ (2 - (Module.finrank ℝ E : ℝ)) = 1 := by
    rw [← Real.rpow_add (by positivity : 0 < 2 * r)]
    simp
  unfold regularizedIntrinsicDirichletEnergy
  rw [← mul_assoc, mul_assoc (4 / 3 : ℝ), hp, mul_one]
  exact hb

/-- The corrected energy on the doubled ball controls the original normalized
Dirichlet energy, with the explicit dimensional factor from the radial cutoff. -/
theorem scaled_energy_ball_le_correctedIntrinsicDirichletEnergy_double
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun q => u q a)) (p : M) (K : ℝ)
    {r : ℝ} (hr : 0 < r) :
    r ^ (2 - (Module.finrank ℝ E : ℝ)) *
      (∫ q in riemannianBallOf g p r, weakIntrinsicEnergyDensity hu q
        ∂riemannianVolumeMeasure I M g) ≤
      (4 / 3 : ℝ) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 2) *
        correctedIntrinsicDirichletEnergy hu p K (2 * r) := by
  have hh := mul_le_mul_of_nonneg_left
    (integral_energy_ball_le_regularizedIntrinsicDirichletEnergy_double hu p hr)
    (Real.rpow_nonneg hr.le (2 - (Module.finrank ℝ E : ℝ)))
  have hp : r ^ (2 - (Module.finrank ℝ E : ℝ)) *
      r ^ ((Module.finrank ℝ E : ℝ) - 2) = 1 := by
    rw [← Real.rpow_add hr]
    simp
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le] at hh
  have he : regularizedIntrinsicDirichletEnergy hu p (2 * r) ≤
      correctedIntrinsicDirichletEnergy hu p K (2 * r) := by
    apply le_mul_of_one_le_left
      (regularizedIntrinsicDirichletEnergy_nonneg hu p (by positivity))
    apply Real.one_le_exp_iff.mpr
    positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 2)))
  convert hh using 1
  symm
  calc
    _ = ((4 / 3 : ℝ) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 2)) *
        (r ^ (2 - (Module.finrank ℝ E : ℝ)) * r ^ ((Module.finrank ℝ E : ℝ) - 2)) *
        regularizedIntrinsicDirichletEnergy hu p (2 * r) := by ring
    _ = _ := by rw [hp, mul_one]

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
