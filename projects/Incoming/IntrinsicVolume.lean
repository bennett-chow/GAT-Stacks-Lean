/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the prescribed adapted volume.
-/
import VolumeSpeed

/-! # One Borel measure on the regular locus

The ratio depends on the reference metric. The density in any fixed
chart and the measure it represents are independent of that choice.
-/

noncomputable section
open Set Filter Manifold ComplexManifold CategoryTheory AlgebraicGeometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [Algebra ℂ X.functionField]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)

variable {r : V → (Sℂ ⟶ X)}
    {Q : Module.Basis (Fin (Module.finrank ℂ F)) X.functionField
      (KaehlerDifferential ℂ X.functionField)}
    {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F} {ℓ : ℕ}
    {U : X → X.Opens} {d : X → X.functionField}
    {S : X → (Sℂ ⟶ X) → ℝ} {C : ℝ} {h : SmoothRiemannianMetric 𝓘(ℝ, F) V} {R : V → ℝ}



variable [FiniteDimensional ℂ F]

/-- Continuity follows by dividing the fixed-chart germ by the positive
reference density. This argument uses only continuity of the weights. -/
theorem continuous_ratio (hD : HasAdaptedChartDensity r Q E ℓ U d S C (adaptedDensity E h R))
    (hs : ∀ j v, r v (IsLocalRing.closedPoint ℂ) ∈ U j →
      0 < S j (r v) ∧ ContinuousAt ((fun y => S j (r y)) ∘ (chartAt F v).symm)
        (chartAt F v v)) : Continuous R := by
  apply continuous_iff_continuousAt.mpr
  intro v
  let b := chartAt F v
  let z := b v
  have hv := mem_chart_source F v
  obtain ⟨_, j, hj, _, σ, _, _, _, hσ, he⟩ := hD v
  obtain ⟨hp, hc⟩ := hs j v hj
  have hn : S j (r (b.symm z)) ≠ 0 := by rw [show b.symm z = v from b.left_inv hv]; exact hp.ne'
  have hd : ContinuousAt (adaptedDensity E h R v) z := by
    refine ContinuousAt.congr_of_eventuallyEq ?_ he
    exact continuousAt_const.mul (((hσ.continuousAt.norm.pow 2).div hc hn).rpow_const
      (Or.inr (by positivity)))
  let G := fun y => ((Module.finrank ℂ F).factorial : ℝ) *
    MixedTrace.chartGramDensity h b (complexRealBasis (E := F) E) y
  have hga := MixedTrace.chartGramDensity_continuousOn h b
    (IsManifold.chart_mem_maximalAtlas v) (complexRealBasis (E := F) E)
  have hg : ContinuousAt G z :=
    continuousAt_const.mul (hga.continuousAt (b.open_target.mem_nhds (b.map_source hv)))
  have hg0 : G z ≠ 0 := by
    dsimp only [G, z, b]
    rw [chart_gram_center E h v]
    exact (klt_coefficient_pos E h v).ne'
  have hquot : ContinuousAt (R ∘ b.symm) z := by
    refine (hd.div hg hg0).congr_of_eventuallyEq ?_
    filter_upwards [hg.eventually_ne hg0] with y hy
    exact (mul_div_cancel_right₀ (R (b.symm y)) hy).symm
  refine (hquot.comp (b.continuousAt hv)).congr_of_eventuallyEq ?_
  filter_upwards [b.open_source.eventually_mem hv] with y hy
  exact congrArg R (b.left_inv hy).symm

variable {h' : SmoothRiemannianMetric 𝓘(ℝ, F) V} {R' : V → ℝ}

omit [FiniteDimensional ℂ F] in
/-- Compare both ratios with the same unit in the same stalk. -/
theorem ratio_coefficient (hU : ∀ x, x ∈ U x)
    (hr : IsKltRatio r Q E ℓ U d S C h R)
    (hr' : IsKltRatio r Q E ℓ U d S C h' R') (v : V) :
    R v * kltCoefficient E h v = R' v * kltCoefficient E h' v := by
  obtain ⟨c⟩ := (hr v).2.1
  let x := r v (IsLocalRing.closedPoint ℂ)
  obtain ⟨⟨u, _, hu⟩, he⟩ := (hr v).2.2 c x (hU x)
  exact (he u hu).symm.trans (((hr' v).2.2 c x (hU x)).2 u hu)

/-- Equality holds as germs, so it also identifies local derivatives. -/
theorem reference_germ (hU : ∀ x, x ∈ U x)
    (hr : IsKltRatio r Q E ℓ U d S C h R)
    (hr' : IsKltRatio r Q E ℓ U d S C h' R') (v : V) :
    adaptedDensity E h R v =ᶠ[𝓝 (chartAt F v v)] adaptedDensity E h' R' v := by
  filter_upwards [moving_gram E h v, moving_gram E h' v] with y hy hy'
  dsimp only [adaptedDensity]
  rw [hy, hy', ← mul_assoc, ratio_coefficient hU hr hr', mul_assoc]

variable [T2Space V] [SigmaCompactSpace V]

/-- The positive ratio changes by the ordinary Riemannian volume factor. -/
theorem ratio_reference (hU : ∀ x, x ∈ U x)
    (hr : IsKltRatio r Q E ℓ U d S C h R)
    (hr' : IsKltRatio r Q E ℓ U d S C h' R') (v : V) :
    R v = riemannianVolumeDensity h h' v * R' v := by
  apply mul_right_cancel₀ (klt_coefficient_pos E h v).ne'
  have hp := (MixedTrace.metricGram_posDef h v (complexRealBasis (E := F) E)).det_pos
  have gp := (MixedTrace.metricGram_posDef h' v (complexRealBasis (E := F) E)).det_pos
  have hvd := MixedTrace.riemannianVolumeDensity_eq_gram_ratio h h' v (complexRealBasis (E := F) E)
  rw [Real.sqrt_div gp.le] at hvd
  rw [ratio_coefficient hU hr hr', hvd]
  unfold kltCoefficient
  have hh := (Real.sqrt_pos.mpr hp).ne'
  field_simp

/-- The scalar speed uses the same quotient for every reference metric. -/
theorem reference_speed (hU : ∀ x, x ∈ U x)
    (hr : IsKltRatio r Q E ℓ U d S C h R)
    (hr' : IsKltRatio r Q E ℓ U d S C h' R')
    (g : SmoothRiemannianMetric II V) (v : V) :
    riemannianVolumeDensity h g v / R v = riemannianVolumeDensity h' g v / R' v := by
  rw [ratio_reference hU hr hr' v, ← riemannianVolumeDensity_mul h h' g v,
    mul_div_mul_left _ _ (riemannianVolumeDensity_pos h h' v).ne']

open MeasureTheory
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- The adapted volume on the regular locus, with the normalization ωⁿ. -/
def adaptedVolume (h : SmoothRiemannianMetric II V) (R : V → ℝ) : Measure V :=
  (riemannianVolumeMeasure (I := II) (M := V) h).withDensity
    (fun v => ENNReal.ofReal (((Module.finrank ℂ F).factorial : ℝ) * R v))

/-- Independence as Borel measures, with the same normalization C. -/
theorem reference_measure (hU : ∀ x, x ∈ U x)
    (hr : IsKltRatio r Q E ℓ U d S C h R)
    (hr' : IsKltRatio r Q E ℓ U d S C h' R') (hc' : Continuous R') :
    adaptedVolume h R = adaptedVolume h' R' := by
  have hd : Measurable (fun x => ENNReal.ofReal (riemannianVolumeDensity h h' x)) :=
    ENNReal.measurable_ofReal.comp (riemannianVolumeDensity_contMDiff h h').continuous.measurable
  have hg : Measurable (fun v => ENNReal.ofReal (((Module.finrank ℂ F).factorial : ℝ) * R' v)) :=
    ENNReal.measurable_ofReal.comp (continuous_const.mul hc').measurable
  unfold adaptedVolume
  rw [riemannianVolumeMeasure_eq_withDensity h h', ← withDensity_mul _ hd hg]
  congr 1
  funext v
  rw [Pi.mul_apply, ratio_reference hU hr hr' v, mul_left_comm,
    ENNReal.ofReal_mul (riemannianVolumeDensity_pos h h' v).le]

end MMPCheck
end
