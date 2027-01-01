/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceSaturationComparisonLimit

/-! # The two Fatou limits at the existing positive-source consumer -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace RicciFlow.VolumeDichotomy
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

private def positiveSourceSaturationBandExtension (s c : ℝ) (F : ℝ → X → ℝ)
    (t : ℝ) (x : X) : ℝ := if t ∈ Icc s 0 then F t x else c

private theorem positiveSourceSaturationBandExtension_measurable
    {s : ℝ} {F : ℝ → X → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc s 0 ×ˢ (univ : Set X))) (c : ℝ) :
    Measurable (Function.uncurry (positiveSourceSaturationBandExtension s c F)) := by
  let W := Icc s 0 ×ˢ (univ : Set X)
  have hh := hF.measurable_piecewise (continuousOn_const (c := c))
    (measurableSet_Icc.prod MeasurableSet.univ)
  have heq : Function.uncurry (positiveSourceSaturationBandExtension s c F) =
      W.piecewise (Function.uncurry F) (fun _ => c) := by
    funext z
    simp only [positiveSourceSaturationBandExtension, W, Set.piecewise, Function.uncurry,
      Set.mem_prod, Set.mem_univ, and_true]
  rw [heq]
  exact hh

/-- Literal compact initial/source comparison for the chosen kernel gives
the full public positive-source conclusion. Both fields and the cutoffs need
continuity only on the actual closed time band. The initial term remains
`U s`, and all three integrability conclusions are recovered by finite mass. -/
theorem positiveSourceSaturation_comparison_on_band
    (κ : Kernel ℝ X) [IsSFiniteKernel κ] (p : X) {s D : ℝ} (hs : s < 0) (hD : 0 ≤ D)
    (U Q : ℝ → X → ℝ) (ζ : ℝ → ℝ → X → ℝ)
    (hU : ContinuousOn (Function.uncurry U) (Icc s 0 ×ˢ (univ : Set X)))
    (hQ : ContinuousOn (Function.uncurry Q) (Icc s 0 ×ˢ (univ : Set X)))
    (hU0 : ∀ t ∈ Icc s 0, ∀ x, 0 ≤ U t x)
    (hQ0 : ∀ t ∈ Icc s 0, ∀ x, 0 ≤ Q t x)
    (hζ : ∀ R, ContinuousOn (Function.uncurry (ζ R)) (Icc s 0 ×ˢ (univ : Set X)))
    (hζlim : ∀ t ∈ Icc s 0, ∀ x,
      Tendsto (fun n : ℕ => ζ ((n : ℝ)+1) t x) atTop (𝓝 1))
    (hcompact : ∀ R L : ℝ, 0 < R → 0 < L →
      (∫⁻ x, ENNReal.ofReal ((ζ R s x)^2 * positiveSourceSaturation L (U s x)) ∂κ s) +
      (∫⁻ t in Icc s 0, ∫⁻ x, ENNReal.ofReal ((ζ R t x)^2 *
        (positiveSourceSaturationSlope L (U t x)*Q t x)) ∂κ t) ≤
          ENNReal.ofReal (U 0 p + 8*L*D*|s|/R)) :
    Integrable (U s) (κ s) ∧
      (∀ᵐ t ∂(volume.restrict (Icc s 0)), Integrable (Q t) (κ t)) ∧
      IntegrableOn (fun t => ∫ x, Q t x ∂κ t) (Icc s 0) ∧
      (∫ x, U s x ∂κ s) + (∫ t in Icc s 0, ∫ x, Q t x ∂κ t) ≤ U 0 p := by
  let V := positiveSourceSaturationBandExtension s 0 U
  let P := positiveSourceSaturationBandExtension s 0 Q
  let Z := fun R => positiveSourceSaturationBandExtension s 1 (ζ R)
  let τ := volume.restrict (Icc s 0)
  have hs0 : s ∈ Icc s 0 := ⟨le_rfl,hs.le⟩
  have h00 : (0 : ℝ) ∈ Icc s 0 := ⟨hs.le,le_rfl⟩
  have hC : 0 ≤ U 0 p := hU0 0 h00 p
  have hVm : Measurable (Function.uncurry V) := positiveSourceSaturationBandExtension_measurable
    hU 0
  have hPm : Measurable (Function.uncurry P) := positiveSourceSaturationBandExtension_measurable
    hQ 0
  have hZm (R : ℝ) : Measurable (Function.uncurry (Z R)) :=
    positiveSourceSaturationBandExtension_measurable (hζ R) 1
  have hVs : V s = U s := by funext x; simp [V,positiveSourceSaturationBandExtension,hs0]
  have hP0 (t : ℝ) (x : X) : 0 ≤ P t x := by
    by_cases ht : t ∈ Icc s 0
    · simpa only [P,positiveSourceSaturationBandExtension,ite_eq_left ht] using hQ0 t ht x
    · simp only [P,positiveSourceSaturationBandExtension,ite_eq_right ht,le_refl]
  have hZlim (t : ℝ) (x : X) :
      Tendsto (fun n : ℕ => Z ((n : ℝ)+1) t x) atTop (𝓝 1) := by
    by_cases ht : t ∈ Icc s 0
    · simpa only [Z,positiveSourceSaturationBandExtension,ite_eq_left ht] using hζlim t ht x
    · simpa only [Z,positiveSourceSaturationBandExtension,ite_eq_right ht] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have hcomp (R L : ℝ) (hR : 0 < R) (hL : 0 < L) :
      (∫⁻ x, ENNReal.ofReal ((Z R s x)^2 * positiveSourceSaturation L (V s x)) ∂κ s) +
      (∫⁻ t, ∫⁻ x, ENNReal.ofReal ((Z R t x)^2 *
        (positiveSourceSaturationSlope L (V t x)*P t x)) ∂κ t ∂τ) ≤
        ENNReal.ofReal (U 0 p) + ENNReal.ofReal (8*L*D*|s|/R) := by
    have hi : (∫⁻ x, ENNReal.ofReal ((Z R s x)^2 * positiveSourceSaturation L (V s x)) ∂κ s) =
        ∫⁻ x, ENNReal.ofReal ((ζ R s x)^2 * positiveSourceSaturation L (U s x)) ∂κ s := by
      simp only [Z,V,positiveSourceSaturationBandExtension,ite_eq_left hs0]
    have hq : (∫⁻ t, ∫⁻ x, ENNReal.ofReal ((Z R t x)^2 *
        (positiveSourceSaturationSlope L (V t x)*P t x)) ∂κ t ∂τ) =
        ∫⁻ t in Icc s 0, ∫⁻ x, ENNReal.ofReal ((ζ R t x)^2 *
          (positiveSourceSaturationSlope L (U t x)*Q t x)) ∂κ t := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp only [Z,V,P,positiveSourceSaturationBandExtension,ite_eq_left ht]
    rw [hi,hq,← ENNReal.ofReal_add hC (by positivity : 0 ≤ 8*L*D*|s|/R)]
    exact hcompact R L hR hL
  have hh := positiveSourceSaturation_integrable_of_compact_comparison (κ s) κ τ V P Z s
    (U 0 p) D hVm hPm (by simpa only [hVs] using hU0 s hs0) hP0 hC hZm hZlim hcomp
  rw [hVs] at hh
  have hrows : ∀ᵐ t ∂τ, P t = Q t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    funext x
    simp only [P,positiveSourceSaturationBandExtension,ite_eq_left ht]
  have htime : ∀ᵐ t ∂τ, (∫ x, P t x ∂κ t) = ∫ x, Q t x ∂κ t := by
    filter_upwards [hrows] with t ht
    rw [ht]
  refine ⟨hh.1,?_,hh.2.2.1.congr htime,?_⟩
  · filter_upwards [hh.2.1,hrows] with t hi he
    rwa [he] at hi
  · have hi := hh.2.2.2
    rwa [integral_congr_ae htime] at hi

end RicciFlow.VolumeDichotomy
