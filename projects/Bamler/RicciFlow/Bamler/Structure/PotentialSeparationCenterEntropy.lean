/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialSeparationDimensionOnlyParameters
import RicciFlow.Bamler.Structure.SplittingCenterMass
import RicciFlow.Bamler.Entropy.KernelRelativeFisher
import RicciFlow.MeasureTheory.Information.DensityIndicatorGibbs

/-! # Actual center events and dimension-only slice energy separation

The center ball supplies positive reference mass and a relative-entropy lower bound.
On the short time window it contradicts the exact unequal-age Fisher upper bound.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Earlier separation constructs an actual center ball and the dimension-only
relative-entropy lower bound, with positive reference mass before logarithms. -/
theorem exists_centers_relative_entropy_bounds_of_wasserstein_separation
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b v s U V ρ D0 : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ t ∈ Ioo a b, ∀ (x : M) (ξ : TangentSpace I x),
      -2 * ricciTensor (g t) x ξ ξ ≤ deriv (fun u => (g u).inner x ξ ξ) t)
    (hav : a ≤ v) (hvs : v ≤ s) (hsU : s < U) (hsV : s < V)
    (hUb : U ≤ b) (hVb : V ≤ b) (hρ : 0 < ρ)
    (hD : potentialSeparationDimensionOnlyDistance (Module.finrank ℝ E) ≤ D0)
    (hτU : U - s ≤ 2 * ρ) (hτV : V - s ≤ 2 * ρ) (p q : M)
    (hsep : D0 * Real.sqrt ρ ≤ (riemannianWassersteinOne (g v)
      (conjugateKernelProbability g K hK hav (hvs.trans hsU.le) hUb p)
      (conjugateKernelProbability g K hK hav (hvs.trans hsV.le) hVb q)).toReal) :
    let νi := conjugateKernelMeasure g K U p s
    let νj := conjugateKernelMeasure g K V q s
    let h := fun x => K p U x s / K q V x s
    let Hrel := ∫ x, h x * Real.log (h x) ∂νj
    ∃ z w : M, IsHnCenter g K p U s z ∧ IsHnCenter g K q V s w ∧
      D0 * Real.sqrt ρ / 2 ≤ (riemannianEDistOf (g s) z w).toReal ∧
      let A := riemannianBallOf (g s) z
        (2 * Real.sqrt (Hn (Module.finrank ℝ E)) * Real.sqrt ρ)
      MeasurableSet A ∧ (1 / 2 : ℝ) ≤ νi.real A ∧
      0 < νj.real A ∧ νj.real A ≤ 32 * Hn (Module.finrank ℝ E) / D0 ^ 2 ∧
      νi A = ENNReal.ofReal (∫ x in A, h x ∂νj) ∧
      νi.real A = (∫ x in A, h x ∂νj) ∧
      (∫ x, Real.exp (A.indicator (fun _ => Real.log (1 / νj.real A)) x) ∂νj) =
        2 - νj.real A ∧
      (1 / 2 : ℝ) * Real.log (1 / νj.real A) - Real.log 2 ≤ Hrel ∧
      (Module.finrank ℝ E : ℝ) + 11 ≤ Hrel
 := by
  intro νi νj h Hrel
  obtain ⟨_, hcenter, _⟩ :=
    potentialSeparationDimensionOnlyDistance_spec (Module.finrank ℝ E) hD
  obtain ⟨z, w, hz, hw, hdist, hhalf, hcap⟩ :=
    exists_centers_mass_bounds_of_wasserstein_separation hK hg hSR hav hvs hsU.le hsV.le
      hUb hVb (Real.sqrt_pos.mpr hρ) hcenter
      (by simpa only [Real.sq_sqrt hρ.le] using hτU)
      (by simpa only [Real.sq_sqrt hρ.le] using hτV) p q hsep
  let A := riemannianBallOf (g s) z
    (2 * Real.sqrt (Hn (Module.finrank ℝ E)) * Real.sqrt ρ)
  have hA : MeasurableSet A := by
    let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
    let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
    have he : A = Metric.ball z
        (2 * Real.sqrt (Hn (Module.finrank ℝ E)) * Real.sqrt ρ) := by
      ext y
      change edist z y < ENNReal.ofReal _ ↔ dist y z < _
      rw [edist_lt_ofReal, dist_comm]
    rw [he]
    exact measurableSet_ball
  obtain ⟨hpos, _, _, hpi, hpj, hden, _, hi, hm, hent, _, _, _, _⟩ :=
    hK.kernelRatio_properties (hav.trans hvs) hsU hsV hUb hVb p q
  let : IsProbabilityMeasure νi := hpi
  let : IsProbabilityMeasure νj := hpj
  change νj.withDensity (fun x => ENNReal.ofReal (h x)) = νi at hden
  have hf0 : 0 ≤ᵐ[νj] h := Eventually.of_forall (fun x => (hpos x).le)
  have hraw : νi A = ENNReal.ofReal (∫ x in A, h x ∂νj) := by
    rw [← hden, withDensity_apply _ hA]
    exact (ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_restrict_of_ae hf0)).symm
  have hnonneg : 0 ≤ ∫ x in A, h x ∂νj :=
    integral_nonneg_of_ae (ae_restrict_of_ae hf0)
  have hreal : νi.real A = ∫ x in A, h x ∂νj := by
    change (νi A).toReal = _
    rw [hraw, ENNReal.toReal_ofReal hnonneg]
  obtain ⟨hb, hGibbs⟩ := integral_mul_log_ge_half_log_inv_measure hf0 hi hent hm hA
    (by rw [← hreal]; exact hhalf)
  have hnorm := integral_exp_log_inv_measure_indicator hA hb
  have hbound := potentialSeparationDimensionOnly_halfLogInvMass_lower
    (Module.finrank ℝ E) hD hb hcap
  exact ⟨z, w, hz, hw, hdist, hA, hhalf, hb, hcap, hraw, hreal, hnorm,
    hGibbs, hbound.trans hGibbs⟩

/-- The exact unequal-age Fisher bound contradicts small own energy on the
short time window when the earlier kernel measures are dimensionally separated. -/
theorem own_energy_gt_of_short_window_wasserstein_separation
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s T U V ρ β δ D0 : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (hav : a ≤ T - 2 * ρ) (hUb : U ≤ b)
    (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) (1 / 10)) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (hTV : T ≤ V) (hVU : V ≤ U) (hUT : U - T ≤ β * ρ)
    (hswindow : s ∈ Icc (T - 3 * ρ / 2) (T - ρ))
    (hD : potentialSeparationDimensionOnlyDistance (Module.finrank ℝ E) ≤ D0)
    (p q : M) (hR : ∀ x, -δ ≤ metricScalarAt (S.base.metric s) x)
    (hsep : D0 * Real.sqrt ρ ≤ (riemannianWassersteinOne (S.base.metric (T - 2 * ρ))
      (conjugateKernelProbability S.base.metric K hK hav
        (by linarith only [hρ.1, hTV, hVU]) hUb p)
      (conjugateKernelProbability S.base.metric K hK hav
        (by linarith only [hρ.1, hTV]) (hVU.trans hUb) q)).toReal) :
    let g := S.base.metric
    let fi := kernelPotential g K s U p
    let fj := kernelPotential g K s V q
    3 * ρ < ∫ x, normGradSqFun (g s)
      (fun y => (U - s) * fi y - (V - s) * fj y) x
        ∂conjugateKernelMeasure g K U p s := by
  intro g fi fj
  let νi := conjugateKernelMeasure g K U p s
  let νj := conjugateKernelMeasure g K V q s
  let h := fun x => K p U x s / K q V x s
  let Fi := ∫ x, (U - s) * normGradSqFun (g s) fi x ∂νi
  let Ei := ∫ x, normGradSqFun (g s)
    (fun y => (U - s) * fi y - (V - s) * fj y) x ∂νi
  let Hrel := ∫ x, h x * Real.log (h x) ∂νj
  have hvs : T - 2 * ρ < s := by linarith only [hρ.1, hswindow.1]
  have has : a ≤ s := hav.trans hvs.le
  have hsV : s < V := by linarith only [hρ.1, hswindow.2, hTV]
  have hsU : s < U := hsV.trans_le hVU
  have hτj : ρ ≤ V - s := by linarith only [hswindow.2, hTV]
  have hτij : V - s ≤ U - s := sub_le_sub_right hVU s
  have hτi : ρ ≤ U - s := hτj.trans hτij
  have hβρ : β * ρ ≤ ρ / 10 := by
    have hb := mul_le_mul_of_nonneg_right hβ.2 hρ.1.le
    linarith only [hb]
  have hτi2ρ : U - s ≤ 2 * ρ := by
    linarith only [hswindow.1, hUT, hβρ, hρ.1]
  have hτj2ρ : V - s ≤ 2 * ρ := hτij.trans hτi2ρ
  have hΔ0 : 0 ≤ U - V := sub_nonneg.mpr hVU
  have hΔ : U - V ≤ β * ρ := by linarith only [hUT, hTV]
  have hΔρ : U - V ≤ ρ := by linarith only [hΔ, hβρ, hρ.1]
  have hSR : ∀ t ∈ Ioo a b, ∀ (x : M) (W : TangentSpace I x),
      -2 * ricciTensor (g t) x W W ≤ deriv (fun u => (g u).inner x W W) t := by
    intro t ht x W
    have hd := metricDerivAt S hS ⟨t, hflow ht⟩ x W W
    change HasDerivAt _ (-2 * metricRicciAt (S.base.metric t) x (vec2 W W)) t at hd
    simpa only [metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using hd.deriv.ge
  obtain ⟨z, w, hz, hw, hdist, hA, hhalf, hb, hcap, hraw, hreal, hnorm, hGibbs,
      hlower⟩ := exists_centers_relative_entropy_bounds_of_wasserstein_separation
    hK hg hSR hav hvs.le hsU hsV hUb (hVU.trans hUb) hρ.1 hD hτi2ρ hτj2ρ p q hsep
  change (Module.finrank ℝ E : ℝ) + 11 ≤ Hrel at hlower
  by_contra hnot
  have hEi : Ei ≤ 3 * ρ := le_of_not_gt hnot
  have hfloor := kernel_relative_entropy_and_fisher_le_of_scalar_lower
    S hS hK hg has hsV hVU hUb
    (fun t ht => hflow ⟨ht.1, ht.2.trans_le hUb⟩)
    (fun t ht => hcarrier ⟨ht.1, ht.2.trans hUb⟩) p q hR
  have hage : Hrel ≤ 2 * Ei / (V - s) +
      2 * (U - V) ^ 2 / ((U - s) * (V - s)) * Fi :=
    kernel_relative_entropy_le_age_weighted_gradient_difference hK hg has hsU hsV
      hUb (hVU.trans hUb)
      (fun t ht => hSR t ⟨has.trans_lt ht.1, ht.2.trans_le (hVU.trans hUb)⟩) p q
  have hFi0 : 0 ≤ Fi :=
    integral_nonneg (fun x => mul_nonneg (sub_pos.mpr hsU).le
      (normGradSqFun_nonneg (g s) fi x))
  have hτi2 : U - s ≤ 2 := hτi2ρ.trans (by linarith only [hρ.2])
  have hδτ : δ * (U - s) ≤ 2 :=
    (mul_le_mul_of_nonneg_right hδ.2 (sub_pos.mpr hsU).le).trans
      (by simpa only [one_mul] using hτi2)
  have hFi : Fi ≤ (Module.finrank ℝ E : ℝ) / 2 + 2 := by
    have hh := hfloor.1
    change Fi ≤ (Module.finrank ℝ E : ℝ) / 2 - (U - s) * (-δ) at hh
    linarith only [hh, hδτ]
  have hproduct : ρ ^ 2 ≤ (U - s) * (V - s) := by
    simpa only [pow_two] using mul_le_mul hτi hτj hρ.1.le (sub_pos.mpr hsU).le
  have hΔsq : (U - V) ^ 2 ≤ ρ ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hΔρ) (add_nonneg hρ.1.le hΔ0)
    nlinarith only [hp]
  have hcoef : 2 * (U - V) ^ 2 / ((U - s) * (V - s)) ≤ 2 := by
    apply (div_le_iff₀ (mul_pos (sub_pos.mpr hsU) (sub_pos.mpr hsV))).2
    linarith only [hproduct, hΔsq]
  have hfirst : 2 * Ei / (V - s) ≤ 6 := by
    apply (div_le_iff₀ (sub_pos.mpr hsV)).2
    linarith only [hEi, hτj]
  have hupper : Hrel ≤ (Module.finrank ℝ E : ℝ) + 10 := calc
    Hrel ≤ 2 * Ei / (V - s) +
        2 * (U - V) ^ 2 / ((U - s) * (V - s)) * Fi := hage
    _ ≤ 6 + 2 * Fi := add_le_add hfirst (mul_le_mul_of_nonneg_right hcoef hFi0)
    _ ≤ (Module.finrank ℝ E : ℝ) + 10 := by linarith only [hFi]
  linarith only [hlower, hupper]

end RicciFlow.Bamler.Structure
