/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CanonicalKernelDomination

/-! # The classical conjugate density of every original physical transition row -/

noncomputable section
open Set Filter Function Manifold DifferentialGeometry Bamler MeasureTheory
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
  (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g (-f) 0)
  {F : MetricFlow.{v} (Iio (0 : ℝ))} (e : SliceCoordinates M F)
  {d : Iio (0 : ℝ) → M → M → ℝ≥0∞}
  (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞)
    (fun _ u x => laplacian (LeviCivita g) g u x + g.inner x (gradFun g f x) (gradientFun g u x)))
local notation "Φ" => canonicalFlowDiffeomorph g (-f) 0 hc hs
local notation "G" => canonicalMetricFamily g (-f) 0 hc hs

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include he in
/-- Pushing a true transition measure to the canonical coordinates of its
earlier slice gives precisely the classical conjugate density. The mass
inequality for the constructed kernel becomes an equality by minimality and
the unit mass of the original row. -/
theorem map_transition_eq_canonical_density {a b : ℝ} {K : KernelFunction M}
    (hK : VolumeControlledKernel G a b K) (t : Iio (0 : ℝ)) (s : Iio (t : ℝ))
    (has : a ≤ s) (htb : (t : ℝ) < b) (x : M) :
    (backwardProbabilityIn e t (Φ t x) s : Measure M).map (Φ s).symm =
      (riemannianVolumeMeasure I₄ M (G s)).withDensity (fun y => ENNReal.ofReal (K x t y s)) := by
  let r : Iio (0 : ℝ) := ⟨s,(mem_Iio.mp s.property).trans (mem_Iio.mp t.property)⟩
  let μ := (backwardProbabilityIn e t (Φ t x) s : Measure M).map (Φ s).symm
  let m := riemannianVolumeMeasure I₄ M (G s)
  let k := fun y => K x t y s
  let ν := m.withDensity (fun y => ENNReal.ofReal (k y))
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    ((backwardProbabilityIn e t (Φ t x) s : Measure M).map (Φ s).symm))
  have hk : Continuous k := by
    apply continuousOn_univ.mp
    exact hK.smooth.continuousOn.comp
      ((continuousOn_const.prodMk continuousOn_const).prodMk
        (continuousOn_const.prodMk continuousOn_id))
      (fun _ _ => ⟨has,s.property,htb.le⟩)
  have hpos (y : M) : 0 ≤ k y := hK.nonneg ((t,x),(s,y)) ⟨has,s.property,htb.le⟩
  have hm := hK.earlierMass s t has s.property htb.le x
  have hmass : ν univ ≤ 1 := by
    rw [show ν univ = _ from withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hm.1 (Eventually.of_forall hpos)]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hm.2
  let : IsFiniteMeasure ν := ⟨lt_of_le_of_lt hmass (by simp)⟩
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc 4) M
  let : MetricSpace M := (e t).isEmbedding.comapMetricSpace (e t)
  have hdom : μ ≤ ν := by
    have hh := measure_le_smul_of_contMDiff_tests (I := I₄) μ ν 1 (fun φ hφ hφc hp => by
      simp only [NNReal.coe_one,one_mul]
      rw [show (∫ y, φ y ∂μ) = _ from integral_map
        (Φ s).symm.continuous.measurable.aemeasurable hφ.continuous.aestronglyMeasurable]
      change (∫ y, (φ ∘ (Φ s).symm) y ∂(backwardProbabilityIn e t (Φ t x) s : Measure M)) ≤ _
      rw [integral_backwardProbabilityIn e t (Φ t x) s (hφ.continuous.comp (Φ s).symm.continuous)]
      rw [show (∫ y, φ y ∂ν) = _ from integral_withDensity_eq_integral_toReal_smul
        hk.measurable.ennreal_ofReal (by simp) φ]
      simp only [ENNReal.toReal_ofReal (hpos _),smul_eq_mul]
      have h := kernelEvolutionIn_le_canonical_compactData g f hc hs e he hK r t has s.property
        htb φ hφ hφc hp x
      change kernelEvolutionIn e r _ t _ ≤ ∫ y, K x t y r * φ y ∂riemannianVolumeMeasure I₄ M (G r)
      simpa only [compactDataEvolution,ite_eq_right (show (t : ℝ) ≠ r from
        (mem_Iio.mp s.property).ne')] using h)
    simpa only [one_smul] using hh
  change μ = ν
  exact Measure.eq_of_le_of_measure_univ_eq hdom
    (le_antisymm (hdom _) (hmass.trans_eq (measure_univ (μ := μ)).symm))

include he in
/-- Integration of an arbitrary continuous compact test in the canonical
coordinates gives the original kernel evolution at a positive time gap. -/
theorem kernelEvolutionIn_eq_canonical_compactData {a b : ℝ} {K : KernelFunction M}
    (hK : VolumeControlledKernel G a b K) (r t : Iio (0 : ℝ)) (hrt : r < t)
    (har : a ≤ r) (htb : (t : ℝ) < b) {φ : M → ℝ} (hφ : Continuous φ) (x : M) :
    kernelEvolutionIn e r φ t (Φ t x) =
      compactDataEvolution G K r (φ ∘ Φ r) t x := by
  let s : Iio (t : ℝ) := ⟨r,hrt⟩
  let μ := (backwardProbabilityIn e t (Φ t x) s : Measure M)
  let k := fun y => K x t y r
  have hk : Continuous k := by
    apply continuousOn_univ.mp
    exact hK.smooth.continuousOn.comp
      ((continuousOn_const.prodMk continuousOn_const).prodMk
        (continuousOn_const.prodMk continuousOn_id))
      (fun _ _ => ⟨har,hrt,htb.le⟩)
  have hp (y : M) : 0 ≤ k y := hK.nonneg ((t,x),(r,y)) ⟨har,hrt,htb.le⟩
  have hid := map_transition_eq_canonical_density g f hc hs e he hK t s har htb x
  have h := congrArg (fun m : Measure M => ∫ z, (φ ∘ Φ r) z ∂m) hid
  change (∫ z, (φ ∘ Φ r) z ∂(μ.map (Φ r).symm)) =
    ∫ z, (φ ∘ Φ r) z ∂((riemannianVolumeMeasure I₄ M (G r)).withDensity
      (fun z => ENNReal.ofReal (k z))) at h
  rw [integral_map (Φ r).symm.continuous.measurable.aemeasurable
    (hφ.comp (Φ r).continuous).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hk.measurable.ennreal_ofReal (by simp)] at h
  simp only [Function.comp_apply,(Φ r).apply_symm_apply,ENNReal.toReal_ofReal (hp _),
    smul_eq_mul] at h
  rw [← integral_backwardProbabilityIn e t (Φ t x) s hφ]
  simpa only [μ,k,Function.comp_apply,compactDataEvolution,ite_eq_right
    (show (t : ℝ) ≠ r from (show (r : ℝ) < t from hrt).ne')] using h

end BryantBlueprint.SphericalEnd
