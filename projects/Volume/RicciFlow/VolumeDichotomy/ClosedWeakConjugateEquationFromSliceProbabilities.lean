/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPoleMixturesFromChartVolume

/-! # The weak conjugate equation for mixtures of probability densities in a metric chart -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff Topology

namespace RicciFlow.VolumeDichotomy
open Closing

/-- On an open chart cylinder, a positive continuous volume Jacobian and the actual
slice-mass bound suffice to pass the weak conjugate equation through a pole mixture.
The pointwise bounds used to obtain the individual weak equations may vary by pole. -/
theorem stationaryPotentialDistributionalEquation_of_weighted_pole_mixture
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace P]
    (poles : Measure P) [IsFiniteMeasure poles] (ν : Measure V) [SFinite ν]
    {T : Set ℝ} {U : Set V} (ot : IsOpen T) (ou : IsOpen U)
    {A : ℝ × V → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ}
    {β : ℝ × V → Fin (Module.finrank ℝ V) → ℝ} {c : ℝ × V → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) (T ×ˢ U))
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) (T ×ˢ U))
    (sc : ContDiffOn ℝ ∞ c (T ×ˢ U))
    (u : P → ℝ × V → ℝ) (joint : Measurable (Function.uncurry u))
    (w : ℝ × V → ℝ) (cont : ContinuousOn w (T ×ˢ U)) (pos : ∀ z ∈ T ×ˢ U, 0 < w z)
    (nonneg : ∀ p z, z ∈ T ×ˢ U → 0 ≤ u p z)
    (mass : ∀ᵐ p ∂poles, ∀ t ∈ T,
      (ν.withDensity (fun y => ENNReal.ofReal (w (t, y) * u p (t, y)))) U ≤ 1)
    (weak : ∀ᵐ p ∂poles, StationaryPotentialDistributionalEquation ν A β c (u p) (T ×ˢ U)) :
    StationaryPotentialDistributionalEquation ν A β c (fun z => ∫ p, u p z ∂poles) (T ×ˢ U) := by
  apply stationaryPotentialDistributionalEquation_pole_mixture poles ν (ot.prod ou)
    sA sB sc u _ weak
  intro K compact inChart
  let J := Prod.fst '' K
  let D := Prod.snd '' K
  have time : IsCompact J := compact.image continuous_fst
  have space : IsCompact D := compact.image continuous_snd
  have jt : J ⊆ T := by rintro _ ⟨z,hz,rfl⟩; exact (inChart hz).1
  have du : D ⊆ U := by rintro _ ⟨z,hz,rfl⟩; exact (inChart hz).2
  have sub : J ×ˢ D ⊆ T ×ˢ U := Set.prod_mono jt du
  apply integrable_pole_mixture_of_weighted_chart_mass poles ν u joint time space w
    (cont.mono sub) (fun z h => pos z (sub h)) (fun p z h => nonneg p z (sub h)) _
    (fun z hz => ⟨mem_image_of_mem _ hz,mem_image_of_mem _ hz⟩)
  filter_upwards [mass] with p hp
  filter_upwards [ae_restrict_mem time.measurableSet] with t ht
  exact (measure_mono du).trans (hp t (jt ht))

end RicciFlow.VolumeDichotomy
