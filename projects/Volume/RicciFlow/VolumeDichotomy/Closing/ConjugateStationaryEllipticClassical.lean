/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryClassicalEquation
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationarySpatialJets
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryEllipticExtension

/-! # Bounded classical elliptic solutions across the same cubic spatial deleted set -/

noncomputable section
open Set MeasureTheory Metric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy.Closing
section Stationary
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "I" => Fin (Module.finrank ℝ E)

/-- A classical spatial equation supplies the full compact-test equation on an
artificial stationary product, retaining the same coefficients and field. -/
theorem stationary_weak_equation_of_classical_elliptic
    {O : Set E} (op : IsOpen O) {a : E → Matrix I I ℝ} {b : E → I → ℝ} {u : E → ℝ}
    (sa : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) O)
    (sb : ∀ i, ContDiffOn ℝ ∞ (fun x => b x i) O) (su : ContDiffOn ℝ ∞ u O)
    (equation : ∀ x ∈ O,
      -(∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
        (chartModelBasis E i) (chartModelBasis E j)) +
      (∑ i, b x i * fderiv ℝ u x (chartModelBasis E i)) = 0) :
    StationaryPotentialDistributionalEquation (modelHaar (E := E))
      (fun z => a z.2) (fun z => b z.2) 0 (fun z => u z.2) (univ ×ˢ O) := by
  have productOpen : IsOpen (univ ×ˢ O : Set (ℝ × E)) := isOpen_univ.prod op
  have maps : MapsTo (Prod.snd : ℝ × E → E) (univ ×ˢ O) O := fun z hz => hz.2
  apply stationaryPotentialDistributionalEquation_of_classical
    (A := fun z => a z.2) (β := fun z => b z.2) (c := 0) (u := fun z => u z.2)
    productOpen
    (fun i j => (sa i j).comp contDiff_snd.contDiffOn maps)
    (fun i => (sb i).comp contDiff_snd.contDiffOn maps) contDiffOn_const
    (su.comp contDiff_snd.contDiffOn maps)
  rintro ⟨t, x⟩ hx
  have diff := (su.contDiffAt (op.mem_nhds hx.2)).differentiableAt (by simp)
  change -(∑ i, ∑ j, a x i j *
    fderiv ℝ (fderiv ℝ (fun z : ℝ × E => u z.2)) (t, x)
      (0, chartModelBasis E i) (0, chartModelBasis E j)) +
    (∑ i, b x i * fderiv ℝ (fun z : ℝ × E => u z.2) (t, x)
      (0, chartModelBasis E i)) +
    fderiv ℝ (fun z : ℝ × E => u z.2) (t, x) (1, 0) + 0 * u x = 0
  simp_rw [stationary_spatial_second_jet op su hx.2 t 0 0,
    stationary_spatial_first_jet diff t 0, stationary_spatial_first_jet diff t 1 0]
  simpa only [ContinuousLinearMap.map_zero, zero_mul, add_zero] using equation x hx.2

end Stationary
private abbrev V := EuclideanSpace ℝ (Fin 4)
local notation "I" => Fin (Module.finrank ℝ V)

/-- Cubic spatial tubes remove the singular set of a bounded classical elliptic
solution. No H¹ extension and no continuity of the original deleted-set values
is required. The original field is preserved at every regular point. -/
theorem exists_smooth_extension_of_bounded_classical_elliptic_and_cubic_tubes
    {O S : Set V} (openO : IsOpen O) (closedS : IsClosed S)
    {C R : ℝ} (hR : 0 < R)
    (tube : ∀ r, 0 < r → r < R →
      volume (thickening r S) < ⊤ ∧ volume.real (thickening r S) ≤ C * r ^ 3)
    {a : V → Matrix I I ℝ} {b : V → I → ℝ} {u : V → ℝ}
    (sa : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) O)
    (sb : ∀ i, ContDiffOn ℝ ∞ (fun x => b x i) O)
    (positive : ∀ x ∈ O, (a x).PosDef)
    (meas : Measurable u)
    (bounded : ∀ K, IsCompact K → K ⊆ O → ∃ B, ∀ x ∈ K, ‖u x‖ ≤ B)
    (smooth : ContDiffOn ℝ ∞ u (O \ S))
    (equation : ∀ x ∈ O \ S,
      -(∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
        (chartModelBasis V i) (chartModelBasis V j)) +
      (∑ i, b x i * fderiv ℝ u x (chartModelBasis V i)) = 0)
    {p : V} (hp : p ∈ O) :
    ∃ (U : Set V) (v : V → ℝ), IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧
      ContDiffOn ℝ ∞ v U ∧ EqOn u v (U \ S) := by
  have weak := stationary_weak_equation_of_classical_elliptic (openO.sdiff closedS)
    (fun i j => (sa i j).mono sdiff_subset) (fun i => (sb i).mono sdiff_subset)
    smooth equation
  have same : (univ ×ˢ (O \ S) : Set (ℝ × V)) =
      (univ ×ˢ O) \ (Prod.snd ⁻¹' S) := by
    ext z
    simp only [mem_prod, mem_univ, true_and, mem_sdiff, mem_preimage]
  apply exists_spatial_extension_of_bounded_stationary_weak_equation_and_cubic_tubes
    (A := fun z => a z.2) (β := fun z => b z.2) (u := u) openO closedS hR tube
    (fun i j => (sa i j).comp contDiff_snd.contDiffOn (fun z hz => hz.2))
    (fun i => (sb i).comp contDiff_snd.contDiffOn (fun z hz => hz.2))
    (fun z hz => positive z.2 hz.2) ?_ bounded ?_ smooth.continuousOn hp
  · have hmeas : @Measurable V ℝ (borel V) (inferInstance : MeasurableSpace ℝ) u :=
      (BorelSpace.measurable_eq (α := V)) ▸ meas
    let : MeasurableSpace V := borel V
    let : BorelSpace V := ⟨rfl⟩
    have h : StronglyMeasurable (fun z : ℝ × V => u z.2) :=
      hmeas.stronglyMeasurable.comp_measurable
        (measurable_snd : Measurable (Prod.snd : ℝ × V → V))
    exact h.aestronglyMeasurable
  · simpa only [same] using weak

end RicciFlow.VolumeDichotomy.Closing
