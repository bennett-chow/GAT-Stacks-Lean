/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The physical potential integral in a prescribed regular chart

These identities use the actual transition probability of the indicated
pole. They hold for Borel chart tests with arbitrary boundary mass and are
compatible with finite disjoint chart cores.
-/

noncomputable section
open Set MeasureTheory DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow
open scoped Manifold Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

/-- Every measurable chart piece integrates a function of the actual
kernel density against the moving-pole measure by using ordinary metric volume. -/
theorem closedRegularChart_integral_kernel_observation {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart)
    (p : F.SpaceTime) {s : ℝ} (hs : s ∈ φ.openTimes) (hp : s < p.time)
    (G : ℝ → ℝ) (C : Set φ.Carrier) (hC : MeasurableSet C) :
    let τ := (⟨s, φ.times_subset hs.1⟩ : I)
    let e := φ.slice ⟨s, hs.1⟩
    let k (y : F.Slice τ) := F.regularPartHeatKernel p ⟨τ, y⟩
    (∫ y in e '' C, G (k y) ∂F.kernel τ p.time hp.le p.point) =
      ∫ z in C, k (e z) * G (k (e z))
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s) := by
  intro τ e k
  let : BorelSpace φ.Carrier := ⟨rfl⟩
  let μ := F.kernel τ p.time hp.le p.point
  let ν := riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)
  have he : MeasurableEmbedding e := φ.measurableEmbedding_slice_of_sigmaCompact hs.1
  have density := comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl φ p hs hp
  have obs (z : φ.Carrier) : k (e z) = φ.kernelDensity p s z :=
    regularPartHeatKernel_toSpaceTime_eq hI hIl φ p hs hp z
  have ts := φ.mem_kernelTimes_of_mem_nhdsWithin hI hs.2 (φ.times_subset hs.1) p.time.2 hp
  have km : Measurable (fun z => ENNReal.ofReal (k (e z))) :=
    ((φ.continuous_kernelDensity p ts).congr (fun z => (obs z).symm)).measurable.ennreal_ofReal
  have hpulled : MeasurePreserving e (μ.comap e) (μ.restrict (range e)) := ⟨he.measurable,
    he.map_comap μ⟩
  have pull := hpulled.setIntegral_image_emb he (fun y => G (k y)) C
  rw [Measure.restrict_restrict (he.measurableSet_image.mpr hC),
    inter_eq_left.mpr (image_subset_range e C)] at pull
  rw [pull]
  change _ = ∫ z in C, k (e z) * G (k (e z)) ∂ν
  change (∫ z in C, G (k (e z)) ∂μ.comap e) = _
  change μ.comap e = ν.withDensity (fun z => ENNReal.ofReal (k (e z))) at density
  rw [density, setIntegral_withDensity_eq_setIntegral_toReal_smul km
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hC]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal ((φ.kernelDensity_nonneg p ts z).trans (obs z).ge), smul_eq_mul]

/-- The normalized logarithmic potential on a chart image is exactly
the signed volume integral obtained from the original compact comparisons.
The integrand on the volume side is continuous even at zero density. -/
theorem closedRegularChart_integral_kernel_potential {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart)
    (p : F.SpaceTime) {s : ℝ} (hs : s ∈ φ.openTimes) (hp : s < p.time)
    (A : ℝ) (C : Set φ.Carrier) (hC : MeasurableSet C) :
    let τ := (⟨s, φ.times_subset hs.1⟩ : I)
    let e := φ.slice ⟨s, hs.1⟩
    let k (y : F.Slice τ) := F.regularPartHeatKernel p ⟨τ, y⟩
    (∫ y in e '' C, -Real.log (k y) - A ∂F.kernel τ p.time hp.le p.point) =
      ∫ z in C, Real.negMulLog (k (e z)) - A * k (e z)
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s) := by
  intro τ e k
  rw [closedRegularChart_integral_kernel_observation hI hIl φ p hs hp (fun a => -Real.log a - A)
    C hC]
  apply integral_congr_ae
  filter_upwards with z
  rw [Real.negMulLog_def]
  ring

end RicciFlow.VolumeDichotomy
