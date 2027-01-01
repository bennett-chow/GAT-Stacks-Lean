/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming terminal estimates.
-/
import RestrictTerminalData
import RestrictHigherDensity
import AdaptedPower

/-! # The incoming metrics and both volumes over a common set of labels

The label set is chosen after the two bounds on the target have been obtained.
Keep the target reference measure fixed when taking the two density estimates.
The reference measure itself restricts to the selected labels. No assertion
about intrinsic distances on an arbitrary smaller open is used.
-/

noncomputable section

open Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    {Y : Type*} [MeasurableSpace Y] {l : N → Y} {S : Set Y}

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (D : TopologicalSpace.Opens N) : MeasurableSpace D := borel D
private local instance (D : TopologicalSpace.Opens N) : BorelSpace D := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- The factorial normalization commutes with both maps. This identity
also applies to the terminal metric with the same inclusion. -/
theorem open_metric_pushforward (D : TopologicalSpace.Opens N) [SigmaCompactSpace D]
    (hl : Measurable l) (hS : MeasurableSet S) (hD : ∀ x, x ∈ D ↔ l x ∈ S)
    (k : SmoothRiemannianMetric II N) (F : ENNReal) :
    (F • riemannianVolumeMeasure II D (k.restrictOpen D)).map (fun x : D => l x) =
      ((F • riemannianVolumeMeasure II N k).map l).restrict S := by
  have hj : Measurable (Subtype.val : D → N) := continuous_subtype_val.measurable
  have he : (D : Set N) = l ⁻¹' S := Set.ext hD
  change (F • riemannianVolumeMeasure II D (k.restrictOpen D)).map
    (l ∘ (Subtype.val : D → N)) = _
  rw [← Measure.map_map hl hj, Measure.map_smul F hj.aemeasurable,
    map_riemannianVolumeMeasure_restrictOpen k D, Measure.restrict_map hl hS,
    Measure.restrict_smul, he]

set_option maxHeartbeats 750000 in
-- The two open subtypes carry dependent metrics and measure instances.
/-- A single preimage carries the restricted terminal data, source
measure, physical moment, reference measure and both target estimates.
The metric and slope constants and the physical exponent are unchanged. -/
theorem TerminalData.common_open
    {h k : SmoothRiemannianMetric II N} {m U : N → ℝ} {β σ : Form E N 2}
    {a c C : ℝ} (hin : TerminalData h k m U β σ a c C)
    {V : Type*} [MeasurableSpace V] {i : N → V} (hi : MeasurableEmbedding i)
    {μ : Measure V} (hm : adaptedVolume h m = μ.comap i)
    {p : ℝ} (hp : Integrable (fun x => m x ^ p) (riemannianVolumeMeasure II N h))
    (hl : Measurable l) {kβ : SmoothRiemannianMetric II N} {θ : Measure Y}
    {F : ENNReal} (hb : (F • riemannianVolumeMeasure II N kβ).map l = θ)
    (hμ : HasHigherDensity ((μ.comap i).map l) θ)
    (hk : HasHigherDensity ((F • riemannianVolumeMeasure II N k).map l) θ)
    (D : TopologicalSpace.Opens N) [SigmaCompactSpace D]
    (hS : MeasurableSet S) (hD : ∀ x, x ∈ D ↔ l x ∈ S) :
    let j := (Subtype.val : D → N)
    let L := l ∘ j
    let H := h.restrictOpen D
    let K := k.restrictOpen D
    let M := m ∘ j
    TerminalData H K M (U ∘ j)
      (DifferentialForm.pullback j contMDiff_subtype_val β)
      (DifferentialForm.pullback j contMDiff_subtype_val σ) a c C ∧
    adaptedVolume H M = μ.comap (i ∘ j) ∧
    Integrable (fun x => M x ^ p) (riemannianVolumeMeasure II D H) ∧
    (F • riemannianVolumeMeasure II D (kβ.restrictOpen D)).map L = θ.restrict S ∧
    HasHigherDensity ((adaptedVolume H M).map L) θ ∧
    HasHigherDensity ((F • riemannianVolumeMeasure II D K).map L) θ := by
  intro j L H K M
  refine ⟨hin.restrictOpen D, open_measure D h m hi μ hm,
    integrable_on_open_metric D h hp, ?_, ?_, ?_⟩
  · exact (open_metric_pushforward D hl hS hD kβ F).trans (congrArg (·.restrict S) hb)
  · have hvol : adaptedVolume H M = (μ.comap i).comap j :=
      (adaptedVolume_restrictOpen D h m).trans (congrArg (fun ν : Measure N => ν.comap j) hm)
    rw [hvol]
    exact higher_density_on_open D hl hS hD hμ
  rw [show (F • riemannianVolumeMeasure II D K).map L =
    ((F • riemannianVolumeMeasure II N k).map l).restrict S from
      open_metric_pushforward D hl hS hD k F]
  exact restrict_higher_density hS hk

end MMPCheck
end
