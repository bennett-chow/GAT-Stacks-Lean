/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Volume.SharpSublevel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.OrbifoldReduction
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.SublevelVolume

/-! # Sharp growth of the original orbifold Riemannian volume -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Topology ContDiff Manifold ENNReal
namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- The sharp upper volume bound includes the finite (possibly singular) compact
core, using the actual canonical orbifold measure on every original sublevel. -/
theorem SphericalExterior.sublevel_volume_five_halves (E : SphericalExterior g f)
    (hs : SolitonEquations g f) (hproper : IsProperMap (f : X → ℝ)) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ s : ℝ in atTop, g.volume.real {x | f x ≤ s} ≤ K * s ^ (5 / 2 : ℝ) := by
  let e := E.exterior
  let : MeasurableSpace E.Space := borel E.Space
  let : BorelSpace E.Space := ⟨rfl⟩
  let μ := g.volume
  let ν := riemannianVolumeMeasure model E.Space e.metric
  let : IsLocallyFiniteMeasure μ := g.hasVolume_volume.locallyFinite
  let T (s : ℝ) := {x : X | f x ≤ s}
  let U := e.project.target
  have ht (s : ℝ) : MeasurableSet (T s) := (isClosed_le f.continuous continuous_const).measurableSet
  have hf (s : ℝ) : μ (T s) ≠ ⊤ := (hs.compact_sublevels hproper s).measure_lt_top.ne
  have hm (s : ℝ) : ν {y | e.potential y ≤ s} = μ (T s ∩ U) := by
    have he : ν.map e.project = μ.restrict U := e.map_volume g.hasVolume_volume
    have h := congrArg (fun m : Measure X => m (T s)) he
    change ν.map e.project (T s) = μ.restrict U (T s) at h
    rw [Measure.map_apply (e.project.isOpenEmbedding e.full_source).continuous.measurable (ht s),
      Measure.restrict_apply (ht s)] at h
    have hpre : e.project ⁻¹' T s = {y | e.potential y ≤ s} := by
      ext y
      change f (e.project y) ≤ s ↔ _
      rw [e.potential_project]
      rfl
    rwa [hpre] at h
  have hextfin (s : ℝ) : ν {y | e.potential y ≤ s} ≠ ⊤ := by
    rw [hm]
    exact ((measure_mono inter_subset_left).trans_lt (hf s).lt_top).ne
  obtain ⟨K,hK,hbound⟩ := E.estimates.toSphericalLevelBounds.sublevel_volume_five_halves E.chart
    (e.soliton hs) (lt_add_one E.chart.start) (hextfin _)
  have hcompl : Uᶜ = T e.threshold := by ext x; simp [T,U,e.target_eq]
  have hc : μ Uᶜ ≠ ⊤ := hcompl ▸ hf _
  refine ⟨K + μ.real Uᶜ,add_nonneg hK ENNReal.toReal_nonneg,?_⟩
  filter_upwards [hbound,eventually_ge_atTop (1:ℝ)] with s h h₁
  have harea : μ.real (T s ∩ U) ≤ K * s ^ (5 / 2 : ℝ) :=
    (congrArg ENNReal.toReal (hm s).symm).le.trans h
  have hsplit : T s ⊆ (T s ∩ U) ∪ Uᶜ := fun x hx =>
    (em (x ∈ U)).elim (fun hu => Or.inl ⟨hx,hu⟩) Or.inr
  have hp : 1 ≤ s ^ (5 / 2 : ℝ) := Real.one_le_rpow h₁ (by norm_num)
  calc
    μ.real (T s) ≤ μ.real (T s ∩ U) + μ.real Uᶜ := by
      have hfin := ((measure_mono (μ := μ) (inter_subset_left (s := T s) (t := U))).trans_lt
        (hf s).lt_top).ne
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin,hc⟩)
        ((measure_mono hsplit).trans (measure_union_le _ _))).trans_eq (ENNReal.toReal_add hfin hc)
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add harea (le_mul_of_one_le_right ENNReal.toReal_nonneg hp)

end BryantOrbifold
