/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.EndChart
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.MeasureLocalization
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Volume
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.ChartVolume

/-! # Comparison of orbifold volume with Euclidean end-coordinate Haar measure

On the regular exterior the centered chart projection is injective and its group has
order one. The ordinary change-of-variables formula on each inverse lift therefore
uses the same Gram determinant as the ADM chart. Local measure comparison then extends
to the whole exterior.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace BryantOrbifold.EuclideanEnd
variable {X : Type*} [TopologicalSpace X] {A : Atlas X}

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- Upper bound for the volume in the same global coordinates used by the end metric. -/
theorem volume_image_restrict_le [SecondCountableTopology X] (e : EuclideanEnd A)
    (g : RiemannianMetric A) {μ : Measure X} (hμ : g.HasVolume μ)
    {G : Fin 4 → Fin 4 → V → ℝ} (hG : e.Components g G) {U : Set V}
    (hU : IsOpen U) (hsub : U ⊆ e.chart.source) {C : ℝ} (hC : ∀ y ∈ U, coordDensity G y ≤ C) :
    μ.restrict (e.chart '' U) ≤ ENNReal.ofReal C • Measure.map e.chart
      ((modelHaar (E := V)).restrict U) := by
  let haar := modelHaar (E := V)
  have hme := (e.chart.continuousOn.mono hsub).aemeasurable (μ := haar) hU.measurableSet
  apply restrict_le_of_locally_le (e.chart.isOpen_image_of_subset_source hU hsub).measurableSet
  intro p hp
  obtain ⟨y₀, hy₀, rfl⟩ := hp
  let p := e.chart y₀
  obtain ⟨P, hyP⟩ := e.exists_patch (hsub hy₀)
  have hpreg := e.regular p (e.chart.map_source (hsub hy₀))
  have hπ := A.injective_project_of_regular p hpreg
  let c := A.chart p
  have : Subsingleton c.group := hpreg
  have hcard : Nat.card c.group = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  let W := U ∩ P.domain
  refine ⟨e.chart '' W, e.chart.isOpen_image_of_subset_source (hU.inter P.open_domain)
    (inter_subset_left.trans hsub), ⟨y₀, ⟨hy₀, hyP⟩, rfl⟩, ?_⟩
  intro S hS hSw
  let B := U ∩ e.chart ⁻¹' S
  have hB : MeasurableSet B := by
    have h := hS.preimage (e.chart.continuousOn.mono hsub).domRestrict.measurable
    have hi := (MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image' h
    convert hi using 1
    ext x
    simp [B, and_comm]
  have hBP (x : V) (hx : x ∈ B) : x ∈ P.domain := by
    obtain ⟨w, hw, hew⟩ := hSw hx.2
    have heq := e.chart.injOn (hsub hw.1) (hsub hx.1) hew
    exact heq ▸ hw.2
  have hpres : c.project ⁻¹' S = P.lift '' B := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, he⟩ := hSw hz
      have hyB : y ∈ B := ⟨hy.1, by
        change e.chart y ∈ S
        rwa [he]⟩
      exact ⟨y, hyB, hπ ((P.over_base y hy.2).trans he)⟩
    · rintro ⟨y, hy, rfl⟩
      change c.project (P.lift y) ∈ S
      rw [P.over_base y (hBP y hy)]
      exact hy.2
  have hSr : S ⊆ range c.project := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hSw hz
    exact ⟨P.lift y, P.over_base y hy.2⟩
  have hvol := riemannianVolumeMeasure_image_param_eq (g.lift p) (massChartC1 P.lift) hB
    (fun y hy => P.lift_source (hBP y hy))
  change riemannianVolumeMeasure model c.Domain (g.lift p) (P.lift '' B) =
    ∫⁻ y in B, ENNReal.ofReal (paramDensity (g.lift p) P.lift y) ∂haar at hvol
  rw [hμ p S hS hSr]
  change riemannianVolumeMeasure model c.Domain (g.lift p) (c.project ⁻¹' S) /
    (Nat.card c.group : ℝ≥0∞) ≤ _
  rw [hcard, Nat.cast_one, div_one, hpres, hvol, Measure.smul_apply,
    Measure.map_apply_of_aemeasurable hme hS]
  have hb : haar.restrict U (e.chart ⁻¹' S) = haar B := by
    rw [Measure.restrict_apply' hU.measurableSet, inter_comm]
  rw [hb]
  calc
    _ ≤ ∫⁻ _ in B, ENNReal.ofReal C ∂haar := by
      apply setLIntegral_mono' hB
      intro y hy
      rw [P.paramDensity_eq g hG y (hBP y hy)]
      exact ENNReal.ofReal_le_ofReal (hC y hy.1)
    _ = _ := by simp [smul_eq_mul]

end BryantOrbifold.EuclideanEnd
