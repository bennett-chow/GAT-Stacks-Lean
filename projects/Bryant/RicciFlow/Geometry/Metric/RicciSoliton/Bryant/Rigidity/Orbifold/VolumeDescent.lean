/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.VolumeSheets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.SmoothExteriorVolume

/-! # Descent of the averaged volume of an orbifold chart -/

set_option autoImplicit false
noncomputable section
open Function Set Filter Manifold MeasureTheory BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace BryantOrbifold

variable {X : Type*} [TopologicalSpace X] {A : Atlas X}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
private local instance (c : Chart X) : MeasurableSpace c.Domain := borel c.Domain
private local instance (c : Chart X) : BorelSpace c.Domain := ⟨rfl⟩

/-- The pushforward of the ordinary metric volume of one chart divided by the order
of its effective group. It is a Borel measure on the whole underlying space. -/
def RiemannianMetric.chartMeasure (g : RiemannianMetric A) (p : X) : Measure X :=
  ((Nat.card (A.chart p).group : ℝ≥0∞)⁻¹) • Measure.map (A.chart p).project
    (riemannianVolumeMeasure model (A.chart p).Domain (g.lift p))

theorem RiemannianMetric.chartMeasure_apply (g : RiemannianMetric A) (p : X)
    {S : Set X} (hS : MeasurableSet S) :
    g.chartMeasure p S = riemannianVolumeMeasure model (A.chart p).Domain (g.lift p)
      ((A.chart p).project ⁻¹' S) / Nat.card (A.chart p).group := by
  rw [chartMeasure, Measure.smul_apply,
    Measure.map_apply (A.chart p).continuous_project.measurable hS,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

namespace Atlas.Sheets

/-- A smooth partial chart maps measurable sets in its domain to measurable sets. -/
private theorem measurable_image {p q : X} (T : PartialDiffeomorph model model
    (A.chart q).Domain (A.chart p).Domain ∞) {B : Set (A.chart q).Domain}
    (hB : MeasurableSet B) (hT : B ⊆ T.source) : MeasurableSet (T '' B) := by
  have he := T.toOpenPartialHomeomorph.isOpenEmbedding_restrict.measurableEmbedding
  have h := he.measurableSet_image.mpr (continuous_subtype_val.measurable hB)
  convert h using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hT hx⟩, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, hx, rfl⟩

/-- On an evenly covered neighborhood the full preimage measure is the order of the
local group times the degree-one volume. The chart normalization cancels that order. -/
theorem chartMeasure_eq (g : RiemannianMetric A) {p q : X} {u : (A.chart p).Domain}
    (T : A.Sheets p q u) (hq : A.Regular q) {S : Set X} (hS : MeasurableSet S)
    (hsub : S ⊆ (A.chart q).project '' (T.window : Set (A.chart q).Domain)) :
    g.chartMeasure p S = g.chartMeasure q S := by
  classical
  let c := A.chart p
  let d := A.chart q
  let _ : Finite c.group := c.finite
  let _ : Fintype c.group := Fintype.ofFinite _
  let B := d.project ⁻¹' S
  have hB : MeasurableSet B := d.continuous_project.measurable hS
  have hπ := A.injective_project_of_regular q hq
  have hBU : B ⊆ T.window := by
    intro z hz
    obtain ⟨w, hw, he⟩ := hsub hz
    exact hπ he ▸ hw
  let sheets (γ : c.group) := (T.branch γ).lift '' B
  have hme (γ : c.group) : MeasurableSet (sheets γ) :=
    measurable_image (T.branch γ).lift hB (hBU.trans (T.source γ))
  have hprojection (γ : c.group) {z : d.Domain} (hz : z ∈ B) :
      c.project ((T.branch γ).lift z) = d.project z :=
    (T.branch γ).over_base _ (T.source γ (hBU hz))
  have hdis : Pairwise (Disjoint on sheets) := by
    intro γ δ hd
    apply Set.disjoint_left.mpr
    rintro _ ⟨w, hw, rfl⟩ ⟨z, hz, he⟩
    have heq : z = w := hπ ((hprojection δ hz).symm.trans
      ((congrArg c.project he).trans (hprojection γ hw)))
    subst z
    exact hd (T.distinct w (hBU hw) he.symm)
  have hunion : c.project ⁻¹' S = ⋃ γ, sheets γ := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, he⟩ := hsub hz
      have hwB : w ∈ B := by
        change d.project w ∈ S
        rwa [he]
      obtain ⟨γ, hγ⟩ := c.exhaust_fiber (T.distinct w hw) z
        (fun γ => he.symm.trans (hprojection γ hwB).symm)
      exact mem_iUnion.mpr ⟨γ, w, hwB, hγ⟩
    · intro hz
      obtain ⟨γ, w, hw, rfl⟩ := mem_iUnion.mp hz
      change c.project ((T.branch γ).lift w) ∈ S
      rwa [hprojection γ hw]
  let vol (a : X) := riemannianVolumeMeasure model (A.chart a).Domain (g.lift a)
  have hvol (γ : c.group) : vol p (sheets γ) = vol q B := by
    have hh := setLIntegral_image_partialDiffeomorph (T.branch γ).lift (g.lift q) (g.lift p)
      T.window (T.source γ) (fun z hz => g.change_inner q p _ _ (T.branch γ) z (T.source γ hz))
      hB hBU (fun _ => (1 : ℝ≥0∞))
    simpa only [setLIntegral_one] using hh
  have : Subsingleton d.group := hq
  have hcard : Nat.card d.group = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  rw [g.chartMeasure_apply p hS, g.chartMeasure_apply q hS]
  change vol p (c.project ⁻¹' S) / (Nat.card c.group : ℝ≥0∞) = vol q B / (Nat.card d.group : ℝ≥0∞)
  rw [hcard, Nat.cast_one, div_one, hunion, measure_iUnion hdis hme]
  simp only [hvol, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]
  rw [mul_comm, ENNReal.mul_div_cancel_right (by positivity) (by simp)]

end Atlas.Sheets
end BryantOrbifold
