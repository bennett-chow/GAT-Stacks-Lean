/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.LengthVolume
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Conformal
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Orbifold Riemannian volume under conformal change -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology ENNReal

namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] {A : Atlas X}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

namespace RiemannianMetric

/-- The chart measure of a measurable part of one chart is an actual pushforward,
including the orbifold group-order factor. -/
theorem HasVolume.restrict_eq {g : RiemannianMetric A} {μ : Measure X} (hμ : g.HasVolume μ)
    (p : X) {s : Set X} (hs : MeasurableSet s) (hsub : s ⊆ range (A.chart p).project) :
    let _ : MeasurableSpace (A.chart p).Domain := borel _
    μ.restrict s = (Nat.card (A.chart p).group : ℝ≥0∞)⁻¹ • Measure.map (A.chart p).project
      ((riemannianVolumeMeasure model _ (g.lift p)).restrict ((A.chart p).project ⁻¹' s)) := by
  let c := A.chart p
  let : MeasurableSpace c.Domain := borel _
  let : BorelSpace c.Domain := ⟨rfl⟩
  have hπ : Measurable c.project := c.continuous_project.measurable
  ext b hb
  rw [Measure.restrict_apply hb, hμ p _ (hb.inter hs) (inter_subset_right.trans hsub),
    Measure.smul_apply, Measure.map_apply hπ hb, Measure.restrict_apply (hπ hb),
    preimage_inter, div_eq_mul_inv]
  exact mul_comm _ _

/-- A nonnegative measurable function can be integrated directly on a full
uniformizing chart with normalization by its finite group order. -/
theorem HasVolume.setLIntegral_eq {g : RiemannianMetric A} {μ : Measure X} (hμ : g.HasVolume μ)
    (p : X) {s : Set X} (hs : MeasurableSet s) (hsub : s ⊆ range (A.chart p).project)
    {F : X → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x in s, F x ∂μ) = (Nat.card (A.chart p).group : ℝ≥0∞)⁻¹ *
      ∫⁻ z in (A.chart p).project ⁻¹' s, F ((A.chart p).project z)
        ∂riemannianVolumeMeasure model _ (g.lift p) := by
  let : MeasurableSpace (A.chart p).Domain := borel _
  let : BorelSpace (A.chart p).Domain := ⟨rfl⟩
  rw [hμ.restrict_eq p hs hsub, lintegral_smul_measure, lintegral_map hF
    (A.chart p).continuous_project.measurable]
  rfl

/-- In dimension four the determinant density of an exponential conformal change
is the fourth power of its length multiplier. -/
theorem volumeDensity_conformal (g : RiemannianMetric A) (exponent : SmoothFunction A)
    (p : X) (z : (A.chart p).Domain) :
    riemannianVolumeDensity (g.lift p) ((g.conformal exponent).lift p) z =
      Real.exp (4 * exponent ((A.chart p).project z)) := by
  let x := (A.chart p).project z
  let multiplier := Real.exp (2 * exponent x)
  have hG : chartGramMatrix ((g.conformal exponent).lift p) z z =
      multiplier • chartGramMatrix (g.lift p) z z := by
    ext i j
    rfl
  have h0 := chartDensity_pos (g.lift p) z (mem_chart_source V z)
  rw [riemannianVolumeDensity_apply_of_mem_chart_source _ _ z (mem_chart_source V z),
    div_eq_iff h0.ne']
  unfold chartDensity
  rw [hG, Matrix.det_smul]
  simp only [Fintype.card_fin, show Module.finrank ℝ V = 4 from finrank_euclideanSpace_fin]
  have he : multiplier ^ 4 = Real.exp (4 * exponent x) ^ 2 := by
    unfold multiplier
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

/-- Multiplying the original measure by its smooth conformal density produces the
canonical orbifold Riemannian volume of the new metric. -/
theorem HasVolume.conformal {g : RiemannianMetric A} {μ : Measure X} (hμ : g.HasVolume μ)
    (exponent : SmoothFunction A) :
    (g.conformal exponent).HasVolume (μ.withDensity fun x => ENNReal.ofReal
      (Real.exp (4 * exponent x))) := by
  let F (x : X) := ENNReal.ofReal (Real.exp (4 * exponent x))
  have hm : Measurable F := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul exponent.continuous)).measurable
  intro p s hs hsub
  let : MeasurableSpace (A.chart p).Domain := borel _
  let : BorelSpace (A.chart p).Domain := ⟨rfl⟩
  rw [withDensity_apply _ hs, hμ.setLIntegral_eq p hs hsub hm, div_eq_mul_inv, mul_comm]
  congr 1
  rw [riemannianVolumeMeasure_eq_withDensity (g.lift p) ((g.conformal exponent).lift p),
    withDensity_apply _ ((A.chart p).continuous_project.measurable hs)]
  exact setLIntegral_congr_fun ((A.chart p).continuous_project.measurable hs) fun z _ =>
    congrArg ENNReal.ofReal (g.volumeDensity_conformal exponent p z).symm

/-- The normalization by the finite chart group preserves local finiteness even at a
singularity. Centered subballs are saturated because the group acts orthogonally. -/
theorem HasVolume.locallyFinite {g : RiemannianMetric A} {μ : Measure X} (hμ : g.HasVolume μ) :
    IsLocallyFiniteMeasure μ := by
  constructor
  intro p
  let c := A.chart p
  let z := c.origin
  let : MeasurableSpace c.Domain := borel _
  let : BorelSpace c.Domain := ⟨rfl⟩
  let vol := riemannianVolumeMeasure model c.Domain (g.lift p)
  let : IsLocallyFiniteMeasure vol := riemannianVolumeMeasure_isLocallyFiniteMeasure (g.lift p)
  obtain ⟨S, hzS, hS, hvol⟩ := vol.exists_isOpen_measure_lt_top z
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hzS)
  let B := Metric.ball z r
  let U := c.project '' B
  have hopen : IsOpen U := c.open_project _ Metric.isOpen_ball
  refine ⟨U, hopen.mem_nhds ⟨z, Metric.mem_ball_self hr, A.center p⟩, ?_⟩
  rw [hμ p U hopen.measurableSet (image_subset_range _ _)]
  have hin : c.project ⁻¹' U ⊆ S := by
    rintro w ⟨v, hv, he⟩
    obtain ⟨γ, _, hγ⟩ := (c.fibers v w).mp he
    apply hsub
    change dist w.val 0 < r
    change dist v.val 0 < r at hv
    rwa [dist_zero_right, ← hγ, γ.norm_map, ← dist_zero_right]
  have hu : vol (c.project ⁻¹' U) < ⊤ := (measure_mono hin).trans_lt hvol
  let : Finite c.group := c.finite
  have hcard : (Nat.card c.group : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  exact ENNReal.div_lt_top hu.ne hcard

end RiemannianMetric
end BryantOrbifold
