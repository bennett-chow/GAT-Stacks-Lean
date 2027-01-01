/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.StableTensor
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.StrainReplacement
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Source

/-! # The global weighted Ricci correction for an actual harmonic rotation -/

noncomputable section
open Set Filter Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.Integral.DivergenceTheorem
open BryantBlueprint BryantLaw
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "L∞" => comap (norm : Cart → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2
local notation "Vec" => Cₛ^∞⟮I₄; Cart, (TangentSpace I₄ : M → Type _)⟯

omit [T3Space M] in
/-- A potential inverse-power bound for the square yields the chartwise half-power
bound and the bounded strain required by the rotation contract. -/
theorem NormalEndChart.half_power_of_square (C : NormalEndChart g f) (H : Two)
    {B t : ℝ} (hB : 0 ≤ B) (h : ∀ x, t ≤ f x → normSq0S g x 2 (H x) ≤ B / f x) :
    (∀ᶠ x in L∞, √(normSq0S g (C.chart x) 2 (H (C.chart x))) ≤ √B * ‖x‖ ^ (-(1 / 2 : ℝ))) ∧
    (∀ᶠ x in L∞, normSq0S g (C.chart x) 2 (H (C.chart x)) ≤ B) := by
  apply Filter.eventually_and.mp
  filter_upwards [tendsto_comap.eventually_gt_atTop C.start,tendsto_comap.eventually_ge_atTop t,
    tendsto_comap.eventually_ge_atTop (1 : ℝ)] with x hx hxt hx₁
  have he := C.potential_eq x ((C.source_iff x).mpr hx)
  have hq := h (C.chart x) (he.symm ▸ hxt)
  rw [he] at hq
  constructor
  · apply (Real.sqrt_le_sqrt hq).trans_eq
    rw [Real.sqrt_div hB,Real.rpow_neg (norm_nonneg _),Real.sqrt_eq_rpow ‖x‖,div_eq_mul_inv]
  · exact hq.trans (div_le_self hB hx₁)

variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual global harmonic vector field with the initial half-power strain
estimate furnishes all of Law's rotation data, including weighted integrability
on the whole smooth soliton. -/
theorem NormalEndChart.lawRotationData_of_harmonic (C : NormalEndChart g f)
    (hs : NormalizedSmoothSoliton g f) (hb : IntrinsicSphericalEndEstimates C)
    (K : Cart →L[ℝ] Cart) (W : Vec)
    (hW : ∀ x, weightedVectorLaplacian g (-f) W x = 0)
    (hclose : ∃ B : ℝ, ∀ᶠ x in L∞,
      C.gram x (C.chartField W x - K x) (C.chartField W x - K x) ≤ B ^ 2)
    {L t : ℝ} (hL : 0 ≤ L) (hdec : ∀ x, t ≤ f x →
      tensorSquare g (vectorStrainField g W) x ≤ L / f x) :
    ∃ data : LawRotationData C K, data.field = W ∧ data.strain = vectorStrainField g W := by
  let H := vectorStrainField g W
  have hreal := vectorStrainField_realizes (g := g) W
  have hH := lawStrainStability_of_steady hs.toChart.soliton W H hW hreal
  have hsym (x : M) (v w : TangentSpace I₄ x) :
      H x (vec2 (I := I₄) v w) = H x (vec2 (I := I₄) w v) := by
    rw [hreal,hreal,lieDerivMetric_eq_symm_metricNabla,lieDerivMetric_eq_symm_metricNabla]
    exact add_comm ..
  obtain ⟨hhalf,hbound⟩ := C.half_power_of_square H hL hdec
  obtain ⟨a,ha,_⟩ := C.stable_tensor_weighted_modulo_ricci hs hb H hH hsym
    (Real.sqrt_nonneg L) hhalf
  exact ⟨⟨W,H,hreal,hW,hclose,⟨L,hbound⟩,a,ha⟩,rfl,rfl⟩

/-- The quantitative forcing and deformation bounds for a lifted rotation suffice
to construct the global smooth field and its weighted correction. -/
theorem NormalEndChart.lawRotationData_of_geometric_forcing (C : NormalEndChart g f)
    (hs : NormalizedSmoothSoliton g f) (hb : IntrinsicSphericalEndEstimates C)
    (K : Cart →L[ℝ] Cart) (U : Vec) (hU : ∀ᶠ x in L∞, C.chartField U x = K x)
    {t e B D J : ℝ} (he : 0 < e) (hB : 0 ≤ B) (hD : 0 ≤ D) (hJ : 0 ≤ J)
    (hq : ∀ x, t ≤ f x → let q := weightedVectorLaplacian g (-f) U x
      √(g.inner x q q) ≤ B * (f x) ^ (-e - 1))
    (hd : ∀ x, t ≤ f x → let Q := weightedVectorLaplacianSection g (-f) U
      √(tensorSquare g (metricNabla0S g (metricDualOneForm g Q)) x) ≤ D / (f x * √(f x)))
    (hj : ∀ x, t ≤ f x → tensorSquare g (vectorStrainField g U) x ≤ J / f x) :
    ∃ data : LawRotationData C K, ∃ L ≥ 0, ∃ t' : ℝ,
      ∀ y, t' ≤ f y → normSq0S g y 2 (data.strain y) ≤ L / f y := by
  obtain ⟨W,B₀,L,_,hL,hW,hclose,t',hdec⟩ :=
    C.law_rotation_of_forcing_bounds hs hb.curvature K U hU he hB hD hJ hq hd hj
  obtain ⟨data,_,hstrain⟩ := C.lawRotationData_of_harmonic hs hb K W hW ⟨B₀,hclose⟩ hL hdec
  refine ⟨data,L,hL,t',?_⟩
  rw [hstrain]
  exact hdec

end BryantBlueprint
