/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.AngularLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.PolynomialSize
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.NormalVolume
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! # The weak exterior estimates from intrinsic weighted integrability

The input uses a field and its actual covariant strain on one regular manifold.
It applies in particular to the regular exterior of an orbifold when the global
drift constant has been proved on the orbifold. Only the volume of the actual
exterior enters the change of variables.
-/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor.RSTensor

namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} {C : NormalEndChart g f}

local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "TwoField" =>
  Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞ 2
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Conversion from intrinsic weighted absolute integrability to the default
Cartesian Lebesgue measure past a possibly larger radius. -/
theorem NormalEndChart.weightedShell_of_intrinsic (hg : C.WeakSphericalGeometry)
    (u : M → ℝ) {b : ℝ} (hb : 0 < b) (h : Integrable (fun p => Real.exp (b * f p) * |u p|)
      (riemannianVolumeMeasure I₄ M g)) : WeightedShell volume (fun x => u (C.chart x)) := by
  obtain ⟨m, hm⟩ := hg.inverse_bound
  obtain ⟨T, hT⟩ := eventually_on_exterior hm
  obtain ⟨S, _, hI⟩ := NormalEndChart.integrableOn_defaultVolume_of_borel_exists
    (fun x => Real.exp (b / 2 * ‖x‖) * |u (C.chart x)|) C.start
    (C.integrable_half_exp u hb h hT)
  exact ⟨b / 2, half_pos hb, S, hI⟩

/-- Weighted absolute mass of the actual norm of an intrinsic covariant two-tensor. -/
theorem weightedShell_strainNorm (hg : C.WeakSphericalGeometry) (h : TwoField)
    (hi : Integrable (fun p => Real.exp (f p) * normSq0S g p 2 (h p))
      (riemannianVolumeMeasure I₄ M g))
    (hneg : Integrable (fun p => Real.exp (-(f p / 2))) (riemannianVolumeMeasure I₄ M g)) :
    WeightedShell volume (fun x => √(normSq0S g (C.chart x) 2 (h (C.chart x)))) := by
  let u (p : M) := √(normSq0S g p 2 (h p))
  have hu : Continuous u := (normSq0S_smooth g h).continuous.sqrt
  have hsq : ∀ p, (u p) ^ 2 = normSq0S g p 2 (h p) := fun p =>
    Real.sq_sqrt (normSq0S_nonneg g p 2 (h p))
  have hi' : Integrable (fun p => Real.exp (f p) * (u p) ^ 2) (riemannianVolumeMeasure I₄ M g) :=
    hi.congr (.of_forall fun p => by dsimp only; rw [hsq p])
  have hw := weighted_abs_integrable_of_weighted_sq
    (((f.contMDiff.continuous.div_const 4).rexp.mul hu.abs).aestronglyMeasurable) hi' hneg
  apply C.weightedShell_of_intrinsic hg u (b := 1 / 4) (by norm_num)
  exact hw.congr (.of_forall fun p => by dsimp only; congr 2; ring)

omit [SigmaCompactSpace M] in
/-- The pointwise estimate uses exactly two genuine pushed-forward test vectors. -/
theorem cartesianStrain_abs_le (W : Vec) (h : TwoField)
    (hh : ∀ p u v, h p (vec2 (I := I₄) u v) = lieDerivMetric g W p u v)
    {x : Euc 4} (hx : x ∈ C.chart.source) (v z : Euc 4) :
    |cartesianStrain C.gram (C.chartField W) x v z| ≤
      √(normSq0S g (C.chart x) 2 (h (C.chart x))) *
        (1 + ‖C.gram x‖) ^ 2 * ‖v‖ * ‖z‖ := by
  let p := C.chart x
  let V := mfderiv I₄ I₄ C.chart x
  have hpair (u : Euc 4) : √(g.inner p (V u) (V u)) ≤ (1 + ‖C.gram x‖) * ‖u‖ := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h₁ := (C.gram x).le_opNorm₂ u u
    change ‖C.gram x u u‖ ≤ _ at h₁
    change C.gram x u u ≤ _
    rw [Real.norm_eq_abs] at h₁
    refine ((le_abs_self _).trans h₁).trans ?_
    nlinarith only [mul_nonneg (sq_nonneg (‖C.gram x‖)) (sq_nonneg ‖u‖),
      mul_nonneg (norm_nonneg (C.gram x)) (sq_nonneg ‖u‖), sq_nonneg ‖u‖]
  have hb := abs_apply_le_norm0S g p 2 (h p) (vec2 (I := I₄) (V v) (V z))
  simp only [Fin.prod_univ_two, vec2] at hb
  rw [C.cartesianStrain_chartField W hx, ← hh]
  refine hb.trans ?_
  calc
    _ ≤ √(normSq0S g p 2 (h p)) *
        (((1 + ‖C.gram x‖) * ‖v‖) * ((1 + ‖C.gram x‖) * ‖z‖)) := by
      gcongr <;> exact hpair _
    _ = _ := by ring

omit [SigmaCompactSpace M] in
/-- Weighted strain control in all polynomially growing slots. Smoothness of the
test slots on the end ensures measurability in the fixed Cartesian chart. -/
theorem weightedShell_cartesianStrain (hg : C.WeakSphericalGeometry) (W : Vec) (h : TwoField)
    (hh : ∀ p u v, h p (vec2 (I := I₄) u v) = lieDerivMetric g W p u v)
    (hi : WeightedShell volume (fun x => √(normSq0S g (C.chart x) 2 (h (C.chart x)))))
    (v z : Euc 4 → Euc 4) (hv : PolynomialSize v) (hz : PolynomialSize z)
    (hs : ∀ᶠ x in L∞, ContinuousAt
      (fun y => cartesianStrain C.gram (C.chartField W) y (v y) (z y)) x) :
    WeightedShell volume (fun x => cartesianStrain C.gram (C.chartField W) x (v x) (z x)) := by
  let a (x : Euc 4) := 1 + ‖C.gram x‖
  have ha : PolynomialSize a := (PolynomialSize.const (1 : ℝ)).add (PolynomialSize.of_jets
    hg.gram_jets).norm
  apply hi.of_polynomialSize (((ha.mul ha).mul hv.norm).mul hz.norm) hs
  filter_upwards [tendsto_comap.eventually_gt_atTop C.start] with x hx
  have hf := cartesianStrain_abs_le W h hh ((C.source_iff x).mpr hx) (v x) (z x)
  refine hf.trans_eq ?_
  simp only [a, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_norm,
    abs_of_nonneg (show 0 ≤ 1 + ‖C.gram x‖ by positivity)]
  ring

end BryantBlueprint
