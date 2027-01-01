module

public import GenericTypeI.Criterion.Eternal
public import GenericTypeI.Defs.Blackbox4Preview
public import GenericTypeI.Defs.Blackbox4Upgrade
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.BufferedReference
public import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciRiemannNorm
import
  DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.QuotientEquationDescent
public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBound

/-!
# The shrinking-cylinder exclusion

This file formalizes the **shrinking-cylinder exclusion** of the proof of Theorem
`thm:criterion`(1) (`paper/generic-type-i.tex`, lines 404-406).

The manuscript's argument is: if the eternal limit of the rescaled flows were a shrinking round
cylinder (or one of its quotients), then Chen–Zhu forward uniqueness
(`forward_unique_on_closedOpen_of_complete_bounded_curvature_of_buffered_reference`) identifies
its continuation on `[0,T₀)` with the cylinder flow, whose scalar curvature is `(T₀ - t)⁻¹`
(`shrinkingCylinderMetric_scalar`); this contradicts the eternal curvature bound `|Rm| ≤ 1`,
because `|R| ≤ 3² |Rm|` on a three-manifold (`scalar_abs_le_rm`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

open Criterion (E3 I3)

open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open GenericTypeI.BrendleCylinder
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

universe u v

/-- The shrinking cylinder family with extinction parameter `T0` is the standard shrinking
cylinder `shrinkingCylinderMetric` at the shifted time `t + 1 - T0`. -/
theorem shrinkingCylinderFamily_eq_shift (T0 : ℝ) (hT0 : 0 < T0) {t : ℝ} (ht : t < T0) :
    shrinkingCylinderFamily T0 hT0 t =
      shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (t + 1 - T0) := by
  have ht' : t + 1 - T0 < 1 := by linarith
  have hcy : cylinderScale T0 t = 2 * (T0 - t) := by
    unfold cylinderScale
    rw [ite_eq_left ht]
  have hsp : sphereScale (t + 1 - T0) = 2 * (T0 - t) := by
    unfold sphereScale
    rw [ite_eq_left ht']
    ring
  simp only [shrinkingCylinderFamily, shrinkingCylinderMetric, cylinderMetric, hcy, hsp]

/-- The scalar curvature of the shrinking cylinder with extinction parameter `T0` is
`(T0 - t)⁻¹`. -/
theorem shrinkingCylinderFamily_scalar (T0 : ℝ) (hT0 : 0 < T0) {t : ℝ} (ht : t < T0)
    (x : SpatialNeckCylinder) :
    metricScalarAt (I := CylI) (M := SpatialNeckCylinder)
        (shrinkingCylinderFamily T0 hT0 t) x = (T0 - t)⁻¹ := by
  rw [shrinkingCylinderFamily_eq_shift T0 hT0 ht,
    shrinkingCylinderMetric_scalar (E := EuclideanSpace ℝ (Fin 3)) (by linarith)]
  congr 1
  ring


/-- The shrinking cylinder has nonnegative sectional curvature for every `t < 1`.  This is the
proof of `cylinder_sectional_nonneg` in `GenericTypeI/Defs/Blackbox4Preview.lean` with the
ancient-time restriction `t ≤ 0` relaxed to `t < 1`. -/
theorem shrinkingCylinderMetric_sectional_nonneg {t : ℝ} (ht : t < 1)
    (x : SpatialNeckCylinder) (v w : TangentSpace CylI x) :
    0 ≤ metricRm04StandardAt (I := CylI) (M := SpatialNeckCylinder)
      (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) x v w w v := by
  rw [shrinkingCylinderMetric_eq_prod (E := EuclideanSpace ℝ (Fin 3)) ht]
  change 0 ≤ metricRm04At (I := CylI) (M := SpatialNeckCylinder)
    ((scaleMetric (2 * (1 - t)) (by positivity)
        (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).prod
      (euclideanMetric (E := ℝ))) x (vec4 (I := CylI) v w w v)
  rw [metricRm04At_productMetric_apply (I := 𝓡 2) (J := 𝓘(ℝ, ℝ))
    (g := scaleMetric (2 * (1 - t)) (by positivity)
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))
    (h := euclideanMetric (E := ℝ)) (x := x)
    (v := vec4 (I := CylI) v w w v)]
  have hzero : metricRm04At (I := 𝓘(ℝ, ℝ)) (M := ℝ) (euclideanMetric (E := ℝ)) x.2
      (fun k => (vec4 (I := CylI) v w w v k).2) = 0 := by
    rw [DifferentialGeometry.Geometry.euclideanMetric_metricRm04At_eq_zero]
    rfl
  have hfirst : 0 ≤ metricRm04StandardAt (I := 𝓡 2)
      (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (scaleMetric (2 * (1 - t)) (by positivity)
        (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))
      x.1 v.1 w.1 w.1 v.1 :=
    scaledRoundSphere_sectional_nonneg (by positivity) x.1 v.1 w.1
  rw [hzero, add_zero]
  change 0 ≤ metricRm04StandardAt (I := 𝓡 2)
    (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (scaleMetric (2 * (1 - t)) (by positivity)
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))
    x.1 v.1 w.1 w.1 v.1
  exact hfirst

/-- The shrinking cylinder has nonnegative curvature operator for every `t < 1`. -/
theorem shrinkingCylinderMetric_curvatureOperatorNonneg {t : ℝ} (ht : t < 1)
    (x : SpatialNeckCylinder) :
    metricAlgebraicCurvatureTensorAt (I := CylI) (M := SpatialNeckCylinder)
        (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := CylI) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
    simp [Module.finrank_prod]
  exact (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
    (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) x hdim).mpr
    (fun V W => shrinkingCylinderMetric_sectional_nonneg ht x V W)

/-- Curvature-operator lower bound zero for the shrinking cylinder at `t < 1`. -/
theorem shrinkingCylinderMetric_lowerBound {t : ℝ} (ht : t < 1)
    (x : SpatialNeckCylinder) :
    curvatureOperatorLowerBoundAt (I := CylI)
      (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) x
      ⟨metricRm04At (I := CylI) (M := SpatialNeckCylinder)
          (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := CylI) (M := SpatialNeckCylinder)
          (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) x⟩ 0 := by
  intro n c v w
  have h := (mem_algebraicCurvatureOperatorNonnegativeCone.mp
    (shrinkingCylinderMetric_curvatureOperatorNonneg ht x)) n c v w
  simpa [algebraicCurvatureOperatorQuadraticEval, algebraicCurvatureIdentityQuadraticEval,
    tensor04StandardAt] using h

/-- The curvature-norm-squared of the shrinking cylinder at `t < 1` is at most
`3 (1 - t)⁻²`. -/
theorem shrinkingCylinderMetric_normSq_le {t : ℝ} (ht : t < 1)
    (x : SpatialNeckCylinder) :
    normSq0S (I := CylI) (M := SpatialNeckCylinder)
        (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) x 4
        (metricRm04At (I := CylI) (M := SpatialNeckCylinder)
          (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) x) ≤
      3 * ((1 - t)⁻¹) ^ 2 := by
  let S : SolutionOn (I := CylI) (M := SpatialNeckCylinder) ancientTimeInterval :=
    { base := { metric := fun s => shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) s } }
  have h := sqrt_rmNormSq_le_sqrt_three_mul_scalar_of_curvatureOperatorNonneg
    (I := CylI) (M := SpatialNeckCylinder) S (by simp [Module.finrank_prod]) t x
    (shrinkingCylinderMetric_lowerBound ht x)
  have hscalar : S.scalar t x = (1 - t)⁻¹ := by
    rw [SolutionOn.scalar_eq_metricTrace]
    simp only [S]
    exact shrinkingCylinderMetric_scalar (E := EuclideanSpace ℝ (Fin 3)) ht x
  have hrm : FlowMetricBall.rmNormSq (I := CylI) S t x =
      normSq0S (I := CylI) (M := SpatialNeckCylinder)
        (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) x 4
        (metricRm04At (I := CylI) (M := SpatialNeckCylinder)
          (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) x) := rfl
  have hnn : 0 ≤ FlowMetricBall.rmNormSq (I := CylI) S t x := by
    rw [hrm]
    exact normSq0S_nonneg _ _ _ _
  have hsq : FlowMetricBall.rmNormSq (I := CylI) S t x ≤ 3 * ((1 - t)⁻¹) ^ 2 := by
    have hscalarpos : 0 < S.scalar t x := by rw [hscalar]; positivity
    have hsqrtsq : (Real.sqrt (FlowMetricBall.rmNormSq (I := CylI) S t x)) ^ 2 =
        FlowMetricBall.rmNormSq (I := CylI) S t x := Real.sq_sqrt hnn
    have hrhs : (Real.sqrt 3 * S.scalar t x) ^ 2 = 3 * (S.scalar t x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hle : (Real.sqrt (FlowMetricBall.rmNormSq (I := CylI) S t x)) ^ 2 ≤
        (Real.sqrt 3 * S.scalar t x) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [hsqrtsq, hrhs, hscalar] at hle
    exact hle
  rwa [hrm] at hsq


/-- The shrinking cylinder family is a Ricci flow on every `[a,b)` with `b ≤ T0`. -/
theorem shrinkingCylinderFamily_isSolutionOn (T0 : ℝ) (hT0 : 0 < T0) {a b : ℝ} (hab : a < b)
    (hb : b ≤ T0) :
    IsSolutionOn (I := CylI) ({ base.metric := fun t => shrinkingCylinderFamily T0 hT0 t } :
      SolutionOn (I := CylI) (M := SpatialNeckCylinder)
        (RealTimeInterval.closedOpen a b hab)) := by
  have hshift : a + 1 - T0 < b + 1 - T0 := by linarith
  have hb1 : b + 1 - T0 ≤ 1 := by linarith
  let S : SolutionOn (I := CylI) (M := SpatialNeckCylinder)
      (RealTimeInterval.closedOpen (a + 1 - T0) (b + 1 - T0) hshift) :=
    { base := { metric := fun t => shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t } }
  have hS : IsSolutionOn S :=
    shrinkingCylinderMetric_isSolutionOn_interval (E := EuclideanSpace ℝ (Fin 3)) hshift hb1
  have hS' : IsSolutionOn (S.timeShift (1 - T0)) := isSolutionOn_timeShift hS (1 - T0)
  have hres : IsSolutionOn (I := CylI)
      ((S.timeShift (1 - T0)).timeRestrict (RealTimeInterval.closedOpen a b hab)) :=
    isSolutionOn_timeRestrict hS'
      (fun t ht => by
        simp only [RealTimeInterval.timeShift, Set.mem_ofPred_eq, RealTimeInterval.closedOpen,
          Set.mem_Ico] at ht ⊢
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht => by
        simp only [RealTimeInterval.timeShift, Set.mem_ofPred_eq, RealTimeInterval.closedOpen,
          Set.mem_Ioo] at ht ⊢
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  refine IsSolutionOn.congr_metric hres ?_
  intro t ht
  have htT : t < T0 := lt_of_lt_of_le ht.2 hb
  change shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (t + (1 - T0)) =
    shrinkingCylinderFamily T0 hT0 t
  rw [shrinkingCylinderFamily_eq_shift T0 hT0 htT]
  congr 1
  ring

/-- The shrinking cylinder family at time zero has nonnegative Ricci curvature. -/
theorem shrinkingCylinderFamily_ricciBoundedBelow (T0 : ℝ) (hT0 : 0 < T0) :
    RicciBoundedBelow (I := CylI) (M := SpatialNeckCylinder)
      (shrinkingCylinderFamily T0 hT0 0) 0 := by
  intro x v
  rw [zero_mul]
  have h0 : (0 : ℝ) + 1 - T0 = 1 - T0 := by ring
  rw [shrinkingCylinderFamily_eq_shift T0 hT0 hT0, h0,
    ricciTensor_shrinkingCylinderMetric]
  exact metric_inner_self_nonneg (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) x.1 v.1

section ModelFacts

variable {N : Type v} [TopologicalSpace N]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) N] [IsManifold CylI ∞ N]
  [T2Space N] [SigmaCompactSpace N]

/-- The model facts for a shrinking cylinder with extinction parameter `T0` on `N`: it is a
Ricci flow on every `[a,b)` with `b ≤ T0`, its scalar curvature is `(T0 - t)⁻¹`, and its
curvature norm is bounded on every `[0,c)` with `c < T0`. -/
structure ShrinkingCylinderModel (T0 : ℝ) (g : ℝ → SmoothRiemannianMetric CylI N) : Prop where
  sol : ∀ (a b : ℝ) (hab : a < b), b ≤ T0 →
    IsSolutionOn (I := CylI) ({ base.metric := g } :
      SolutionOn (I := CylI) (M := N) (RealTimeInterval.closedOpen a b hab))
  scalar : ∀ t : ℝ, t < T0 → ∀ x : N, metricScalarAt (I := CylI) (g t) x = (T0 - t)⁻¹
  bound : ∀ c : ℝ, c < T0 → ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Set.Ico 0 c,
    ∀ x : N, normSq0S (I := CylI) (g t) x 4 (metricRm04At (I := CylI) (g t) x) ≤ R

/-- The standard shrinking cylinder is a shrinking-cylinder model. -/
theorem shrinkingCylinderModel_family (T0 : ℝ) (hT0 : 0 < T0) :
    ShrinkingCylinderModel (N := SpatialNeckCylinder) T0
      (fun t => shrinkingCylinderFamily T0 hT0 t) where
  sol := fun a b hab hb => shrinkingCylinderFamily_isSolutionOn T0 hT0 hab hb
  scalar := fun t ht x => shrinkingCylinderFamily_scalar T0 hT0 ht x
  bound := fun c hc => by
    refine ⟨3 * ((T0 - c)⁻¹) ^ 2, by positivity, fun t ht x => ?_⟩
    have htc : t < c := ht.2
    have htT : t < T0 := lt_trans htc hc
    have hstep := shrinkingCylinderMetric_normSq_le (x := x) (by linarith : t + 1 - T0 < 1)
    rw [show (1 : ℝ) - (t + 1 - T0) = T0 - t by ring] at hstep
    have hrew : shrinkingCylinderFamily T0 hT0 t =
        shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (t + 1 - T0) :=
      shrinkingCylinderFamily_eq_shift T0 hT0 htT
    rw [hrew]
    have hle : (T0 - t)⁻¹ ≤ (T0 - c)⁻¹ := by
      have h := one_div_le_one_div_of_le (by linarith : 0 < T0 - c)
        (by linarith : T0 - c ≤ T0 - t)
      simpa [one_div] using h
    have hpos : 0 < (T0 - t)⁻¹ := by positivity
    nlinarith [hstep, hle, hpos, mul_pos hpos hpos,
      mul_pos (by linarith : 0 < T0 - c) (by linarith : 0 < T0 - c)]

end ModelFacts

/-- **Shrinking-cylinder exclusion, model form** (`paper/generic-type-i.tex`, lines 404-406).

Let `g` be a model shrinking cylinder with extinction parameter `T0` on a connected
three-manifold `N` (the standard cylinder or one of its quotients): `g` is a Ricci flow on
`[a,b)` for every `b ≤ T0`, its scalar curvature is `(T0 - t)⁻¹`, its curvature and Ricci
curvature are controlled on `[0,T0)`.  Then
there is no eternal complete Ricci flow `S` on `N` with `|Rm| ≤ 1` and `S(0) = g(0)`.

The proof is the manuscript's: Chen–Zhu forward uniqueness
(`forward_unique_on_closedOpen_of_complete_bounded_curvature_of_buffered_reference`) identifies
`S` on `[0,c)` with the model, whose scalar curvature at the time `t₀ = max 0 (T0 - 1/18)` is at
least `18`, while `|R| ≤ 3² |Rm| ≤ 9` (`scalar_abs_le_rm`). -/
theorem shrinkingCylinder_model_exclusion
    {N : Type v} [TopologicalSpace N]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) N] [IsManifold CylI ∞ N]
    [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
    (T0 : ℝ) (hT0 : 0 < T0) (x₀ : N)
    (g : ℝ → SmoothRiemannianMetric CylI N)
    (hM : ShrinkingCylinderModel T0 g)
    (S : SolutionOn (I := CylI) (M := N) allTimeInterval)
    (hS : IsSolutionOn S)
    (hcomplete : ∀ t : ℝ, RiemannianMetricComplete (I := CylI) (S.base.metric t))
    (hcurv : ∀ (t : ℝ) (x : N),
      Real.sqrt (normSq0S (I := CylI) (S.base.metric t) x 4
        (metricRm04At (I := CylI) (S.base.metric t) x)) ≤ 1)
    (hinit : S.base.metric 0 = g 0) : False := by
  set t0 : ℝ := max 0 (T0 - 1 / 18) with ht0def
  have ht0_nonneg : 0 ≤ t0 := le_max_left 0 (T0 - 1 / 18)
  have ht0_bound : T0 - t0 ≤ 1 / 18 := by
    rcases le_total 0 (T0 - 1 / 18) with h | h
    · rw [ht0def, max_eq_right h]
      linarith
    · rw [ht0def, max_eq_left h]
      linarith
  have ht0_lt : t0 < T0 := by rw [ht0def]; exact max_lt hT0 (by linarith)
  set c : ℝ := (t0 + T0) / 2 with hcdef
  have ht0c : t0 < c := by rw [hcdef]; linarith
  have hcT0 : c < T0 := by rw [hcdef]; linarith
  have hc0 : 0 < c := lt_of_le_of_lt ht0_nonneg ht0c
  have hcT0le : c ≤ T0 := le_of_lt hcT0
  let U : SolutionOn (I := CylI) (M := N) (RealTimeInterval.closedOpen 0 c hc0) :=
    { base := { metric := g } }
  have hU : IsSolutionOn U := hM.sol 0 c hc0 hcT0le
  obtain ⟨R, hRnn, hUb⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Set.Ico 0 c, ∀ x : N,
      normSq0S (I := CylI) (U.base.metric t) x 4
        (metricRm04At (I := CylI) (U.base.metric t) x) ≤ R :=
    hM.bound c hcT0
  have hboundS : ∀ u v : ℝ, -1 < u → u < v → v < c + 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc u v, ∀ x : N,
        normSq0S (I := CylI) (S.base.metric t) x 4
          (metricRm04At (I := CylI) (S.base.metric t) x) ≤ C := by
    refine fun u v _ _ _ => ⟨1, zero_le_one, fun t _ x => ?_⟩
    have h := hcurv t x
    have hnn : 0 ≤ normSq0S (I := CylI) (S.base.metric t) x 4
        (metricRm04At (I := CylI) (S.base.metric t) x) := normSq0S_nonneg _ _ _ _
    nlinarith [Real.sq_sqrt hnn,
      Real.sqrt_nonneg (normSq0S (I := CylI) (S.base.metric t) x 4
        (metricRm04At (I := CylI) (S.base.metric t) x))]
  have huniq := forward_unique_on_closedOpen_of_complete_bounded_curvature_of_buffered_reference
    (I := CylI) (M := N) (D := allTimeInterval)
    (s := 0) (c := c) (a := -1) (b := c + 1) (R := R) hc0 U S hU hS
    (show (0 : ℝ) ∈ Set.Ioo (-1) (c + 1) from ⟨by linarith, by linarith⟩)
    (by linarith)
    (fun t _ => by rw [allTimeInterval_regular]; exact Set.mem_univ t)
    (fun t _ => hcomplete t) hboundS hRnn hUb (hinit.symm)
  have heq := huniq t0 ⟨ht0_nonneg, ht0c⟩
  have hscalar : metricScalarAt (I := CylI) (S.base.metric t0) x₀ = (T0 - t0)⁻¹ := by
    rw [← heq]
    exact hM.scalar t0 ht0_lt x₀
  have habs : |metricScalarAt (I := CylI) (S.base.metric t0) x₀| ≤ 9 := by
    have h := scalar_abs_le_rm (I := CylI) (S.base.metric t0) x₀
    have hdim : Module.finrank ℝ (TangentSpace CylI x₀) = 3 := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3
      simp [Module.finrank_prod]
    have hb := hcurv t0 x₀
    rw [hdim] at h
    have hmul : (((3 : ℕ) : ℝ)) ^ 2 * Real.sqrt (normSq0S (I := CylI)
        (S.base.metric t0) x₀ 4 (metricRm04At (I := CylI) (S.base.metric t0) x₀)) ≤
        (((3 : ℕ) : ℝ)) ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    have h32 : (((3 : ℕ) : ℝ)) ^ 2 * 1 = 9 := by norm_num
    linarith [hmul, h32]
  have hbig : (9 : ℝ) < (T0 - t0)⁻¹ := by
    have h1 : (18 : ℝ) ≤ (T0 - t0)⁻¹ := by
      have hpos : 0 < T0 - t0 := by linarith
      have hle := one_div_le_one_div_of_le hpos ht0_bound
      simpa using hle
    linarith
  rw [hscalar] at habs
  linarith [abs_le.mp habs]

/-- **Shrinking-cylinder exclusion** for the standard cylinder `S² × ℝ`. -/
theorem shrinkingCylinder_eternal_exclusion (T0 : ℝ) (hT0 : 0 < T0)
    (S : SolutionOn (I := CylI) (M := SpatialNeckCylinder) allTimeInterval)
    (hS : IsSolutionOn S)
    (hcomplete : ∀ t : ℝ, RiemannianMetricComplete (I := CylI) (S.base.metric t))
    (hcurv : ∀ (t : ℝ) (x : SpatialNeckCylinder),
      Real.sqrt (normSq0S (I := CylI) (S.base.metric t) x 4
        (metricRm04At (I := CylI) (S.base.metric t) x)) ≤ 1)
    (hinit : S.base.metric 0 = shrinkingCylinderFamily T0 hT0 0) : False :=
  shrinkingCylinder_model_exclusion T0 hT0 cylinderBasepoint
    (fun t => shrinkingCylinderFamily T0 hT0 t) (shrinkingCylinderModel_family T0 hT0)
    S hS hcomplete hcurv hinit


/-- A quotient of the shrinking cylinder (descended along a local diffeomorphism `q`) is again
a shrinking-cylinder model. -/
theorem shrinkingCylinderModel_descended {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) Q] [IsManifold CylI ∞ Q]
    [T2Space Q] (T0 : ℝ) (hT0 : 0 < T0)
    (q : SpatialNeckCylinder → Q) (hq : IsLocalDiffeomorph CylI CylI ∞ q)
    (hsurj : Function.Surjective q)
    (hcompat : ∀ t : ℝ, metricFiberCompatible (shrinkingCylinderFamily T0 hT0 t) q hq) :
    ShrinkingCylinderModel T0
      (fun t => descendedShrinkingCylinder q hq hsurj T0 hT0 t (hcompat t)) where
  sol := fun a b hab hb => by
    have hpull : ∀ t : ℝ, localPullMetric
        (descendedShrinkingCylinder q hq hsurj T0 hT0 t (hcompat t)) q hq
        = shrinkingCylinderFamily T0 hT0 t := by
      intro t
      change localPullMetric (descendedMetric (shrinkingCylinderFamily T0 hT0 t) q hq hsurj
        (hcompat t)) q hq = shrinkingCylinderFamily T0 hT0 t
      exact localPullMetric_descendedMetric (shrinkingCylinderFamily T0 hT0 t) q hq hsurj
        (hcompat t)
    exact IsSolutionOn.of_surjective_localPullMetric
      (shrinkingCylinderFamily_isSolutionOn T0 hT0 hab hb) q hq hsurj
      (fun t => descendedShrinkingCylinder q hq hsurj T0 hT0 t (hcompat t)) hpull
  scalar := fun t ht y => by
    obtain ⟨x, rfl⟩ := hsurj y
    change metricScalarAt (I := CylI)
      (descendedMetric (shrinkingCylinderFamily T0 hT0 t) q hq hsurj (hcompat t)) (q x)
      = (T0 - t)⁻¹
    rw [← metricScalarAt_localPull
      (descendedMetric (shrinkingCylinderFamily T0 hT0 t) q hq hsurj (hcompat t)) q hq x,
      localPullMetric_descendedMetric (shrinkingCylinderFamily T0 hT0 t) q hq hsurj (hcompat t)]
    exact shrinkingCylinderFamily_scalar T0 hT0 ht x
  bound := fun c hc => by
    obtain ⟨R, hR, hbound⟩ := (shrinkingCylinderModel_family T0 hT0).bound c hc
    refine ⟨R, hR, fun t ht y => ?_⟩
    obtain ⟨x, rfl⟩ := hsurj y
    change normSq0S (I := CylI)
      (descendedMetric (shrinkingCylinderFamily T0 hT0 t) q hq hsurj (hcompat t)) (q x) 4
      (metricRm04At (I := CylI)
        (descendedMetric (shrinkingCylinderFamily T0 hT0 t) q hq hsurj (hcompat t)) (q x)) ≤ R
    rw [← normSq0S_metricRm04At_localPullMetric
      (descendedMetric (shrinkingCylinderFamily T0 hT0 t) q hq hsurj (hcompat t)) q hq x,
      localPullMetric_descendedMetric (shrinkingCylinderFamily T0 hT0 t) q hq hsurj (hcompat t)]
    exact hbound t ht x

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle

/-- No eternal complete bounded-curvature flow is isometric, on its ancient part, to a
shrinking-cylinder model. -/
theorem no_eternal_of_model_isometry {N : Type v} [TopologicalSpace N]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) N] [IsManifold CylI ∞ N]
    [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
    (T0 : ℝ) (hT0 : 0 < T0) (x₀ : N) (g : ℝ → SmoothRiemannianMetric CylI N)
    (hM : ShrinkingCylinderModel T0 g)
    (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval)
    (G : ℝ → SmoothRiemannianMetric I3 F.M)
    (hG : IsSolutionOn ({ base.metric := G } : SolutionOn (I := I3) (M := F.M) allTimeInterval))
    (hmatch : ∀ t : ℝ, t ≤ 0 → G t = F.S.family.metric t)
    (hcomplete : ∀ t : ℝ, RiemannianMetricComplete (I := I3) (G t))
    (hcurv : ∀ (t : ℝ) (x : F.M), Real.sqrt (normSq0S (I := I3) (G t) x 4
      (metricRm04At (I := I3) (G t) x)) ≤ 1)
    (Φ : N ≃ₘ⟮CylI, I3⟯ F.M)
    (hΦ : ∀ t : ℝ, t ≤ 0 → Diffeomorph.pullbackMetricCross (F.S.family.metric t) Φ = g t) :
    False := by
  let S' : SolutionOn (I := CylI) (M := N) allTimeInterval :=
    { base.metric := fun t => Diffeomorph.pullbackMetricCross (G t) Φ }
  have hS' : IsSolutionOn S' := by
    have hpull : IsSolutionOn (I := CylI)
        (({ base.metric := G } : SolutionOn (I := I3) (M := F.M) allTimeInterval).localPullback
          (Φ : N → F.M) Φ.isLocalDiffeomorph) :=
      IsSolutionOn.localPullback hG (Φ : N → F.M) Φ.isLocalDiffeomorph
    refine IsSolutionOn.congr_metric hpull ?_
    intro t _
    exact (Diffeomorph.pullbackMetricCross_eq_localPullMetric (G t) Φ).symm
  have hcomplete' : ∀ t : ℝ, RiemannianMetricComplete (I := CylI) (S'.base.metric t) :=
    fun t => riemannianMetricComplete_pullbackMetricCross (hcomplete t) Φ
  have hcurv' : ∀ (t : ℝ) (x : N), Real.sqrt (normSq0S (I := CylI) (S'.base.metric t) x 4
      (metricRm04At (I := CylI) (S'.base.metric t) x)) ≤ 1 := by
    intro t x
    change Real.sqrt (normSq0S (I := CylI) (Diffeomorph.pullbackMetricCross (G t) Φ) x 4
      (metricRm04At (I := CylI) (Diffeomorph.pullbackMetricCross (G t) Φ) x)) ≤ 1
    rw [riemannNormSq_cross]
    exact hcurv t (Φ x)
  have hinit' : S'.base.metric 0 = g 0 := by
    change Diffeomorph.pullbackMetricCross (G 0) Φ = g 0
    rw [hmatch 0 le_rfl]
    exact hΦ 0 le_rfl
  exact shrinkingCylinder_model_exclusion T0 hT0 x₀ g hM S' hS' hcomplete' hcurv' hinit'


/-- **The cylinder alternative of Brendle's classification is impossible** for an eternal
complete bounded-curvature limit flow.  This covers the standard shrinking cylinder and every
Riemannian covering quotient thereof by pulling the eternal flow back to `S² × ℝ`. -/
theorem no_cylindrical_eternal_limit
    (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval)
    (G : ℝ → SmoothRiemannianMetric I3 F.M)
    (hG : IsSolutionOn ({ base.metric := G } : SolutionOn (I := I3) (M := F.M) allTimeInterval))
    (hmatch : ∀ t : ℝ, t ≤ 0 → G t = F.S.family.metric t)
    (_hcomplete : ∀ t : ℝ, RiemannianMetricComplete (I := I3) (G t))
    (hcurv : ∀ (t : ℝ) (x : F.M), Real.sqrt (normSq0S (I := I3) (G t) x 4
      (metricRm04At (I := I3) (G t) x)) ≤ 1)
    (hcyl : IsShrinkingCylinderOrQuotientFlowAt F) : False := by
  obtain ⟨T0, hT0, p, hp, _hcov, _hsurj, hpull⟩ := hcyl
  let S' : SolutionOn (I := CylI) (M := SpatialNeckCylinder) allTimeInterval :=
    { base.metric := fun t => localPullMetric (I := CylI) (J := I3) (G t) p hp }
  have hS' : IsSolutionOn S' :=
    IsSolutionOn.localPullback hG p hp
  have hcurv' : ∀ (t : ℝ) (x : SpatialNeckCylinder),
      Real.sqrt (normSq0S (I := CylI) (S'.base.metric t) x 4
        (metricRm04At (I := CylI) (S'.base.metric t) x)) ≤ 1 := by
    intro t x
    let : ChartedSpace (EuclideanSpace ℝ (Fin 2) × ℝ) F.M :=
      DifferentialGeometry.Topology.linearRechart (M := F.M) threeSpaceEquivCylCL
    let : IsManifold CylSelf ∞ F.M :=
      DifferentialGeometry.Topology.linearRechart_isManifold (M := F.M) threeSpaceEquivCylCL ∞
    let : ChartedSpace BB4CylH F.M :=
      ChartedSpace.transHomeomorph (M := F.M) cylBridgeHome.symm
    let : IsManifold CylI ∞ F.M :=
      ChartedSpace.isManifold_transHomeomorph (I := CylSelf) (J := CylI)
        cylBridgeHome.symm (by intro z; rfl)
    let Phi : F.M ≃ₘ⟮I3, CylI⟯ F.M :=
      (DifferentialGeometry.Topology.linearRechartDiffeomorph
        (M := F.M) threeSpaceEquivCylCL ∞).trans (cylSelf_to_cylI (M := F.M))
    let Gcyl : SmoothRiemannianMetric CylI F.M :=
      Diffeomorph.pullbackMetricCross (G t) Phi.symm
    have hpcyl : IsLocalDiffeomorph CylI CylI ∞ ((Phi : F.M → F.M) ∘ p) :=
      DifferentialGeometry.isLocalDiffeomorph_comp Phi.isLocalDiffeomorph hp
    have hmet : S'.base.metric t = localPullMetric (I := CylI) (J := CylI) Gcyl
        ((Phi : F.M → F.M) ∘ p) hpcyl := by
      apply SmoothRiemannianMetric.ext_inner
      intro q v w
      change (localPullMetric (I := CylI) (J := I3) (G t) p hp).inner q v w = _
      rw [localPullMetric_inner, localPullMetric_inner]
      dsimp only [Gcyl]
      rw [Diffeomorph.pullbackMetricCross_eq_localPullMetric, localPullMetric_inner]
      have hfun : ((Phi.symm : F.M → F.M) ∘ ((Phi : F.M → F.M) ∘ p)) = p := by
        funext z
        exact Phi.symm_apply_apply (p z)
      have hmd_inv : MDifferentiableAt CylI I3 (Phi.symm : F.M → F.M)
          (((Phi : F.M → F.M) ∘ p) q) :=
        Phi.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
      have hmd_comp : MDifferentiableAt CylI CylI ((Phi : F.M → F.M) ∘ p) q :=
        hpcyl.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
      rw [← mfderiv_comp_apply q hmd_inv hmd_comp v,
        ← mfderiv_comp_apply q hmd_inv hmd_comp w]
      change _ = (G t).inner (((Phi.symm : F.M → F.M) ∘ ((Phi : F.M → F.M) ∘ p)) q)
        (mfderiv CylI I3 ((Phi.symm : F.M → F.M) ∘ ((Phi : F.M → F.M) ∘ p)) q v)
        (mfderiv CylI I3 ((Phi.symm : F.M → F.M) ∘ ((Phi : F.M → F.M) ∘ p)) q w)
      rw [hfun]
    rw [hmet, normSq0S_metricRm04At_localPullMetric]
    dsimp only [Gcyl, Function.comp_apply]
    rw [riemannNormSq_cross]
    have hpx : Phi.symm (Phi (p x)) = p x := Phi.symm_apply_apply (p x)
    rw [hpx]
    exact hcurv t (p x)
  have hinit' : S'.base.metric 0 = shrinkingCylinderFamily T0 hT0 0 := by
    change localPullMetric (I := CylI) (J := I3) (G 0) p hp = shrinkingCylinderFamily T0 hT0 0
    rw [hmatch 0 le_rfl]
    exact hpull 0 (by simp [ancientTimeInterval_carrier])
  have hcomp0 : RiemannianMetricComplete (I := CylI) (S'.base.metric 0) := by
    rw [hinit', shrinkingCylinderFamily_eq_shift T0 hT0 hT0]
    exact shrinkingCylinderMetric_complete (E := EuclideanSpace ℝ (Fin 3)) (0 + 1 - T0)
  have hcomplete' : ∀ t : ℝ, RiemannianMetricComplete (I := CylI) (S'.base.metric t) := by
    intro t
    let a : ℝ := min 0 t
    let b : ℝ := max 0 t
    have ha0 : 0 ∈ Set.Icc a b := ⟨min_le_left 0 t, le_max_left 0 t⟩
    have hat : t ∈ Set.Icc a b := ⟨min_le_right 0 t, le_max_right 0 t⟩
    refine riemannianMetricComplete_of_abs_ricci_le (I := CylI) S'.base.metric
      (a := a) (b := b) (K := (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ) ^ 2 * 1)
      (s := t) (t := 0) ?_ ?_ hat ha0 hcomp0
    · intro r _ x v w
      have hr : r ∈ allTimeInterval.regular := by
        rw [allTimeInterval_regular]
        exact Set.mem_univ r
      have hd := metric_derivWithin_eq_neg_two_ricci (I := CylI) S' hS' ⟨r, hr⟩ x v w
      exact hd.mono (fun s _ => by rw [allTimeInterval_carrier]; exact Set.mem_univ s)
    · intro r _ x v
      have hric := abs_ricciTensor_le_of_riemann_tensor_norm_le (I := CylI)
        (S'.base.metric r) (Rm := 1) (hcurv' r) x v
      simpa only [metricRicciAt_apply_eq_ricciTensor] using hric
  exact shrinkingCylinder_eternal_exclusion T0 hT0 S' hS' hcomplete' hcurv' hinit'

end GenericTypeI
