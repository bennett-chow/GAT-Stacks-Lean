module

public import GenericTypeI.Defs.Blackbox4Preview
public import GenericTypeI.Defs.Blackbox5Preview
public import GenericTypeI.Statements.Section01

/-!
# Audit of Black Boxes 4 and 5

This file audits the candidate black-box statements
`GenericTypeI.BrendleThm13Statement` (`GenericTypeI/Defs/Blackbox4Preview.lean`) and
`GenericTypeI.BamLongCor12Statement` (`GenericTypeI/Defs/Blackbox5Preview.lean`) against
the published sources and against the manuscript's use in `GenericTypeI/Statements/Section01.lean`.

The main positive result is `immortal_allHorizon_lt_top_of_bamLong`: Bamler's Corollary 1.2
bounds `curvatureMax` by `C / (t + 1)`, and the weight in `allHorizonFunctional` contains the
factor `theta(v) - theta(u) <= 1 / (1 + u)`, so every summand is bounded by `C`; hence the
all-horizon functional is finite for every immortal metric on a closed orientable
three-manifold.

The file also records the non-vacuity witnesses already proved in the two previews (the
standard shrinking cylinder for Brendle, the flat three-torus for Bamler) and a
universe-polymorphic version of Bamler's statement, `BamLongCor12StatementAt`, which is the
form needed to connect to `Section01.lean` for `M : Type u`.  No new assumption is introduced.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open _root_.Bundle Set
open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.SpaceOfMetrics
open GenericTypeI
open scoped _root_.Manifold ContDiff ENNReal

namespace GenericTypeI.Audit

universe u

/-! ## A universe-polymorphic form of Bamler's Corollary 1.2

The preview `BamLongCor12Statement` quantifies over `M : Type 0`.  `Section01.lean` is
universe-polymorphic, so the statement needed there is the following one. -/

/-- Universe-polymorphic form of Bamler, *Long-time behavior of 3-dimensional Ricci flow:
Introduction*, Geom. Topol. 22 (2018), Corollary 1.2 (p. 760), arXiv:1411.6658v2
`Cor:nonsingflow`.  This is the same statement as `BamLongCor12Statement` with
`M : Type u`; at `u = 0` it is definitionally equal to the preview
(`bamLongCor12StatementAt_zero`). -/
def BamLongCor12StatementAt : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [IsManifold ThreeModel 1 M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
    [BoundarylessManifold ThreeModel M]
    (g0 : SmoothRiemannianMetric ThreeModel M),
    Nonempty (TangentOrientationSection M) →
    maximalTime (I := ThreeModel) (M := M) g0 = ⊤ →
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : M,
      curvatureNormAt (I := ThreeModel) (M := M) g0 t x < C / (t + 1)

/-- At universe zero the polymorphic form is the preview statement. -/
theorem bamLongCor12StatementAt_zero :
    BamLongCor12StatementAt.{0} ↔ BamLongCor12Statement :=
  Iff.rfl

/-! ## The `maximalTime = ⊤` edge case

`maximalFlowMetric` is a junk value `g0` outside `0 ≤ t < maximalTime g0`; the next lemmas
show that when `maximalTime g0 = ⊤` it is the time-`t` slice of a genuine `FlowTo` for every
`t ≥ 0`, and that `curvatureNormAt` is the full Riemann norm of that genuine slice. -/

section MaximalFlow

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [IsManifold ThreeModel 1 M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold ThreeModel M]

omit [SigmaCompactSpace M] [CompactSpace M] in
/-- `maximalTime g0 = ⊤` is exactly Bamler's "long-time existent" hypothesis: a smooth
Ricci flow starting at `g0` exists on every finite interval `[0, T)`. -/
theorem maximalTime_eq_top_iff_flowTo (g0 : SmoothRiemannianMetric ThreeModel M) :
    maximalTime (I := ThreeModel) (M := M) g0 = ⊤ ↔
      ∀ T : ℝ, 0 < T → Nonempty (FlowTo (I := ThreeModel) (M := M) g0 T) :=
  maximalTime_eq_top_iff (I := ThreeModel) (M := M) g0

omit [SigmaCompactSpace M] in
/-- If the maximal time is infinite, then for every `t ≥ 0` the metric
`maximalFlowMetric g0 t` is the time-`t` slice of a genuine Ricci flow `FlowTo g0 T` with
`T > t`.  In particular it is not the junk value. -/
theorem maximalFlowMetric_eq_genuine_flow_of_maximalTime_top
    (g0 : SmoothRiemannianMetric ThreeModel M)
    (himm : maximalTime (I := ThreeModel) (M := M) g0 = ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ (T : ℝ) (_hT : t < T), ∃ F : FlowTo (I := ThreeModel) (M := M) g0 T,
      maximalFlowMetric (I := ThreeModel) (M := M) g0 t = F.S.family.metric t := by
  obtain ⟨F⟩ := exists_flowTo_of_maximalTime_eq_top (I := ThreeModel) (M := M) g0 himm
    (T := t + 1) (by linarith)
  exact ⟨t + 1, by linarith, F,
    maximalFlowMetric_eq_flow (I := ThreeModel) (M := M) g0 F ht (by linarith)⟩

omit [SigmaCompactSpace M] in
/-- The curvature norm used in `BamLongCor12Statement` is the full `(0,4)` Riemann-tensor
norm of the genuine maximal-flow slice, not a junk quantity, when `maximalTime g0 = ⊤`. -/
theorem curvatureNormAt_eq_genuine_flow_of_maximalTime_top
    (g0 : SmoothRiemannianMetric ThreeModel M)
    (himm : maximalTime (I := ThreeModel) (M := M) g0 = ⊤)
    {t : ℝ} (ht : 0 ≤ t) (x : M) :
    ∃ (T : ℝ) (_hT : t < T), ∃ F : FlowTo (I := ThreeModel) (M := M) g0 T,
      curvatureNormAt (I := ThreeModel) (M := M) g0 t x =
        Real.sqrt
          (Tensor0SBundle.normSq0S (I := ThreeModel) (M := M) (F.S.family.metric t) x 4
            (DifferentialGeometry.Geometry.Curvature.metricRm04
              (I := ThreeModel) (M := M) (F.S.family.metric t) x)) := by
  obtain ⟨T, hT, F, _hF⟩ :=
    maximalFlowMetric_eq_genuine_flow_of_maximalTime_top g0 himm ht
  exact ⟨T, hT, F,
    curvatureNormAt_eq_flow (I := ThreeModel) (M := M) g0 F ht hT x⟩

end MaximalFlow

/-! ## The algebra of `allHorizonTheta` -/

/-- `theta(v) - theta(u) <= 1 / (1 + u)` for `0 <= u < v`, where
`theta(t) = t / (1 + t)` on finite nonnegative `t`. -/
theorem allHorizonTheta_sub_le {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    allHorizonTheta (ENNReal.ofReal v) - allHorizonTheta (ENNReal.ofReal u) ≤
      1 / (u + 1) := by
  rw [allHorizonTheta_ofReal (le_of_lt (lt_of_le_of_lt hu huv)),
    allHorizonTheta_ofReal hu]
  have h1u : 0 < 1 + u := by linarith
  have h1v : 0 < 1 + v := by linarith
  field_simp [ne_of_gt h1u, ne_of_gt h1v]
  nlinarith

/-- `theta` is nondecreasing on finite nonnegative arguments. -/
theorem allHorizonTheta_sub_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    0 ≤ allHorizonTheta (ENNReal.ofReal v) - allHorizonTheta (ENNReal.ofReal u) := by
  rw [allHorizonTheta_ofReal (le_of_lt (lt_of_le_of_lt hu huv)),
    allHorizonTheta_ofReal hu]
  have h1u : 0 < 1 + u := by linarith
  have h1v : 0 < 1 + v := by linarith
  have hden : 0 < (1 + v) * (1 + u) := mul_pos h1v h1u
  rw [div_sub_div _ _ (ne_of_gt h1v) (ne_of_gt h1u)]
  rw [show v * (1 + u) - (1 + v) * u = v - u by ring]
  exact div_nonneg (by linarith) hden.le

/-! ## Bamler's bound implies finiteness of the all-horizon functional -/

section Bridge

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [IsManifold ThreeModel 1 M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold ThreeModel M]

omit [CompactSpace M] in
/-- From Bamler's pointwise bound on `curvatureNormAt`, obtain a positive constant bounding
`curvatureMax` by `C / (u + 1)`. -/
theorem curvatureMax_le_of_pointwise_bound
    (g0 : SmoothRiemannianMetric ThreeModel M)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : M,
      curvatureNormAt (I := ThreeModel) (M := M) g0 t x < C / (t + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 ≤ u →
      curvatureMax (I := ThreeModel) (M := M) g0 u ≤ C / (u + 1) := by
  obtain ⟨C, hCpos, hC⟩ := h
  refine ⟨C, hCpos, ?_⟩
  intro u hu
  by_cases hne : (Set.range (fun x : M =>
      curvatureNormAt (I := ThreeModel) (M := M) g0 u x)).Nonempty
  · rw [curvatureMax]
    exact csSup_le hne (by
      rintro _ ⟨x, rfl⟩
      exact (hC u hu x).le)
  · have hempty : Set.range (fun x : M =>
        curvatureNormAt (I := ThreeModel) (M := M) g0 u x) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    rw [curvatureMax, hempty, Real.sSup_empty]
    exact div_nonneg hCpos.le (by positivity)

omit [CompactSpace M] in
/-- Every summand of `allHorizonFunctional` is bounded by `C` once `curvatureMax` is bounded
by `C / (u + 1)`. -/
theorem allHorizon_term_le (C : ℝ) (hCpos : 0 < C)
    (g0 : SmoothRiemannianMetric ThreeModel M)
    (hK : ∀ u : ℝ, 0 ≤ u →
      curvatureMax (I := ThreeModel) (M := M) g0 u ≤ C / (u + 1))
    (u v : ℚ) (hu : 0 ≤ u) (huv : u < v) :
    ENNReal.ofReal ((1 + (u : ℝ)) ^ 2 *
      curvatureMax (I := ThreeModel) (M := M) g0 (u : ℝ) *
      (allHorizonTheta (ENNReal.ofReal (v : ℝ)) -
        allHorizonTheta (ENNReal.ofReal (u : ℝ)))) ≤ ENNReal.ofReal C := by
  apply ENNReal.ofReal_le_ofReal
  have huR : 0 ≤ (u : ℝ) := by exact_mod_cast hu
  have huvR : (u : ℝ) < (v : ℝ) := by exact_mod_cast huv
  have h1u : 0 < (u : ℝ) + 1 := by linarith
  have hKle : curvatureMax (I := ThreeModel) (M := M) g0 (u : ℝ) ≤
      C / ((u : ℝ) + 1) := hK (u : ℝ) huR
  have htheta := allHorizonTheta_sub_le huR huvR
  have hthetanonneg := allHorizonTheta_sub_nonneg huR huvR
  have hCdiv : 0 ≤ C / ((u : ℝ) + 1) := div_nonneg hCpos.le h1u.le
  have h1 : (1 + (u : ℝ)) ^ 2 *
      curvatureMax (I := ThreeModel) (M := M) g0 (u : ℝ) ≤
      (1 + (u : ℝ)) ^ 2 * (C / ((u : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hKle (sq_nonneg _)
  have h2 : (1 + (u : ℝ)) ^ 2 *
      curvatureMax (I := ThreeModel) (M := M) g0 (u : ℝ) *
      (allHorizonTheta (ENNReal.ofReal (v : ℝ)) -
        allHorizonTheta (ENNReal.ofReal (u : ℝ))) ≤
      (1 + (u : ℝ)) ^ 2 * (C / ((u : ℝ) + 1)) * (1 / ((u : ℝ) + 1)) :=
    mul_le_mul h1 htheta hthetanonneg (mul_nonneg (sq_nonneg _) hCdiv)
  refine h2.trans_eq ?_
  field_simp [ne_of_gt h1u]
  ring

omit [IsManifold ThreeModel 1 M] [BoundarylessManifold ThreeModel M] in
/-- The all-horizon functional is zero on the empty manifold. -/
theorem allHorizonFunctional_eq_zero_of_isEmpty (hEmpty : IsEmpty M)
    (g : Met ThreeModel M) : allHorizonFunctional M g = 0 := by
  have hrange : ∀ u : ℝ, Set.range (fun x : M =>
      curvatureNormAt (I := ThreeModel) (M := M) g.toMetric u x) = ∅ :=
    fun u => @Set.range_eq_empty ℝ M hEmpty _
  unfold allHorizonFunctional
  simp only [curvatureMax, hrange, Real.sSup_empty, mul_zero, zero_mul,
    ENNReal.ofReal_zero]
  simp

/-- Extract a positive constant from Bamler's statement, using nonemptiness and the time-zero
slice. -/
theorem bamLong_pointwise_bound
    (hBam : BamLongCor12StatementAt.{u})
    (g0 : SmoothRiemannianMetric ThreeModel M) (hne : Nonempty M)
    (horient : Nonempty (TangentOrientationSection M))
    (himm : maximalTime (I := ThreeModel) (M := M) g0 = ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : M,
      curvatureNormAt (I := ThreeModel) (M := M) g0 t x < C / (t + 1) := by
  obtain ⟨C, hC⟩ := hBam M g0 horient himm
  obtain ⟨x₀⟩ := hne
  have hCpos : 0 < C := by
    have h := hC 0 le_rfl x₀
    have hnonneg : 0 ≤ curvatureNormAt (I := ThreeModel) (M := M) g0 0 x₀ :=
      curvatureNormAt_nonneg (I := ThreeModel) (M := M) g0 0 x₀
    simpa using lt_of_le_of_lt hnonneg h
  exact ⟨C, hCpos, hC⟩

/-- A pointwise bound on `curvatureNormAt` by `C / (t + 1)` makes the all-horizon functional
finite. -/
theorem allHorizonFunctional_lt_top_of_pointwise_bound
    (g : Met ThreeModel M)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : M,
      curvatureNormAt (I := ThreeModel) (M := M) g.toMetric t x < C / (t + 1)) :
    allHorizonFunctional M g < ⊤ := by
  by_cases hM : Nonempty M
  · obtain ⟨C, hCpos, hK⟩ := curvatureMax_le_of_pointwise_bound g.toMetric h
    have hle : allHorizonFunctional M g ≤ ENNReal.ofReal C := by
      unfold allHorizonFunctional
      refine iSup_le ?_
      intro u
      refine iSup_le ?_
      intro hu
      refine iSup_le ?_
      intro v
      refine iSup_le ?_
      intro huv
      refine iSup_le ?_
      intro _hvT
      exact allHorizon_term_le C hCpos g.toMetric hK u v hu huv
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  · have hEmpty : IsEmpty M := not_nonempty_iff.mp hM
    rw [allHorizonFunctional_eq_zero_of_isEmpty hEmpty]
    exact ENNReal.zero_lt_top

/-- **The bridge from Bamler's Corollary 1.2 to Section 1.**  If Bamler's statement holds,
then every immortal metric on a closed orientable three-manifold has finite all-horizon
functional.  This is the form needed by the `all-horizon-category` argument. -/
theorem immortal_allHorizon_lt_top_of_bamLongAt
    (hBam : BamLongCor12StatementAt.{u})
    (g : Met ThreeModel M)
    (horient : Nonempty (TangentOrientationSection M))
    (himm : maximalTime (I := ThreeModel) (M := M) g.toMetric = ⊤) :
    allHorizonFunctional M g < ⊤ := by
  by_cases hM : Nonempty M
  · exact allHorizonFunctional_lt_top_of_pointwise_bound g
      (bamLong_pointwise_bound hBam g.toMetric hM horient himm)
  · have hEmpty : IsEmpty M := not_nonempty_iff.mp hM
    rw [allHorizonFunctional_eq_zero_of_isEmpty hEmpty]
    exact ENNReal.zero_lt_top

end Bridge

/-- The same bridge for the preview statement `BamLongCor12Statement` (universe zero). -/
theorem immortal_allHorizon_lt_top_of_bamLong
    {M : Type} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [IsManifold ThreeModel 1 M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold ThreeModel M]
    (hBam : BamLongCor12Statement)
    (g : Met ThreeModel M)
    (horient : Nonempty (TangentOrientationSection M))
    (himm : maximalTime (I := ThreeModel) (M := M) g.toMetric = ⊤) :
    allHorizonFunctional M g < ⊤ :=
  immortal_allHorizon_lt_top_of_bamLongAt hBam g horient himm

/-! ## Non-vacuity witnesses -/

/-- Re-export of the standard shrinking-cylinder witness for Brendle's Theorem 1.3: the
cylinder is noncompact and is an ancient `kappa`-solution for some `kappa > 0`. -/
theorem brendle_cylinder_nonvacuity :
    PointedFlowNoncompact BrendleCylinder.cylinderFlow ∧
      ∃ κ : ℝ, 0 < κ ∧
        IsAncientKappaSolution (I := CylI) κ BrendleCylinder.cylinderFlow :=
  BrendleCylinder.brendle_nonvacuity_cylinder

/-- The cylinder witness satisfies the cylinder alternative of the conclusion. -/
theorem brendle_cylinder_conclusion :
    IsShrinkingCylinderOrQuotientFlow BrendleCylinder.cylinderFlow :=
  BrendleCylinder.isShrinkingCylinderOrQuotientFlow_cylinderFlow

/-- Re-export of the flat-torus witness for Bamler's Corollary 1.2. -/
theorem bamlong_flatTorus_nonvacuity :
    Nonempty BamLongFlatTorus.FlatTorus3 ∧
      Nonempty (TangentOrientationSection BamLongFlatTorus.FlatTorus3) ∧
      maximalTime (I := ThreeModel) (M := BamLongFlatTorus.FlatTorus3)
        BamLongFlatTorus.flatTorusMetric = ⊤ ∧
      ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : BamLongFlatTorus.FlatTorus3,
        curvatureNormAt (I := ThreeModel) (M := BamLongFlatTorus.FlatTorus3)
          BamLongFlatTorus.flatTorusMetric t x < C / (t + 1) :=
  BamLongFlatTorus.bamlong_nonvacuity_flatTorus

/-- The flat torus instantiates the hypothesis of Bamler's statement: applying the statement
to `FlatTorus3` produces exactly the curvature bound proved directly in the preview. -/
theorem bamlong_flatTorus_instantiates (hBam : BamLongCor12Statement) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : BamLongFlatTorus.FlatTorus3,
      curvatureNormAt (I := ThreeModel) (M := BamLongFlatTorus.FlatTorus3)
        BamLongFlatTorus.flatTorusMetric t x < C / (t + 1) :=
  hBam BamLongFlatTorus.FlatTorus3 BamLongFlatTorus.flatTorusMetric
    BamLongFlatTorus.flatTorus_orientation BamLongFlatTorus.flatTorus_maximalTime

/-- The standard shrinking cylinder instantiates the hypotheses of Brendle's statement:
applying the statement to `cylinderFlow` yields the disjunction proved directly in the
preview. -/
theorem brendle_cylinder_instantiates (hBrendle : BrendleThm13Statement) :
    IsShrinkingCylinderOrQuotientFlow BrendleCylinder.cylinderFlow ∨
      IsBryantSolitonFlow BrendleCylinder.cylinderFlow := by
  obtain ⟨κ, hκsol⟩ := BrendleCylinder.brendle_nonvacuity_cylinder.2
  exact hBrendle BrendleCylinder.cylinderFlow
    (by simp [Module.finrank_prod])
    BrendleCylinder.brendle_nonvacuity_cylinder.1 ⟨κ, hκsol.2⟩

/-- The dimension hypothesis in `BrendleThm13Statement` is automatic. -/
theorem cylI_finrank :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
  simp [Module.finrank_prod]

/-! ## Statement-level observations on the two previews

`BamLongCor12Statement` is the universe-zero case of `BamLongCor12StatementAt`; the latter is
the form that `Section01.lean` needs for an arbitrary `M : Type u`.  Likewise,
`BrendleThm13Statement` only quantifies over `PointedFlowData.{0, 0, 0} (I := CylI)`, so it
cannot be applied to a flow whose model is `ThreeModel` without a model-transport bridge; the
statement should either be universe-polymorphic in the carrier or quantify over an arbitrary
three-dimensional boundaryless model.  These are formal-interface defects, not mathematical
counterexamples: the non-vacuity witnesses above show that both previews are consistent with
their sources. -/

end GenericTypeI.Audit
