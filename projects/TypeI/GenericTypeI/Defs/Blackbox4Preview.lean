module

public import
  DifferentialGeometry.Geometry.Flow.RicciFlow.StandardSolution.ShrinkingCylinderSolution
public import DifferentialGeometry.Geometry.Metric.Product.UnitCylinderMetric
public import DifferentialGeometry.Geometry.Neck.ModelWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Locality
public import DifferentialGeometry.Geometry.Metric.Cylinder.ShrinkingCylinderMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
public import
  DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
public import
  DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness.Defs
public import DifferentialGeometry.Geometry.Curvature.Sphere.ConstCurvature
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Curvature.Product
public import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.CylinderQuotients
public import DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.Defs
public import DGExt.Geometry.Flow.RicciFlow.Soliton.Steady

public import DifferentialGeometry.Geometry.Measure.RoundCylinderBallVolume
public import DifferentialGeometry.Geometry.Metric.Cylinder.CylinderAxialNormalization
public import DifferentialGeometry.Geometry.Metric.Scaling.Volume
public import DifferentialGeometry.Geometry.Metric.Pullback.CrossVolumeNaturality
public import DifferentialGeometry.Geometry.Metric.PullbackScaling
/-!
# Black Box 4 (Brendle, Theorem 1.3): verbatim statement and the cylinder witness

This file formalizes the statement of

* S. Brendle, *Ancient solutions to the Ricci flow in dimension 3*,
  Acta Math. 225 (2020) 1--102, Theorem 1.3 (p. 2);
  arXiv:1811.02559v3, `main.thm.c`.

The source text (lines 27--50 of `sources/B/src-1811.02559v3/main.tex`) reads:

> Assume that `(M, g(t))` is a three-dimensional ancient κ-solution which is noncompact.
> Then `(M, g(t))` is isometric to either a family of shrinking cylinders (or a quotient
> thereof), or to the Bryant soliton.

The three-dimensional model used for `(M,g(t))` below is DG's product model
`CylI = (𝓡 2).prod 𝓘(ℝ,ℝ)` on `EuclideanSpace ℝ (Fin 2) × ℝ`, which is a standard
Euclidean model for a three-manifold.  `IsAncientKappaSolution` is DG's predicate from
`DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ModelWitness/Defs.lean`
(it bundles positivity of `κ`, carrier `(-∞,0]`, regular part `(-∞,0)`, connectedness,
completeness at every time, nonnegative curvature operator, a global scalar bound,
κ-noncollapsing at all scales, and non-flatness; dimension three and noncompactness are
separate hypotheses, exactly as in the source).

The conclusion is expressed by the two predicates `IsShrinkingCylinderOrQuotientFlow` and
`IsBryantSolitonFlow` below.  Both are *flow isometries*: a time-independent diffeomorphism
`Φ` from the model to the underlying manifold pulling the model metric at every `t ≤ 0`
back to the metric of the ancient flow.  For the cylinder family the scaling/extinction
parameter `T0 > 0` is explicit; for the Bryant soliton the canonical steady flow
`steadyFlow h f hsol` is used (the soliton predicate is scaling-invariant, as required).
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open _root_.Bundle Set
open DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Metric.Cylinder
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Soliton
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure MeasureTheory
open DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Geometry.Riemannian
open scoped _root_.Manifold ContDiff ENNReal

namespace GenericTypeI

/-- The three-dimensional Euclidean product model used throughout this file. -/
abbrev CylI := (𝓡 2).prod 𝓘(ℝ, ℝ)

/-- A pointed flow is noncompact (with the topology carried by the `PointedFlowData`). -/
def PointedFlowNoncompact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {D : RealTimeInterval} (F : PointedFlowData.{0, 0, 0} (I := I) D) : Prop :=
  letI : TopologicalSpace F.M := F.topology
  ¬ CompactSpace F.M

/-- A flow is isometric to a model flow: there is a time-independent diffeomorphism `Φ`
from the model manifold to the underlying manifold which pulls back every time slice of the
model flow to the corresponding slice of `F` for all times in the interval. -/
def IsFlowIsometric {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {D : RealTimeInterval}
    (F : PointedFlowData.{0, 0, 0} (I := J) D)
    {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
    (g : ℝ → SmoothRiemannianMetric I N) : Prop :=
  letI : TopologicalSpace F.M := F.topology
  letI : ChartedSpace H' F.M := F.charted
  letI : IsManifold J ∞ F.M := F.smooth
  ∃ Φ : N ≃ₘ⟮I, J⟯ F.M, ∀ t ∈ D.carrier,
    Diffeomorph.pullbackMetricCross (F.S.family.metric t) Φ = g t

/-- Alias for `IsFlowIsometric`, matching the packet's requested predicate name. -/
abbrev IsIsometricToFlow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {D : RealTimeInterval}
    (F : PointedFlowData.{0, 0, 0} (I := J) D)
    {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
    (g : ℝ → SmoothRiemannianMetric I N) : Prop :=
  IsFlowIsometric F g

/-- The scale factor of the shrinking cylinder with extinction parameter `T0`; outside
`t < T0` it is a junk value and is never used. -/
def cylinderScale (T0 t : ℝ) : ℝ :=
  if t < T0 then 2 * (T0 - t) else 2 * T0

theorem cylinderScale_pos {T0 : ℝ} (hT0 : 0 < T0) (t : ℝ) :
    0 < cylinderScale T0 t := by
  unfold cylinderScale
  split_ifs with ht
  · exact mul_pos (by norm_num) (sub_pos.mpr ht)
  · exact mul_pos (by norm_num) hT0

/-- The standard shrinking cylinder `2 (T0 - t) g_{S^2} + dz^2` with extinction parameter
`T0 > 0`, on `S^2 × ℝ`. -/
def shrinkingCylinderFamily (T0 : ℝ) (hT0 : 0 < T0) (t : ℝ) :
    SmoothRiemannianMetric CylI SpatialNeckCylinder :=
  cylinderMetric (scaleMetric (cylinderScale T0 t) (cylinderScale_pos hT0 t)
    (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))

/-- A family on a quotient of the round cylinder obtained by descending the standard
shrinking cylinder family `2(T0-t)g_{S²}+dz²` along a quotient map.  The compatibility
argument is an explicit field of the model, because it is the precise invariant-metric
condition needed for the descent. -/
def descendedShrinkingCylinder {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) Q]
    [IsManifold ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ Q] [T2Space Q]
    (q : SpatialNeckCylinder → Q)
    (hq : IsLocalDiffeomorph (I := CylI) (J := CylI) ∞ q)
    (hsurj : Function.Surjective q)
    (T0 : ℝ) (hT0 : 0 < T0) (t : ℝ)
    (hcompat : metricFiberCompatible (shrinkingCylinderFamily T0 hT0 t) q hq) :
    SmoothRiemannianMetric CylI Q :=
  descendedMetric (shrinkingCylinderFamily T0 hT0 t) q hq hsurj hcompat

theorem shrinkingCylinderFamily_one_zero :
    shrinkingCylinderFamily 1 (by norm_num) 0 = roundThreeCylinderShrinkerMetric := by
  rw [shrinkingCylinderFamily, roundThreeCylinderShrinkerMetric,
    roundTwoSphereShrinkerMetric, roundSphereShrinkerMetric]
  rw [cylinderMetric]
  congr 1
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [scaleMetric_inner, scaleMetric_inner]
  simp [cylinderScale]

/-- Sanity check: at `T0 = 1, t = 0` the descended standard cylinder family on the
antipodal quotient is DG's `cylinderAntipodalQuotientMetric`. -/
theorem descendedShrinkingCylinder_antipodal_one_zero
    (hcompat : metricFiberCompatible (shrinkingCylinderFamily 1 (by norm_num) 0)
      cylinderAntipodalQuotientMap cylinderAntipodalQuotientMap_isLocalDiffeomorph) :
    descendedShrinkingCylinder cylinderAntipodalQuotientMap
        cylinderAntipodalQuotientMap_isLocalDiffeomorph
        cylinderAntipodalQuotientMap_surjective 1 (by norm_num) 0 hcompat =
      cylinderAntipodalQuotientMetric := by
  apply localPullMetric_injective_of_surjective cylinderAntipodalQuotientMap
    cylinderAntipodalQuotientMap_isLocalDiffeomorph cylinderAntipodalQuotientMap_surjective
  rw [descendedShrinkingCylinder, localPullMetric_descendedMetric,
    localPullMetric_cylinderAntipodalQuotientMetric, shrinkingCylinderFamily_one_zero]

/-- Sanity check: at `T0 = 1, t = 0` the descended standard cylinder family on the
diagonal quotient is DG's `cylinderDiagonalQuotientMetric`. -/
theorem descendedShrinkingCylinder_diagonal_one_zero
    (hcompat : metricFiberCompatible (shrinkingCylinderFamily 1 (by norm_num) 0)
      cylinderDiagonalQuotientMap cylinderDiagonalQuotientMap_isLocalDiffeomorph) :
    descendedShrinkingCylinder cylinderDiagonalQuotientMap
        cylinderDiagonalQuotientMap_isLocalDiffeomorph
        cylinderDiagonalQuotientMap_surjective 1 (by norm_num) 0 hcompat =
      cylinderDiagonalQuotientMetric := by
  apply localPullMetric_injective_of_surjective cylinderDiagonalQuotientMap
    cylinderDiagonalQuotientMap_isLocalDiffeomorph cylinderDiagonalQuotientMap_surjective
  rw [descendedShrinkingCylinder, localPullMetric_descendedMetric,
    localPullMetric_cylinderDiagonalQuotientMetric, shrinkingCylinderFamily_one_zero]

/-- Unconditional form of the antipodal sanity check at `T0 = 1, t = 0`: the required
fiber compatibility is DG's compatibility theorem for `roundThreeCylinderShrinkerMetric`,
transported across `shrinkingCylinderFamily 1 0 = roundThreeCylinderShrinkerMetric`. -/
theorem descendedShrinkingCylinder_antipodal_one_zero_unconditional :
    descendedShrinkingCylinder cylinderAntipodalQuotientMap
        cylinderAntipodalQuotientMap_isLocalDiffeomorph
        cylinderAntipodalQuotientMap_surjective 1 (by norm_num) 0
        (by
          simpa only [shrinkingCylinderFamily_one_zero] using
            cylinderAntipodalQuotientMap_metricFiberCompatible) =
      cylinderAntipodalQuotientMetric :=
  descendedShrinkingCylinder_antipodal_one_zero _

/-- Unconditional form of the diagonal sanity check at `T0 = 1, t = 0`. -/
theorem descendedShrinkingCylinder_diagonal_one_zero_unconditional :
    descendedShrinkingCylinder cylinderDiagonalQuotientMap
        cylinderDiagonalQuotientMap_isLocalDiffeomorph
        cylinderDiagonalQuotientMap_surjective 1 (by norm_num) 0
        (by
          simpa only [shrinkingCylinderFamily_one_zero] using
            cylinderDiagonalQuotientMap_metricFiberCompatible) =
      cylinderDiagonalQuotientMetric :=
  descendedShrinkingCylinder_diagonal_one_zero _

private theorem cylinderMetric_pullback_prod_baseScale
    (c : ℝ) (hc : 0 < c)
    (gS : SmoothRiemannianMetric (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (ψ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ)
    (hψ : Diffeomorph.pullbackMetric lineMetric ψ = lineMetric) :
    Diffeomorph.pullbackMetric (cylinderMetric (scaleMetric c hc gS)) (φ.prodCongr ψ) =
      cylinderMetric (scaleMetric c hc (Diffeomorph.pullbackMetric gS φ)) := by
  rw [cylinderMetric, cylinderMetric, Diffeomorph.pullbackMetric_prodCongr]
  rw [← Diffeomorph.pullbackMetricCross_eq_pullbackMetric (scaleMetric c hc gS) φ]
  rw [Diffeomorph.pullbackMetricCross_scaleMetric]
  rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
  rw [hψ]

theorem roundMetric_antipodal_pullback_scale (c : ℝ) (hc : 0 < c) :
    Diffeomorph.pullbackMetric
        (scaleMetric c hc (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))
        roundTwoSphereAntipodalDiffeomorph =
      scaleMetric c hc (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetric_inner, scaleMetric_inner, scaleMetric_inner]
  exact congrArg (fun z : ℝ => c * z)
    (roundInner_sphereDiffeo (n := 2) (LinearIsometryEquiv.neg ℝ) x v w)

theorem roundMetric_antipodal_pullback :
    Diffeomorph.pullbackMetric (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
        roundTwoSphereAntipodalDiffeomorph =
      roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetric_inner]
  simp only [roundMetric_inner]
  exact roundInner_sphereDiffeo (n := 2) (LinearIsometryEquiv.neg ℝ) x v w

theorem lineMetric_neg_pullback :
    Diffeomorph.pullbackMetric lineMetric
        (ContinuousLinearEquiv.neg ℝ).toDiffeomorph = lineMetric := by
  have hdiffeo :
      (ContinuousLinearEquiv.neg ℝ).toDiffeomorph =
        (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toContinuousLinearEquiv.toDiffeomorph := by
    apply Diffeomorph.ext
    intro x
    rfl
  rw [hdiffeo]
  exact LinearIsometryEquiv.pullbackMetric_euclidean (E := ℝ) (LinearIsometryEquiv.neg ℝ)

theorem cylinderAntipodal_pullback_shrinkingCylinderFamily (T0 : ℝ) (hT0 : 0 < T0) (t : ℝ) :
    Diffeomorph.pullbackMetric (shrinkingCylinderFamily T0 hT0 t)
        cylinderAntipodalDiffeomorph =
      shrinkingCylinderFamily T0 hT0 t := by
  rw [shrinkingCylinderFamily, cylinderAntipodalDiffeomorph]
  rw [cylinderMetric_pullback_prod_baseScale]
  · simp only [roundMetric_antipodal_pullback]
  · exact Diffeomorph.pullbackMetric_refl lineMetric

theorem cylinderDiagonal_pullback_shrinkingCylinderFamily (T0 : ℝ) (hT0 : 0 < T0) (t : ℝ) :
    Diffeomorph.pullbackMetric (shrinkingCylinderFamily T0 hT0 t)
        cylinderDiagonalDiffeomorph =
      shrinkingCylinderFamily T0 hT0 t := by
  rw [shrinkingCylinderFamily, cylinderDiagonalDiffeomorph]
  rw [cylinderMetric_pullback_prod_baseScale]
  · simp only [roundMetric_antipodal_pullback]
  · exact lineMetric_neg_pullback

theorem metricFiberCompatible_shrinkingCylinderFamily_antipodal
    (T0 : ℝ) (hT0 : 0 < T0) (t : ℝ) :
    metricFiberCompatible (shrinkingCylinderFamily T0 hT0 t)
      cylinderAntipodalQuotientMap cylinderAntipodalQuotientMap_isLocalDiffeomorph := by
  have h := metricFiberCompatible_quotientMk_of_invariant
    (I := CylI) (M := SpatialNeckCylinder)
    (G := cylinderAntipodalGroup) (shrinkingCylinderFamily T0 hT0 t)
    (fun gamma => ?_)
  · have hq_eq : cylinderAntipodalQuotientMap_isLocalDiffeomorph =
        MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
          (I := CylI) (G := cylinderAntipodalGroup) (M := SpatialNeckCylinder) := rfl
    rw [hq_eq]
    change metricFiberCompatible (shrinkingCylinderFamily T0 hT0 t) (Quotient.mk'')
      (MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
        (I := CylI) (G := cylinderAntipodalGroup) (M := SpatialNeckCylinder))
    exact h
  · rcases cylinderAntipodalGroup_eq_one_or_generator gamma with hg | hg
    · have hdiff : MulAction.smulDiffeomorph (n := ∞) CylI gamma =
          Diffeomorph.refl CylI SpatialNeckCylinder ∞ := by
        apply Diffeomorph.ext
        intro x
        change gamma.1 x = x
        rw [hg]
        rfl
      rw [hdiff, Diffeomorph.pullbackMetric_refl]
    · have hdiff : MulAction.smulDiffeomorph (n := ∞) CylI gamma =
          cylinderAntipodalDiffeomorph := by
        apply Diffeomorph.ext
        intro x
        change gamma.1 x = cylinderAntipodalDiffeomorph x
        rw [hg]
        rfl
      rw [hdiff, cylinderAntipodal_pullback_shrinkingCylinderFamily]


theorem metricFiberCompatible_shrinkingCylinderFamily_diagonal
    (T0 : ℝ) (hT0 : 0 < T0) (t : ℝ) :
    metricFiberCompatible (shrinkingCylinderFamily T0 hT0 t)
      cylinderDiagonalQuotientMap cylinderDiagonalQuotientMap_isLocalDiffeomorph := by
  have h := metricFiberCompatible_quotientMk_of_invariant
    (I := CylI) (M := SpatialNeckCylinder)
    (G := cylinderDiagonalGroup) (shrinkingCylinderFamily T0 hT0 t)
    (fun gamma => ?_)
  · have hq_eq : cylinderDiagonalQuotientMap_isLocalDiffeomorph =
        MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
          (I := CylI) (G := cylinderDiagonalGroup) (M := SpatialNeckCylinder) := rfl
    rw [hq_eq]
    change metricFiberCompatible (shrinkingCylinderFamily T0 hT0 t) (Quotient.mk'')
      (MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
        (I := CylI) (G := cylinderDiagonalGroup) (M := SpatialNeckCylinder))
    exact h
  · rcases cylinderDiagonalGroup_eq_one_or_generator gamma with hg | hg
    · have hdiff : MulAction.smulDiffeomorph (n := ∞) CylI gamma =
          Diffeomorph.refl CylI SpatialNeckCylinder ∞ := by
        apply Diffeomorph.ext
        intro x
        change gamma.1 x = x
        rw [hg]
        rfl
      rw [hdiff, Diffeomorph.pullbackMetric_refl]
    · have hdiff : MulAction.smulDiffeomorph (n := ∞) CylI gamma =
          cylinderDiagonalDiffeomorph := by
        apply Diffeomorph.ext
        intro x
        change gamma.1 x = cylinderDiagonalDiffeomorph x
        rw [hg]
        rfl
      rw [hdiff, cylinderDiagonal_pullback_shrinkingCylinderFamily]

/-- The cylinder/quotient alternative of Brendle's Theorem 1.3
(`sources/B/src-1811.02559v3/main.tex`, line 49: "isometric to either a family of shrinking
cylinders (or a quotient thereof)"): there exist an extinction parameter `T0 > 0` and a smooth
surjective Riemannian covering map `p : S^2 × ℝ → F.M` pulling back every time slice
`F.S.family.metric t` (`t ≤ 0`) to the standard shrinking round cylinder
`2 (T0 - t) g_{S^2} + dz^2`. -/
def IsShrinkingCylinderOrQuotientFlow
    (F : PointedFlowData.{0, 0, 0} (I := CylI) ancientTimeInterval) : Prop :=
  letI : TopologicalSpace F.M := F.topology
  letI : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) F.M := F.charted
  letI : IsManifold CylI ∞ F.M := F.smooth
  letI : T2Space F.M := F.t2
  ∃ (T0 : ℝ) (hT0 : 0 < T0) (p : SpatialNeckCylinder → F.M)
    (hp : IsLocalDiffeomorph CylI CylI ∞ p),
    IsCoveringMap p ∧ Function.Surjective p ∧
      ∀ t ∈ ancientTimeInterval.carrier,
        localPullMetric (I := CylI) (J := CylI) (F.S.family.metric t) p hp =
          shrinkingCylinderFamily T0 hT0 t

/-- The Bryant-soliton alternative of Brendle's Theorem 1.3: the flow is the canonical
steady flow `steadyFlow h f hsol` of a Bryant soliton, up to a time-independent flow
isometry.  `IsBryantSoliton h f` already contains the steady soliton equation and
completeness, and is invariant under positive scaling of `h`. -/
def IsBryantSolitonFlow
    (F : PointedFlowData.{0, 0, 0} (I := CylI) ancientTimeInterval) : Prop :=
  ∃ (h : SmoothRiemannianMetric (𝓘(ℝ, BryantSpace)) BryantSpace)
    (f : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯)
    (hBry : IsBryantSoliton h f),
    IsFlowIsometric (I := 𝓘(ℝ, BryantSpace)) (J := CylI) F
      (fun t : ℝ => steadyFlow (I := 𝓘(ℝ, BryantSpace)) h f hBry.1 t)

/-- Brendle, *Ancient solutions to the Ricci flow in dimension 3*, Acta Math. 225 (2020),
Theorem 1.3 (p. 2), arXiv:1811.02559v3 `main.thm.c`.

The variable `F` is a pointed three-dimensional ancient κ-solution (`IsAncientKappaSolution`
supplies the carrier `(-∞,0]`, the κ-noncollapsing, completeness, nonnegative curvature
operator, global scalar bound and non-flatness).  `PointedFlowNoncompact` is the
noncompactness hypothesis; `Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3` records
dimension three.  The conclusion is the disjunction of the cylinder/quotient alternative
and the Bryant-soliton alternative, both as flow isometries. -/
def BrendleThm13Statement : Prop :=
  ∀ (F : PointedFlowData.{0, 0, 0} (I := CylI) ancientTimeInterval),
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 →
    PointedFlowNoncompact F →
    (∃ κ : ℝ, IsAncientKappaSolution (I := CylI) κ F) →
    IsShrinkingCylinderOrQuotientFlow F ∨ IsBryantSolitonFlow F

namespace BrendleCylinder




theorem shrinkingCylinderMetric_eq_family_one (t : ℝ) (ht : t ≤ 0) :
    shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t =
      shrinkingCylinderFamily 1 (by norm_num) t := by
  have hsp : sphereScale t = 2 * (1 - t) := by
    unfold sphereScale
    rw [ite_eq_left (by linarith)]
  have hcy : cylinderScale 1 t = 2 * (1 - t) := by
    unfold cylinderScale
    rw [ite_eq_left (by linarith)]
  simp only [shrinkingCylinderMetric, shrinkingCylinderFamily, cylinderMetric, hsp, hcy]


/-- The standard shrinking cylinder as a `SolutionOn` on the ancient interval `(-∞,0]`. -/
def cylinderSolution : SolutionOn (I := CylI) (M := SpatialNeckCylinder) ancientTimeInterval where
  base := { metric := fun t => shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t }

/-- The standard shrinking cylinder is a Ricci flow on `(-∞,0]`: on every closed backward
window it restricts from the known solution on `[a,1)`. -/
theorem cylinderSolution_isSolution :
    IsSolutionOn (I := CylI) (M := SpatialNeckCylinder) cylinderSolution := by
  apply isSolutionOn_of_closed_backward_windows (T := 0) (S := cylinderSolution)
  · intro t ht
    simpa [ancientTimeInterval_carrier] using ht
  · intro n
    let a : ℝ := 0 - ((n + 1 : ℕ) : ℝ)
    have ha1 : a < 1 := by
      dsimp only [a]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hbase : IsSolutionOn (I := CylI) (M := SpatialNeckCylinder)
        ({ base := { metric := fun t =>
            shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t } } :
          SolutionOn (I := CylI) (M := SpatialNeckCylinder)
            (RealTimeInterval.closedOpen a 1 ha1)) :=
      shrinkingCylinderMetric_isSolutionOn_interval (E := EuclideanSpace ℝ (Fin 3))
        ha1 (by norm_num)
    have h0 : a ≤ 0 := by
      dsimp only [a]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hrestrict := isSolutionOn_timeRestrict (I := CylI) (M := SpatialNeckCylinder)
      (S := ({ base := { metric := fun t =>
          shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t } } :
        SolutionOn (I := CylI) (M := SpatialNeckCylinder)
          (RealTimeInterval.closedOpen a 1 ha1)))
      hbase (D' := RealTimeInterval.closed a 0 h0)
      (by intro t ht; exact ⟨ht.1, by linarith [ht.2]⟩)
      (by intro t ht; exact ⟨ht.1, by linarith [ht.2]⟩)
    simpa [a, cylinderSolution, SolutionOn.timeRestrict] using hrestrict

/-- The basepoint of the shrinking cylinder: the north pole at height zero. -/
def cylinderBasepoint : SpatialNeckCylinder :=
  (⟨EuclideanSpace.single 0 1, by simp⟩, 0)

/-- The pointed shrinking cylinder, based at the north pole at height zero. -/
@[reducible] def cylinderFlow : PointedFlowData.{0, 0, 0} (I := CylI) ancientTimeInterval where
  M := SpatialNeckCylinder
  topology := inferInstance
  charted := inferInstance
  smooth := inferInstance
  sigmaCompact := inferInstance
  t2 := inferInstance
  t2TangentBundle := inferInstance
  basepoint := cylinderBasepoint
  S := cylinderSolution
  isSolution := cylinderSolution_isSolution

/-- A genuine quotient flow: an arbitrary ancient solution on the antipodal quotient,
regarded as a `PointedFlowData`. -/
@[reducible] def antipodalQuotientFlow
    (S : SolutionOn (I := CylI) (M := CylinderAntipodalQuotient) ancientTimeInterval)
    (hS : IsSolutionOn S) : PointedFlowData.{0, 0, 0} (I := CylI) ancientTimeInterval where
  M := CylinderAntipodalQuotient
  topology := inferInstance
  charted := inferInstance
  smooth := inferInstance
  sigmaCompact := inferInstance
  t2 := inferInstance
  t2TangentBundle := inferInstance
  basepoint := cylinderAntipodalQuotientMap cylinderBasepoint
  S := S
  isSolution := hS

/-- A genuine quotient flow whose metric is the descended standard family satisfies the
quotient alternative of `IsShrinkingCylinderOrQuotientFlow`. -/
theorem isShrinkingCylinderOrQuotientFlow_of_antipodalQuotient
    (S : SolutionOn (I := CylI) (M := CylinderAntipodalQuotient) ancientTimeInterval)
    (hS : IsSolutionOn S) (T0 : ℝ) (hT0 : 0 < T0)
    (hmetric : ∀ t : ℝ, S.family.metric t =
      descendedShrinkingCylinder cylinderAntipodalQuotientMap
        cylinderAntipodalQuotientMap_isLocalDiffeomorph
        cylinderAntipodalQuotientMap_surjective T0 hT0 t
        (metricFiberCompatible_shrinkingCylinderFamily_antipodal T0 hT0 t)) :
    IsShrinkingCylinderOrQuotientFlow (antipodalQuotientFlow S hS) := by
  refine ⟨T0, hT0, cylinderAntipodalQuotientMap,
    cylinderAntipodalQuotientMap_isLocalDiffeomorph,
    cylinderAntipodalQuotientMap_isCoveringMap,
    cylinderAntipodalQuotientMap_surjective, fun t _ht => ?_⟩
  change localPullMetric (S.family.metric t) cylinderAntipodalQuotientMap
    cylinderAntipodalQuotientMap_isLocalDiffeomorph = shrinkingCylinderFamily T0 hT0 t
  rw [hmetric t]
  exact localPullMetric_descendedMetric (shrinkingCylinderFamily T0 hT0 t)
    cylinderAntipodalQuotientMap cylinderAntipodalQuotientMap_isLocalDiffeomorph
    cylinderAntipodalQuotientMap_surjective
    (metricFiberCompatible_shrinkingCylinderFamily_antipodal T0 hT0 t)


theorem cylinder_noncompact : PointedFlowNoncompact cylinderFlow := by
  change ¬ CompactSpace SpatialNeckCylinder
  intro hcompact
  have hbdd : Bornology.IsBounded (Set.univ : Set ℝ) := by
    have himg : IsCompact (Prod.snd '' (Set.univ : Set SpatialNeckCylinder)) :=
      hcompact.isCompact_univ.image continuous_snd
    simpa only [Set.image_univ, Prod.snd_surjective.range_eq] using himg.isBounded
  exact NormedSpace.unbounded_univ ℝ ℝ hbdd

end BrendleCylinder

namespace BrendleCylinder

/-- The round sphere of radius `sqrt c` (`c > 0`) has nonnegative sectional curvature. -/
theorem scaledRoundSphere_sectional_nonneg {c : ℝ} (hc : 0 < c)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v w : TangentSpace (𝓡 2) x) :
    0 ≤ metricRm04StandardAt (I := 𝓡 2) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (scaleMetric c hc (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))) x v w w v := by
  rw [metricRmStandard_scale (I := 𝓡 2)
    (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (c := c) (hc := hc) (g := roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
    (x := x) (X := v) (Y := w) (Z := w) (W := v)]
  rw [roundMetric_sec_value (E := EuclideanSpace ℝ (Fin 3)) (n := 2) x v w]
  simp only [roundMetric_inner]
  have hcs := real_inner_mul_inner_self_le
    (dIncl (n := 2) x v) (dIncl (n := 2) x w)
  exact mul_nonneg hc.le (sub_nonneg.mpr hcs)

/-- The sectional curvature numerator of a Riemannian product splits as the sum of the
numerators of the factors. -/
theorem rm04_prod_sectional {E F H K M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace K]
    {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] [I.Boundaryless]
    [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
    [BoundarylessManifold J N] [J.Boundaryless] [T2Space M] [T2Space N]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) (x : M × N)
    (v w : TangentSpace (I.prod J) x) :
    metricRm04StandardAt (g.prod h) x v w w v =
      metricRm04StandardAt g x.1 v.1 w.1 w.1 v.1 +
        metricRm04StandardAt h x.2 v.2 w.2 w.2 v.2 := by
  rw [metricRm04StandardAt_apply, metricRm04At_productMetric_apply]
  rfl

/-- The shrinking cylinder has nonnegative sectional curvature on its carrier `t ≤ 0`. -/
theorem cylinder_sectional_nonneg {t : ℝ} (ht : t ≤ 0) (x : SpatialNeckCylinder)
    (v w : TangentSpace CylI x) :
    0 ≤ metricRm04StandardAt (I := CylI) (M := SpatialNeckCylinder)
      (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) x v w w v := by
  have ht1 : t < 1 := by linarith
  rw [shrinkingCylinderMetric_eq_prod (E := EuclideanSpace ℝ (Fin 3)) ht1]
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

/-- The shrinking cylinder has nonnegative curvature operator. -/
theorem cylinder_nonnegativeCurvatureOperator (t : ℝ)
    (ht : t ∈ ancientTimeInterval.carrier) :
    PointedFlowNonnegativeCurvatureOperator (I := CylI) cylinderFlow t := by
  intro x n c v w
  let x' : SpatialNeckCylinder := x
  let v' : Fin n → TangentSpace CylI x' := v
  let w' : Fin n → TangentSpace CylI x' := w
  have ht0 : t ≤ 0 := by simpa [ancientTimeInterval_carrier] using ht
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
    simp [Module.finrank_prod]
  have hsec : ∀ V W : TangentSpace CylI x',
      0 ≤ metricRm04StandardAt (I := CylI) (M := SpatialNeckCylinder)
        (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) x' V W W V :=
    fun V W => cylinder_sectional_nonneg ht0 x' V W
  have hcone : metricAlgebraicCurvatureTensorAt (I := CylI) (M := SpatialNeckCylinder)
      (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) x' ∈
        algebraicCurvatureOperatorNonnegativeCone (I := CylI) :=
    (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
      (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) x' hdim).mpr hsec
  have hquad := (mem_algebraicCurvatureOperatorNonnegativeCone.mp hcone) n c v' w'
  change 0 ≤ ∑ i, ∑ j, c i * c j *
    (metricRm04 (I := CylI) (M := SpatialNeckCylinder)
      (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) x')
      (vec4 (I := CylI) (v' i) (w' i) (w' j) (v' j))
  have hrm : (metricRm04 (I := CylI) (M := SpatialNeckCylinder)
      (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t)) =
      (fun x => metricRm04At (I := CylI) (M := SpatialNeckCylinder)
        (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) x) := by
    funext x
    rw [metricRm04_apply]
  rw [hrm]
  simpa [algebraicCurvatureOperatorQuadraticEval, metricAlgebraicCurvatureTensorAt,
    tensor04StandardAt] using hquad

/-- The scalar curvature of the shrinking cylinder is positive and bounded above by one
on the ancient interval. -/
theorem cylinder_scalarBounded :
    PointedFlowScalarBounded (I := CylI) cylinderFlow 1 := by
  intro t ht x
  have ht0 : t ≤ 0 := by simpa [ancientTimeInterval_carrier] using ht
  have ht1 : t < 1 := by linarith
  change 0 ≤ metricScalarAt (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) x ∧
    metricScalarAt (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) x ≤ 1
  exact ⟨(shrinkingCylinderMetric_scalar_pos ht1 x).le,
    shrinkingCylinderMetric_scalar_le_one ht0 x⟩

/-- The shrinking cylinder is not flat: its scalar curvature is one at time zero. -/
theorem cylinder_notFlat : PointedFlowNotFlat (I := CylI) cylinderFlow := by
  refine pointedFlowNotFlat_of_scalar_ne_zero (I := CylI) cylinderFlow
    (t := 0) (by simp) cylinderFlow.basepoint ?_
  change metricScalarAt (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) 0)
    cylinderBasepoint ≠ 0
  rw [shrinkingCylinderMetric_scalar (by norm_num : (0 : ℝ) < 1)]
  norm_num

/-- Completeness of every time slice of the shrinking cylinder. -/
theorem cylinder_complete (t : ℝ) (_ht : t ∈ ancientTimeInterval.carrier) :
    MetricComplete (I := CylI) (cylinderFlow.atTime (I := CylI) t) :=
  (shrinkingCylinderMetric_complete (E := EuclideanSpace ℝ (Fin 3)) t).complete

end BrendleCylinder

end GenericTypeI

namespace GenericTypeI.BrendleCylinder

theorem isShrinkingCylinderOrQuotientFlow_cylinderFlow :
    IsShrinkingCylinderOrQuotientFlow cylinderFlow := by
  have hcov : IsCoveringMap (id : SpatialNeckCylinder → SpatialNeckCylinder) := fun x => by
    refine (IsEvenlyCovered.of_trivialization
      (f := (id : SpatialNeckCylinder → SpatialNeckCylinder))
      (x := x) (I := Unit)
      (t := { toFun := fun p => (p, ())
              invFun := fun q => q.1
              source := Set.univ
              target := Set.univ ×ˢ Set.univ
              map_source' := fun _ _ => ⟨trivial, trivial⟩
              map_target' := fun _ _ => trivial
              left_inv' := fun _ _ => rfl
              right_inv' := fun _ _ => rfl
              open_source := isOpen_univ
              open_target := isOpen_univ.prod isOpen_univ
              continuousOn_toFun := (continuous_id.prodMk continuous_const).continuousOn
              continuousOn_invFun := continuous_fst.continuousOn
              baseSet := Set.univ
              open_baseSet := isOpen_univ
              source_eq := rfl
              target_eq := rfl
              proj_toFun := fun _ _ => rfl })
      (Set.mem_univ x)).to_isEvenlyCovered_preimage
  refine ⟨1, by norm_num, (Diffeomorph.refl CylI SpatialNeckCylinder ∞ :
      SpatialNeckCylinder → SpatialNeckCylinder),
    (Diffeomorph.refl CylI SpatialNeckCylinder ∞).isLocalDiffeomorph,
    hcov, Function.surjective_id, fun t ht => ?_⟩
  rw [← Diffeomorph.pullbackMetricCross_eq_localPullMetric, Diffeomorph.pullbackMetricCross_refl]
  change shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t =
    shrinkingCylinderFamily 1 (by norm_num) t
  exact shrinkingCylinderMetric_eq_family_one t
    (by simpa [ancientTimeInterval_carrier] using ht)

/-- The individual `BrendleThm13Statement` hypothesis fields for the standard shrinking
cylinder, collected for reference.  The κ-noncollapsing field is proved separately by
`cylinder_noncollapsed`; no gap remains. -/
theorem cylinder_satisfies_hypotheses_except_noncollapsed :
    PointedFlowNoncompact cylinderFlow ∧
      PointedFlowScalarBounded (I := CylI) cylinderFlow 1 ∧
      PointedFlowNotFlat (I := CylI) cylinderFlow ∧
      (∀ t : ℝ, t ∈ ancientTimeInterval.carrier →
        MetricComplete (I := CylI) (cylinderFlow.atTime (I := CylI) t)) ∧
      (∀ t : ℝ, t ∈ ancientTimeInterval.carrier →
        PointedFlowNonnegativeCurvatureOperator (I := CylI) cylinderFlow t) :=
  ⟨cylinder_noncompact, cylinder_scalarBounded, cylinder_notFlat,
    cylinder_complete, cylinder_nonnegativeCurvatureOperator⟩

/-- Conditional form of the cylinder non-vacuity witness: once κ-noncollapsing at all
scales is supplied, the standard shrinking cylinder is an ancient κ-solution. -/
theorem cylinder_isAncientKappaSolution_of_noncollapsed {kappa : ℝ} (hkappa : 0 < kappa)
    (hnc : PointedFlowNoncollapsedAllScales (I := CylI) cylinderFlow kappa) :
    IsAncientKappaSolution (I := CylI) kappa cylinderFlow where
  kappa_pos := hkappa
  carrier_eq := rfl
  regular_eq := rfl
  connected := by
    change ConnectedSpace SpatialNeckCylinder
    infer_instance
  complete := cylinder_complete
  nonnegativeCurvatureOperator := cylinder_nonnegativeCurvatureOperator
  globalScalarBound := ⟨1, cylinder_scalarBounded⟩
  noncollapsed := hnc
  notFlat := cylinder_notFlat


/-- The shrinking cylinder `2(1-t)g_{S²}+dz²` is the pullback of the globally scaled
round cylinder `(1-t) (2g_{S²}+dz²)` under the axial rescaling `z ↦ z / sqrt(1-t)`. -/
theorem shrinkingCylinder_eq_pullback_scaled_round (t : ℝ) (ht : t < 1) :
    shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t =
      Diffeomorph.pullbackMetricCross
        (scaleMetric (1 - t) (by linarith : 0 < 1 - t)
          (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))
        (DifferentialGeometry.Geometry.Metric.Cylinder.cylinderAxialScale
          (1 / Real.sqrt (1 - t)) (by positivity)) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  let v1 : TangentSpace (𝓡 2) x.1 := v.1
  let w1 : TangentSpace (𝓡 2) x.1 := w.1
  let v2 : ℝ := v.2
  let w2 : ℝ := w.2
  rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
  rw [Diffeomorph.pullbackMetric_inner]
  rw [shrinkingCylinderMetric_inner ht]
  rw [scaleMetric_inner]
  rw [roundCylinderMetric_inner]
  rw [DifferentialGeometry.Geometry.Metric.Cylinder.cylinderAxialScale_mfderiv
    (c := 1 / Real.sqrt (1 - t)) (hc := by positivity) (x := x) (V := v)]
  rw [DifferentialGeometry.Geometry.Metric.Cylinder.cylinderAxialScale_mfderiv
    (c := 1 / Real.sqrt (1 - t)) (hc := by positivity) (x := x) (V := w)]
  simp only [DifferentialGeometry.Geometry.Metric.Cylinder.cylinderAxialScale_apply]
  change 2 * (1 - t) * ((roundMetric.inner x.1) v1) w1 + v2 * w2 =
    (1 - t) * (2 * inner ℝ ((dIncl x.1) v1) ((dIncl x.1) w1) +
      1 / Real.sqrt (1 - t) * v2 * (1 / Real.sqrt (1 - t) * w2))
  rw [roundMetric_inner]
  have hC : 0 < 1 - t := by linarith
  have hs : Real.sqrt (1 - t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hC)
  field_simp [hs]
  rw [Real.sq_sqrt hC.le]
  ring


/-- For `t < 1`, the volume of a metric ball of the shrinking cylinder is the volume of
the corresponding metric ball of the globally scaled round cylinder
`(1-t) (2g_{S²}+dz²)`, under the axial rescaling `z ↦ z/sqrt(1-t)`. -/
theorem cylinder_ballVolume_eq_scaledRound (t : ℝ) (ht : t < 1)
    (p : SpatialNeckCylinder) (r : ℝ) :
    riemannianVolumeMeasure (I := CylI) (M := SpatialNeckCylinder)
        (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t)
        (riemannianBallOf (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) p r) =
      riemannianVolumeMeasure (I := CylI) (M := SpatialNeckCylinder)
        (scaleMetric (1 - t) (by linarith : 0 < 1 - t)
          (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))
        (riemannianBallOf (scaleMetric (1 - t) (by linarith : 0 < 1 - t)
          (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))
          (DifferentialGeometry.Geometry.Metric.Cylinder.cylinderAxialScale
            (1 / Real.sqrt (1 - t)) (by positivity) p) r) :=
  letI : MeasurableSpace SpatialNeckCylinder := borel _
  letI : BorelSpace SpatialNeckCylinder := ⟨rfl⟩
  by
  let C : ℝ := 1 - t
  have hC : 0 < C := by dsimp only [C]; linarith
  let h := roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
  let g := scaleMetric C hC h
  let Φ := DifferentialGeometry.Geometry.Metric.Cylinder.cylinderAxialScale
    (1 / Real.sqrt C) (by positivity)
  have hmetric : shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t =
      Diffeomorph.pullbackMetricCross g Φ := by
    simpa only [C, g, h, Φ] using shrinkingCylinder_eq_pullback_scaled_round t ht
  have hpres :=
    DifferentialGeometry.Geometry.Metric.Pullback.volumeMeasurePreserving_pullbackMetricCross
      (I := CylI) (J := CylI) g Φ
  have hpre : Φ ⁻¹' riemannianBallOf g (Φ p) r =
      riemannianBallOf (Diffeomorph.pullbackMetricCross g Φ) p r := by
    ext x
    simp only [Set.mem_preimage, riemannianBallOf, Set.mem_ofPred_eq]
    rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric, Diffeomorph.pullbackMetric_edist]
  have hmeas : MeasurableSet (riemannianBallOf g (Φ p) r) :=
    (isOpen_lt (continuous_riemannianEDist g (Φ p)) continuous_const).measurableSet
  calc
    riemannianVolumeMeasure (I := CylI) (M := SpatialNeckCylinder)
        (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t)
        (riemannianBallOf (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) p r)
      = riemannianVolumeMeasure (I := CylI) (M := SpatialNeckCylinder)
          (Diffeomorph.pullbackMetricCross g Φ)
          (riemannianBallOf (Diffeomorph.pullbackMetricCross g Φ) p r) := by rw [hmetric]
    _ = riemannianVolumeMeasure (I := CylI) (M := SpatialNeckCylinder)
          (Diffeomorph.pullbackMetricCross g Φ) (Φ ⁻¹' riemannianBallOf g (Φ p) r) := by
        rw [hpre]
    _ = riemannianVolumeMeasure (I := CylI) (M := SpatialNeckCylinder) g
          (riemannianBallOf g (Φ p) r) := hpres.measure_preimage hmeas.nullMeasurableSet

theorem cylinder_ballVolume_lower :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (t : ℝ), t ≤ 0 → ∀ (p : SpatialNeckCylinder) (r : ℝ), 0 < r →
      r ^ 4 * Tensor0SBundle.normSq0S (I := CylI) (M := SpatialNeckCylinder)
        (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) p 4
        (metricRm04At (I := CylI) (M := SpatialNeckCylinder)
          (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) p) ≤ 1 →
      ENNReal.ofReal (κ * r ^ 3) ≤
        riemannianVolumeMeasure (I := CylI) (M := SpatialNeckCylinder)
          (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t)
          (riemannianBallOf (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) p r) :=
  letI : MeasurableSpace SpatialNeckCylinder := borel _
  letI : BorelSpace SpatialNeckCylinder := ⟨rfl⟩
  by
  let roundLower :=
    exists_pos_mul_cube_le_riemannianVolumeMeasure_roundCylinder_ball
      (E := EuclideanSpace ℝ (Fin 3))
  obtain ⟨ν, hνpos, hνvol⟩ := roundLower
  refine ⟨ν / 27, by positivity, ?_⟩
  intro t ht p r hr hcontrol
  let C : ℝ := 1 - t
  have hCpos : 0 < C := by dsimp only [C]; linarith
  have hC1 : t < 1 := by linarith
  let h := roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
  let g := scaleMetric C hCpos h
  let Φ := cylinderAxialScale (1 / Real.sqrt C) (by positivity)
  have hscalar : metricScalarAt (I := CylI) (M := SpatialNeckCylinder)
      (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) p = C⁻¹ := by
    dsimp only [C]
    exact shrinkingCylinderMetric_scalar hC1 p
  have hscalar_abs := scalar_abs_le_rm (I := CylI) (M := SpatialNeckCylinder)
    (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) p
  rw [hscalar] at hscalar_abs
  have hCnonneg : 0 ≤ C⁻¹ := by positivity
  rw [abs_of_nonneg hCnonneg] at hscalar_abs
  have hRnonneg : 0 ≤ Tensor0SBundle.normSq0S (I := CylI) (M := SpatialNeckCylinder)
      (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) p 4
      (metricRm04At (I := CylI) (M := SpatialNeckCylinder)
        (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) p) :=
    Tensor0SBundle.normSq0S_nonneg _ _ _ _
  have hR : 1 / (81 * C ^ 2) ≤ Tensor0SBundle.normSq0S (I := CylI) (M := SpatialNeckCylinder)
      (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) p 4
      (metricRm04At (I := CylI) (M := SpatialNeckCylinder)
        (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) p) := by
    have hdim : (Module.finrank ℝ (TangentSpace CylI p) : ℝ) = 3 := by
      change (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ) = 3
      norm_num [Module.finrank_prod]
    rw [hdim] at hscalar_abs
    norm_num at hscalar_abs
    have hsq : (C⁻¹) ^ 2 ≤
        (9 * Real.sqrt (Tensor0SBundle.normSq0S (I := CylI) (M := SpatialNeckCylinder)
          (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) p 4
          (metricRm04At (I := CylI) (M := SpatialNeckCylinder)
            (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) p))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hscalar_abs 2
    rw [mul_pow, Real.sq_sqrt hRnonneg] at hsq
    norm_num at hsq
    have hC2 : 0 < C ^ 2 := by positivity
    field_simp [ne_of_gt hC2] at hsq ⊢
    exact hsq
  have hr4 : r ^ 2 ≤ 9 * C := by
    have h4 : r ^ 4 * (1 / (81 * C ^ 2)) ≤ 1 := by
      calc r ^ 4 * (1 / (81 * C ^ 2)) ≤
            r ^ 4 * Tensor0SBundle.normSq0S (I := CylI) (M := SpatialNeckCylinder)
              (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) p 4
              (metricRm04At (I := CylI) (M := SpatialNeckCylinder)
                (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) t) p) := by
            gcongr
        _ ≤ 1 := hcontrol
    have hC2 : 0 < C ^ 2 := by positivity
    have hr4' : r ^ 4 ≤ 81 * C ^ 2 := by
      field_simp [ne_of_gt hC2] at h4 ⊢
      nlinarith
    nlinarith [sq_nonneg (r ^ 2 - 9 * C)]
  have hradius : r ≤ 3 * Real.sqrt C := by
    have hsq : (3 * Real.sqrt C) ^ 2 = 9 * C := by rw [mul_pow, Real.sq_sqrt hCpos.le]; ring
    nlinarith [sq_nonneg (r - 3 * Real.sqrt C), Real.sqrt_nonneg C, hr]
  have hρpos : 0 < r / Real.sqrt C := div_pos hr (Real.sqrt_pos.mpr hCpos)
  have hvolEq := cylinder_ballVolume_eq_scaledRound t hC1 p r
  rw [hvolEq]
  have hscale := volume_riemannianBallOf_scaleMetric C hCpos h (Φ p) (r / Real.sqrt C)
  rw [mul_div_cancel₀ r (ne_of_gt (Real.sqrt_pos.mpr hCpos))] at hscale
  rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 by
    simp [Module.finrank_prod]] at hscale
  rw [hscale]
  by_cases hρ : r / Real.sqrt C ≤ 1
  · have hν := hνvol (Φ p) (r / Real.sqrt C) hρpos hρ
    have hν' : ENNReal.ofReal (ν * r ^ 3) =
        ENNReal.ofReal (Real.sqrt C) ^ 3 * ENNReal.ofReal (ν * (r / Real.sqrt C) ^ 3) := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg C), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hCpos)]
    calc
      ENNReal.ofReal ((ν / 27) * r ^ 3) ≤ ENNReal.ofReal (ν * r ^ 3) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith [sq_nonneg r, hνpos.le, pow_nonneg hr.le 3]
      _ = ENNReal.ofReal (Real.sqrt C) ^ 3 * ENNReal.ofReal (ν * (r / Real.sqrt C) ^ 3) := hν'
      _ ≤ ENNReal.ofReal (Real.sqrt C) ^ 3 *
            riemannianVolumeMeasure (I := CylI) (M := SpatialNeckCylinder) h
              (riemannianBallOf h (Φ p) (r / Real.sqrt C)) := by
        exact mul_le_mul' le_rfl hν
  · have hρ1 : 1 ≤ r / Real.sqrt C := le_of_lt (lt_of_not_ge hρ)
    have hν1 := hνvol (Φ p) 1 zero_lt_one le_rfl
    have hmono : riemannianVolumeMeasure (I := CylI) (M := SpatialNeckCylinder) h
        (riemannianBallOf h (Φ p) 1) ≤
        riemannianVolumeMeasure (I := CylI) (M := SpatialNeckCylinder) h
          (riemannianBallOf h (Φ p) (r / Real.sqrt C)) :=
      measure_mono (riemannianBallOf_mono h (Φ p) hρ1)
    have hνle : ENNReal.ofReal ν ≤ riemannianVolumeMeasure (I := CylI) (M := SpatialNeckCylinder) h
        (riemannianBallOf h (Φ p) (r / Real.sqrt C)) := by
      simpa only [one_pow, mul_one] using hν1.trans hmono
    have hpow : (Real.sqrt C) ^ 3 = C * Real.sqrt C := by
      calc (Real.sqrt C) ^ 3 = (Real.sqrt C) ^ 2 * Real.sqrt C := by ring
        _ = C * Real.sqrt C := by rw [Real.sq_sqrt hCpos.le]
    have hreal : (ν / 27) * r ^ 3 ≤ ν * (Real.sqrt C) ^ 3 := by
      have hr3 : r ^ 3 ≤ 27 * (Real.sqrt C) ^ 3 := by
        have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ r) hradius 3
        nlinarith
      nlinarith [hνpos.le]
    calc
      ENNReal.ofReal ((ν / 27) * r ^ 3) ≤ ENNReal.ofReal (ν * (Real.sqrt C) ^ 3) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (Real.sqrt C) ^ 3 * ENNReal.ofReal ν := by
        rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg C), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ ENNReal.ofReal (Real.sqrt C) ^ 3 *
            riemannianVolumeMeasure (I := CylI) (M := SpatialNeckCylinder) h
              (riemannianBallOf h (Φ p) (r / Real.sqrt C)) := by
        exact mul_le_mul' le_rfl hνle


theorem cylinder_noncollapsed :
    ∃ κ : ℝ, 0 < κ ∧ PointedFlowNoncollapsedAllScales (I := CylI) cylinderFlow κ:= by
  obtain ⟨κ, hκ, hvol⟩ := cylinder_ballVolume_lower
  refine ⟨κ, hκ, ?_⟩
  intro time B hB
  have ht : (time : ℝ) ≤ 0 := by
    simpa
      [ancientTimeInterval_carrier]
      using time.2
  have hcenter : B.center ∈ B.set := by
    rw [FlowMetricBall.set, FlowMetricBall.setAt]
    change riemannianEDistOf (I := CylI) (M := SpatialNeckCylinder)
      (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (time : ℝ)) B.center B.center <
        ENNReal.ofReal B.radius
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr B.radius_pos
  have hcontrol : B.radius ^ 4 *
      Tensor0SBundle.normSq0S (I := CylI) (M := SpatialNeckCylinder)
        (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (time : ℝ)) B.center 4
        (metricRm04At (I := CylI) (M := SpatialNeckCylinder)
          (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (time : ℝ)) B.center) ≤ 1 := by
    have h := hB B.center hcenter
    simpa only [FlowMetricBall.rmNormSq, FlowMetricBall.set, FlowMetricBall.setAt,
      cylinderFlow, cylinderSolution, SolutionOn.family_metric, SolutionFamily.rm04,
      metricRm04_apply] using h
  have hvolB := hvol (time : ℝ) ht B.center B.radius B.radius_pos hcontrol
  refine ⟨hκ, ?_⟩
  simp only [FlowMetricBall.volume, FlowMetricBall.set, FlowMetricBall.setAt,
    volumeMeasureOn_eq_metric, SolutionOn.family_metric, cylinderFlow, cylinderSolution]
  rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 by simp [Module.finrank_prod]]
  change ENNReal.ofReal κ * ENNReal.ofReal B.radius ^ 3 ≤
    riemannianVolumeMeasure (I := CylI) (M := SpatialNeckCylinder)
      (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (time : ℝ))
      (riemannianBallOf (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (time : ℝ))
        B.center B.radius)
  convert hvolB using 1
  rw [ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_pow B.radius_pos.le]


/-- Unconditional non-vacuity witness for Brendle's Theorem 1.3: the standard shrinking
cylinder is noncompact and is an ancient κ-solution for some κ > 0. -/
theorem brendle_nonvacuity_cylinder :
    PointedFlowNoncompact cylinderFlow ∧
      ∃ κ : ℝ, 0 < κ ∧ IsAncientKappaSolution (I := CylI) κ cylinderFlow := by
  obtain ⟨κ, hκ, hnc⟩ := cylinder_noncollapsed
  exact ⟨cylinder_noncompact, κ, hκ,
    cylinder_isAncientKappaSolution_of_noncollapsed hκ hnc⟩

end GenericTypeI.BrendleCylinder
