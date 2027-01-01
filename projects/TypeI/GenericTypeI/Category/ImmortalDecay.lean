/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Blackbox.BamLong
public import GenericTypeI.Category.AllHorizon
public import DifferentialGeometry.Geometry.Metric.OrientationCover
public import DifferentialGeometry.Topology.Manifold.OrientationCoverOriented
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
public import DifferentialGeometry.Topology.ThreeManifold.ClosedOrientedStage
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.LocalPullback
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalNorm

/-!
# Unconditional `ImmortalLinearDecay` from Approved Black Box 5 (`bamLong_cor12`)

This file formalizes the Section 3 application of Bamler's long-time curvature estimate
(`paper/generic-type-i.tex`, lines 536--553) to arbitrary (possibly non-orientable or disconnected)
closed smooth three-manifolds `M : Type u`.

Specifically, we prove unconditionally from `GenericTypeI.Blackbox.bamLong_cor12`:
1. `immortalLinearDecay_of_orientable`: `ImmortalLinearDecay M` for any closed orientable
   three-manifold `M : Type u` (handling the empty manifold cleanly).
2. `OrientationDoubleCover M : Type u`: wrapping DG's `tangentOrientationCover` with all
   manifold/compactness/orientability instances, tautological global `TangentOrientationSection`,
   and smooth surjective local-diffeomorphism projection `orientationDoubleCoverProj`.
3. `pullbackCoverMetric`, `FlowTo.pullbackCover`, `maximalTime_pullbackCover_eq_top`, and
   `curvatureNormAt_pullbackCover`: pulling back metrics and maximal Ricci flows along the
   orientation double cover projection, preserving immortality and pointwise curvature norms.
4. `immortalLinearDecay`, `allHorizonCategory_of_crit1_smoothDep`, and
   `thmMainEquivNowhereDense_of_crit1_smoothDep`: eliminating the `ImmortalLinearDecay` hypothesis
   from Section 3.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

open _root_.Bundle Set
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.SpaceOfMetrics
open DifferentialGeometry.Topology.Manifold
open scoped _root_.Manifold ContDiff ENNReal

universe u

section OrientableCase

/-- For any closed orientable smooth three-manifold `M : Type u`, Approved Black Box 5
(`GenericTypeI.Blackbox.bamLong_cor12`) implies `ImmortalLinearDecay M`
(`paper/generic-type-i.tex`, lines 536--540).  Empty manifolds are handled cleanly. -/
theorem immortalLinearDecay_of_orientable
    (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [CompactSpace M] [T2Space M]
    (hOri : Nonempty (TangentOrientationSection M)) :
    ImmortalLinearDecay M := by
  let : IsManifold ThreeModel 1 M :=
    IsManifold.of_le (I := ThreeModel) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  intro g hT
  by_cases hne : Nonempty M
  · obtain ⟨C, hC⟩ :=
      GenericTypeI.Blackbox.bamLong_cor12.{u} M g.toMetric hOri hT
    refine ⟨C, fun t ht => ?_⟩
    obtain ⟨x, hx, -⟩ :=
      curvatureMax_attained (I := ThreeModel) (M := M) g.toMetric t
    rw [hx]
    exact (hC t ht x).le
  · have hEmpty : IsEmpty M := not_nonempty_iff.mp hne
    refine ⟨0, fun t ht => ?_⟩
    have hrange :
        Set.range (curvatureNormAt (I := ThreeModel) (M := M) g.toMetric t) = ∅ :=
      Set.range_eq_empty _
    rw [curvatureMax, hrange, Real.sSup_empty]
    positivity

end OrientableCase

section OrientationDoubleCover

lemma threeSpace_finrank : Module.finrank ℝ ThreeSpace = 3 := by simp

attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

/-- The smooth orientation double cover of a smooth three-manifold `M : Type u`, constructed by
wrapping DG's `tangentOrientationCover` (`paper/generic-type-i.tex`, lines 538--540).  It lives
in the same universe `Type u` as `M`. -/
def OrientationDoubleCover (M : Type u) [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] : Type u :=
  tangentOrientationCover (M := M) threeSpace_finrank

section CoverInstances

variable (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M]

@[instance_reducible]
instance instTopologicalSpaceOrientationDoubleCover :
    TopologicalSpace (OrientationDoubleCover M) :=
  (inferInstance : TopologicalSpace (tangentOrientationCover (M := M) threeSpace_finrank))

@[instance_reducible]
instance instChartedSpaceOrientationDoubleCover :
    ChartedSpace ThreeSpace (OrientationDoubleCover M) :=
  tangentOrientationChartedSpace (M := M) threeSpace_finrank

instance instIsManifoldInftyOrientationDoubleCover :
    IsManifold ThreeModel ∞ (OrientationDoubleCover M) :=
  tangentOrientation_isManifold (M := M) threeSpace_finrank

instance instIsManifoldOneOrientationDoubleCover :
    IsManifold ThreeModel 1 (OrientationDoubleCover M) :=
  IsManifold.of_le (I := ThreeModel) (M := OrientationDoubleCover M) (n := (∞ : ℕ∞ω))
    (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))

instance instT2SpaceOrientationDoubleCover [T2Space M] :
    T2Space (OrientationDoubleCover M) :=
  tangentOrientationCover_t2Space (M := M) threeSpace_finrank

instance instCompactSpaceOrientationDoubleCover [T2Space M] [CompactSpace M] :
    CompactSpace (OrientationDoubleCover M) :=
  tangentOrientationCover_compactSpace (M := M) threeSpace_finrank

instance instSigmaCompactSpaceOrientationDoubleCover [T2Space M] [CompactSpace M] :
    SigmaCompactSpace (OrientationDoubleCover M) :=
  inferInstance

instance instBoundarylessManifoldOrientationDoubleCover :
    BoundarylessManifold ThreeModel (OrientationDoubleCover M) :=
  inferInstance

end CoverInstances

section CoverStructure

variable (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M]

/-- The canonical projection from `OrientationDoubleCover M` to `M`. -/
def orientationDoubleCoverProj : OrientationDoubleCover M → M :=
  tangentOrientationProjection threeSpace_finrank

/-- The canonical projection `orientationDoubleCoverProj M` is surjective: every point `x : M`
carries an orientation of `TangentSpace ThreeModel x`. -/
theorem orientationDoubleCoverProj_surjective :
    Function.Surjective (orientationDoubleCoverProj M) := by
  intro x
  let b : Module.Basis (Fin 3) ℝ (TangentSpace ThreeModel x) :=
    (Module.finBasis ℝ ThreeSpace).reindex (finCongr threeSpace_finrank)
  exact ⟨⟨x, b.orientation⟩, rfl⟩

/-- The canonical projection `orientationDoubleCoverProj M` is a smooth local diffeomorphism. -/
theorem orientationDoubleCoverProj_isLocalDiffeomorph :
    IsLocalDiffeomorph ThreeModel ThreeModel ∞ (orientationDoubleCoverProj M) :=
  tangentOrientationProjection_isLocalDiffeomorph (M := M) threeSpace_finrank

/-- For every `y : OrientationDoubleCover M`, there is a smooth local inverse `PartialDiffeomorph`
from an open neighborhood of `orientationDoubleCoverProj M y` to an open neighborhood of `y`. -/
theorem exists_localInverse_orientationDoubleCoverProj (y : OrientationDoubleCover M) :
    ∃ Ψ : PartialDiffeomorph ThreeModel ThreeModel M (OrientationDoubleCover M) ∞,
      orientationDoubleCoverProj M y ∈ Ψ.source ∧ Ψ (orientationDoubleCoverProj M y) = y ∧
      ∀ z ∈ Ψ.source, orientationDoubleCoverProj M (Ψ z) = z :=
  let hy := orientationDoubleCoverProj_isLocalDiffeomorph M y
  ⟨hy.localInverse, hy.localInverse_mem_source,
    hy.localInverse_left_inv hy.localInverse_mem_target,
    fun _ hz => hy.localInverse_right_inv hz⟩

/-- The orientation double cover `OrientationDoubleCover M` is canonically orientable, admitting
a global `TangentOrientationSection` induced by `tangentOrientationCanonical`. -/
theorem orientationDoubleCover_nonempty_orientation :
    Nonempty (TangentOrientationSection (OrientationDoubleCover M)) := by
  obtain ⟨O, -⟩ := exists_manifoldOrientation_eq_of_compatibleOrientation
    (I := ThreeModel) (M := OrientationDoubleCover M) threeSpace_finrank
    (tangentOrientationCanonical (M := M) threeSpace_finrank)
    (tangentOrientationCanonical_compatible (M := M) threeSpace_finrank)
  exact ⟨TangentOrientationSection.ofManifoldOrientation O⟩

end CoverStructure

section PullbackFlow

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

/-- Pull back a smooth Riemannian metric on `M` to `OrientationDoubleCover M` along the
orientation double cover projection `orientationDoubleCoverProj M`. -/
def pullbackCoverMetric (g : SmoothRiemannianMetric ThreeModel M) :
    SmoothRiemannianMetric ThreeModel (OrientationDoubleCover M) :=
  localPullMetric g (orientationDoubleCoverProj M)
    (orientationDoubleCoverProj_isLocalDiffeomorph M)

/-- Pointwise inner-product naturality of `pullbackCoverMetric`. -/
theorem pullbackCoverMetric_inner (g : SmoothRiemannianMetric ThreeModel M)
    (y : OrientationDoubleCover M) (v w : TangentSpace ThreeModel y) :
    (pullbackCoverMetric g).inner y v w =
      g.inner (orientationDoubleCoverProj M y)
        (mfderiv ThreeModel ThreeModel (orientationDoubleCoverProj M) y v)
        (mfderiv ThreeModel ThreeModel (orientationDoubleCoverProj M) y w) :=
  localPullMetric_inner g (orientationDoubleCoverProj M)
    (orientationDoubleCoverProj_isLocalDiffeomorph M) y v w

variable [CompactSpace M]

/-- Pulling back a smooth Ricci flow `F : FlowTo g₀ T` on `M` along
`orientationDoubleCoverProj M` yields a smooth Ricci flow `FlowTo (pullbackCoverMetric g₀) T`
on `OrientationDoubleCover M`. -/
def pullbackCoverFlow {g₀ : SmoothRiemannianMetric ThreeModel M} {T : ℝ}
    (F : FlowTo (I := ThreeModel) (M := M) g₀ T) :
    FlowTo (I := ThreeModel) (M := OrientationDoubleCover M)
      (pullbackCoverMetric g₀) T where
  time_pos := F.time_pos
  S := F.S.localPullback (orientationDoubleCoverProj M)
    (orientationDoubleCoverProj_isLocalDiffeomorph M)
  isSolution := F.isSolution.localPullback (orientationDoubleCoverProj M)
    (orientationDoubleCoverProj_isLocalDiffeomorph M)
  start := by
    change localPullMetric (F.S.base.metric 0) (orientationDoubleCoverProj M)
      (orientationDoubleCoverProj_isLocalDiffeomorph M) = pullbackCoverMetric g₀
    have hs : F.S.base.metric 0 = g₀ := F.start
    rw [hs]
    rfl
  joint := F.S.localPullback_chartGramMatrix_joint_contMDiffOn
    (orientationDoubleCoverProj M)
    (orientationDoubleCoverProj_isLocalDiffeomorph M)
    (Ico 0 T) F.joint
  pde := by
    intro t ht y v w
    let proj := orientationDoubleCoverProj M
    let hproj := orientationDoubleCoverProj_isLocalDiffeomorph M
    let v' := mfderiv ThreeModel ThreeModel proj y v
    let w' := mfderiv ThreeModel ThreeModel proj y w
    have hpde := F.pde t ht (proj y) v' w'
    have hinner :
        (fun s : ℝ =>
          ((F.S.localPullback proj hproj).family.metric s).inner y v w) =
        fun s : ℝ => (F.S.family.metric s).inner (proj y) v' w' := by
      funext s
      exact localPullMetric_inner (F.S.family.metric s) proj hproj y v w
    have hric :
        ricciTensor (I := ThreeModel)
            ((F.S.localPullback proj hproj).family.metric t) y v w =
          ricciTensor (I := ThreeModel) (F.S.family.metric t) (proj y) v' w' :=
      ricciTensor_localPull (F.S.family.metric t) proj hproj y v w
    rw [hinner, hric]
    exact hpde

@[simp]
theorem pullbackCoverFlow_metric {g₀ : SmoothRiemannianMetric ThreeModel M} {T : ℝ}
    (F : FlowTo (I := ThreeModel) (M := M) g₀ T) (t : ℝ) :
    ((pullbackCoverFlow F).S.family.metric t) =
      pullbackCoverMetric (F.S.family.metric t) := rfl

/-- Immortality passes from `M` to its orientation double cover `OrientationDoubleCover M`. -/
theorem maximalTime_pullbackCover_eq_top
    (g₀ : SmoothRiemannianMetric ThreeModel M)
    (himm : maximalTime (I := ThreeModel) (M := M) g₀ = ⊤) :
    maximalTime (I := ThreeModel) (M := OrientationDoubleCover M)
      (pullbackCoverMetric g₀) = ⊤ := by
  rw [maximalTime_eq_top_iff]
  intro T hT
  obtain ⟨F⟩ := exists_flowTo_of_maximalTime_eq_top (I := ThreeModel) (M := M) g₀ himm hT
  exact ⟨pullbackCoverFlow F⟩

/-- For any time `0 ≤ t < maximalTime g₀`, the pointwise Riemann curvature norm on
`OrientationDoubleCover M` agrees with that on `M` under `orientationDoubleCoverProj M`. -/
theorem curvatureNormAt_pullbackCover_of_lt_maximalTime
    (g₀ : SmoothRiemannianMetric ThreeModel M) {t : ℝ}
    (ht : 0 ≤ t) (htT : ENNReal.ofReal t < maximalTime (I := ThreeModel) (M := M) g₀)
    (y : OrientationDoubleCover M) :
    curvatureNormAt (I := ThreeModel) (M := OrientationDoubleCover M)
        (pullbackCoverMetric g₀) t y =
      curvatureNormAt (I := ThreeModel) (M := M) g₀ t (orientationDoubleCoverProj M y) := by
  obtain ⟨T, ht_lt, ⟨F⟩⟩ :=
    exists_flowTo_gt_of_lt_maximalTime (I := ThreeModel) (M := M) g₀ htT
  rw [curvatureNormAt_eq_flow (I := ThreeModel) (M := OrientationDoubleCover M)
    (pullbackCoverMetric g₀) (pullbackCoverFlow F) ht ht_lt y]
  rw [curvatureNormAt_eq_flow (I := ThreeModel) (M := M) g₀ F ht ht_lt
    (orientationDoubleCoverProj M y)]
  rw [pullbackCoverFlow_metric]
  unfold pullbackCoverMetric
  simp only [metricRm04_apply]
  rw [normSq0S_metricRm04At_localPullMetric (F.S.family.metric t)
    (orientationDoubleCoverProj M) (orientationDoubleCoverProj_isLocalDiffeomorph M) y]

/-- For an immortal Ricci flow on `M`, the pointwise Riemann curvature norm on
`OrientationDoubleCover M` agrees with that on `M` under `orientationDoubleCoverProj M`
for all `t ≥ 0`. -/
theorem curvatureNormAt_pullbackCover
    (g₀ : SmoothRiemannianMetric ThreeModel M)
    (himm : maximalTime (I := ThreeModel) (M := M) g₀ = ⊤)
    {t : ℝ} (ht : 0 ≤ t) (y : OrientationDoubleCover M) :
    curvatureNormAt (I := ThreeModel) (M := OrientationDoubleCover M)
        (pullbackCoverMetric g₀) t y =
      curvatureNormAt (I := ThreeModel) (M := M) g₀ t (orientationDoubleCoverProj M y) :=
  curvatureNormAt_pullbackCover_of_lt_maximalTime g₀ ht
    (by rw [himm]; exact ENNReal.ofReal_lt_top) y

end PullbackFlow

end OrientationDoubleCover

section MainTheorem

/-- **Main Headline Theorem** (`paper/generic-type-i.tex`, lines 536--540):
Unconditionally (from Approved Black Box 5 `GenericTypeI.Blackbox.bamLong_cor12` alone),
every immortal Ricci flow on any closed smooth three-manifold `M : Type u` satisfies linear
curvature decay `K_g(t) ≤ C / (t + 1)` for all `t ≥ 0`.

Proof: lift `g` to `pullbackCoverMetric g` on `OrientationDoubleCover M`, apply
`GenericTypeI.Blackbox.bamLong_cor12` on the orientable closed three-manifold
`OrientationDoubleCover M`, and transfer the pointwise curvature bound back to `M` by
surjectivity of `orientationDoubleCoverProj M`. -/
theorem immortalLinearDecay
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M] :
    ImmortalLinearDecay M := by
  let : IsManifold ThreeModel 1 M :=
    IsManifold.of_le (I := ThreeModel) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  intro g himm
  by_cases hne : Nonempty M
  · have himm_cov :
        maximalTime (I := ThreeModel) (M := OrientationDoubleCover M)
          (pullbackCoverMetric g.toMetric) = ⊤ :=
      maximalTime_pullbackCover_eq_top g.toMetric himm
    obtain ⟨C, hC⟩ := GenericTypeI.Blackbox.bamLong_cor12.{u}
      (OrientationDoubleCover M) (pullbackCoverMetric g.toMetric)
      (orientationDoubleCover_nonempty_orientation M) himm_cov
    refine ⟨C, fun t ht => ?_⟩
    obtain ⟨x, hx, -⟩ :=
      curvatureMax_attained (I := ThreeModel) (M := M) g.toMetric t
    obtain ⟨y, rfl⟩ := orientationDoubleCoverProj_surjective M x
    rw [hx, ← curvatureNormAt_pullbackCover g.toMetric himm ht y]
    exact (hC t ht y).le
  · have hEmpty : IsEmpty M := not_nonempty_iff.mp hne
    refine ⟨0, fun t ht => ?_⟩
    have hrange :
        Set.range (curvatureNormAt (I := ThreeModel) (M := M) g.toMetric t) = ∅ :=
      Set.range_eq_empty _
    rw [curvatureMax, hrange, Real.sSup_empty]
    positivity

/-- The `all-horizon-category` statement of Section 3 (`paper/generic-type-i.tex`, lines
519--579), deduced unconditionally from Part 1 of `thm:criterion` and regular-time smooth
dependence, eliminating the `ImmortalLinearDecay` hypothesis. -/
theorem allHorizonCategory_of_crit1_smoothDep
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    (hCrit1 : ThmCriterionPart1Statement M)
    (hSmoothDep : SmoothDependenceRegularSlab M) :
    AllHorizonCategoryStatement M :=
  allHorizonCategory_of_hyp (M := M) hCrit1 hSmoothDep (immortalLinearDecay M)

/-- `thm:main`'s equivalence between meagreness and nowhere denseness of Bryant blow-ups,
deduced unconditionally from Part 1 of `thm:criterion` and regular-time smooth dependence,
eliminating the `ImmortalLinearDecay` hypothesis. -/
theorem thmMainEquivNowhereDense_of_crit1_smoothDep
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    (hCrit1 : ThmCriterionPart1Statement M)
    (hSmoothDep : SmoothDependenceRegularSlab M) :
    ThmMainEquivNowhereDenseStatement M :=
  thmMainEquivNowhereDense_of_hyp (M := M) hCrit1 hSmoothDep (immortalLinearDecay M)

end MainTheorem

end GenericTypeI
