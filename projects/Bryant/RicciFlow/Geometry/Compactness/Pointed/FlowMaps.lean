/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedMaps
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps

/-!
# The same pointed manifolds and maps with an actual flow

Adding an actual solution changes no manifold, basepoint, subsequence or
partial diffeomorphism. No assertion identifies the original pointed metric
with a time slice unless that equality is separately supplied.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace DifferentialGeometry.CheegerGromovCompactness

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- Package solutions on the same pointed manifolds and at the same poles.
The metrics of the resulting flow sequence are exactly the supplied metrics. -/
def PointedRiemannianSeq.withFlow (X : PointedRiemannianSeq.{u, uE, uH} I)
    {D : RealTimeInterval} (S : ∀ i, SolutionOn (I := I) (M := (X.obj i).M) D)
    (hS : ∀ i, IsSolutionOn (S i)) : PointedFlowSeq.{u, uE, uH} I where
  D := D
  term i := {
    M := (X.obj i).M
    topology := (X.obj i).topology
    charted := (X.obj i).charted
    smooth := (X.obj i).smooth
    sigmaCompact := (X.obj i).sigmaCompact
    t2 := (X.obj i).t2
    t2TangentBundle := (X.obj i).t2TangentBundle
    basepoint := (X.obj i).basepoint
    S := S i
    isSolution := hS i }

/-- Regard the original pointed maps as maps for the supplied actual flows.
Every partial diffeomorphism, domain and subsequence index is unchanged. -/
def PointedRiemannianConvergenceMaps.withFlow
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {P : PointedRiemannianManifold.{u, uE, uH} I} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X P f)
    {D : RealTimeInterval} (S : ∀ i, SolutionOn (I := I) (M := (X.obj i).M) D)
    (hS : ∀ i, IsSolutionOn (S i)) : PointedCGHMaps (X.withFlow S hS) P f where
  partialDiffeomorph := F.partialDiffeomorph
  source_exhausts := F.source_exhausts
  base_mem := F.base_mem
  basepoint_map := F.basepoint_map

/-- The flow map evaluates to the original map at every point. -/
@[simp] theorem PointedRiemannianConvergenceMaps.withFlow_map
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {P : PointedRiemannianManifold.{u, uE, uH} I} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X P f)
    {D : RealTimeInterval} (S : ∀ i, SolutionOn (I := I) (M := (X.obj i).M) D)
    (hS : ∀ i, IsSolutionOn (S i)) (i : ℕ) (x : P.M) :
    (F.withFlow S hS).map i x = F.map i x := rfl

/-- The source of the flow map is the original source. -/
@[simp] theorem PointedRiemannianConvergenceMaps.withFlow_source
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {P : PointedRiemannianManifold.{u, uE, uH} I} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X P f)
    {D : RealTimeInterval} (S : ∀ i, SolutionOn (I := I) (M := (X.obj i).M) D)
    (hS : ∀ i, IsSolutionOn (S i)) (i : ℕ) :
    (F.withFlow S hS).source i = F.source i := rfl

/-- The target of the flow map is the original target. -/
@[simp] theorem PointedRiemannianConvergenceMaps.withFlow_target
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {P : PointedRiemannianManifold.{u, uE, uH} I} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X P f)
    {D : RealTimeInterval} (S : ∀ i, SolutionOn (I := I) (M := (X.obj i).M) D)
    (hS : ∀ i, IsSolutionOn (S i)) (i : ℕ) :
    (F.withFlow S hS).target i = F.target i := rfl

end DifferentialGeometry.CheegerGromovCompactness
