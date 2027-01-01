/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TangentFlow
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Contracts
import DifferentialGeometry.Geometry.Metric.Cylinder
import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric

/-! # Blow-up sequences and round slices at infinity

The two limits use different scales. The singularity-model sequence consists of pointed
parabolic blow-ups of a single compact source flow. A tangent flow at infinity is a blow-down
of the resulting ancient flow. The convergence predicates below use Bennett Chow's metric
flow library and its time-slice kernels, couplings, and common correspondences.

See Bamler–Chow–Deng–Ma–Zhang, Definition 1.1, and Bamler, *Compactness theory of the space
of super Ricci flows*, Definitions 6.1 and 6.22 in the journal version.
-/

open Set Filter Bamler Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Topology NNReal ENNReal Manifold ContDiff
noncomputable section
namespace BryantBlueprint
universe u

/-- The common sequence family keeps the actual time domains of each metric flow pair. -/
def limitFamilyTimes (I : ℕ → Set ℝ) (J : Set ℝ) : Option ℕ → Set ℝ
  | none => J
  | some n => I n

def limitFamily {I : ℕ → Set ℝ} {J : Set ℝ} (P : ∀ n, MetricFlowPair.{u} (I n))
    (Q : MetricFlowPair.{u} J) : ∀ i, MetricFlowPair.{u} (limitFamilyTimes I J i)
  | none => Q
  | some n => P n

/-- Unpointed in the choice of distinguished time subset, but retaining the specified
conjugate probability on each time slice. Compact intervals are taken in the limiting domain. -/
def FConvergesOnCompactIntervals {I : ℕ → Set ℝ} {J : Set ℝ}
    (P : ∀ n, MetricFlowPair.{u} (I n)) (Q : MetricFlowPair.{u} J) : Prop :=
  ∃ (A : Set ℝ) (C : MetricFlow.Correspondence.{u, u}
    (fun i => (limitFamily P Q i).flow) A),
    MetricFlowPair.ConvergesWithinOnCompacts (limitFamily P Q) C ∅

/-- Metric-flow part of a finite-time blow-up. The scale here acts on length and its
square acts on time and on the metric tensor. Distinguished measures are the heat kernels
based at the specified points of the original source. -/
def IsFiniteTimeBlowupPair {T : ℝ} (F : MetricFlow.{u} (Ico 0 T))
    (Q : MetricFlowPair.{u} (Iio (0 : ℝ))) : Prop :=
  0 < T ∧ ∃ (t : ℕ → Ico 0 T) (p : ∀ n, F.Slice (t n)) (l : ℕ → ℝ≥0)
    (hl : ∀ n, NeZero (l n)), Tendsto (fun n => (l n : ℝ)) atTop atTop ∧
    FConvergesOnCompactIntervals (fun n => @MetricFlow.rescaledPointedPair _ F
      (t n) (p n) (l n) (hl n)) Q

abbrev RoundLink := Metric.sphere (0 : Euc 4) 1
abbrev RoundCylinder := RoundLink × ℝ
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩

/-- The round product metric at ancient time t, with spherical radius 2√(−t). -/
def cylinderSliceMetric (t : Iio (0 : ℝ)) :
    SmoothRiemannianMetric ((𝓡 3).prod 𝓘(ℝ, ℝ)) RoundCylinder :=
  Metric.cylinderMetric (scaleMetric (-4 * (t : ℝ)) (by linarith [show (t : ℝ) < 0 from t.2])
    (roundMetric (E := Euc 4) (n := 3)))

/-- The shrinking spherical coefficient and the fixed axial coefficient use the same time. -/
theorem cylinderSliceMetric_inner (t : Iio (0 : ℝ)) (p : RoundCylinder)
    (v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) :
    (cylinderSliceMetric t).inner p v w =
      (-4 * (t : ℝ)) * (roundMetric (E := Euc 4) (n := 3)).inner p.1 v.1 w.1 + v.2 * w.2 := by
  rw [cylinderSliceMetric, Metric.cylinderMetric_inner]
  rfl

/-- The intrinsic length distance of the round product tensor on the full cylinder. -/
def cylinderSliceEDist (t : Iio (0 : ℝ)) : RoundCylinder → RoundCylinder → ℝ≥0∞ :=
  riemannianEDistOf (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (cylinderSliceMetric t)

/-- Every strictly negative slice is the entire smooth round cylinder with its intrinsic
length distance. The base-time slice is already part of Bamler's tangent-flow condition. -/
def HasRoundThreeCylinderSlices (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) : Prop :=
  ∀ t : Iio (0 : ℝ), ∃ (ht : (t : ℝ) ∈ Q.times) (e : Q.flow.Slice ⟨t, ht⟩ ≃ RoundCylinder),
    ∀ x y, edist x y = cylinderSliceEDist t (e x) (e y)

/-- The source geometry can use the round-slice consequence of a genuine metric-flow
tangent at infinity. The sequence is quantified by the library tangent-flow predicate. -/
def HasRoundTangentAtInfinity {I : Set ℝ} (F : MetricFlow.{u} I) : Prop :=
  ∃ (t : I) (p : F.Slice t) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))),
    F.IsTangentFlowAtInfinity t p Q ∧ HasRoundThreeCylinderSlices Q

end BryantBlueprint
