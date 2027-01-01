/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Tactic

/-!
# Harmonic charts and harmonic radius

Definition 2.9 of Cheeger–Naber (Annals 182, p. 1105) uses a coordinate
ball in Euclidean space. The inverse components are harmonic on its image.
The metric test adds the uniform coefficient error to the scaled uniform
first derivative error, with both suprema taken over the entire ball.
-/

noncomputable section
open Manifold Set
open scoped ENNReal Manifold ContDiff
namespace DifferentialGeometry
namespace HarmonicRadius
open Geometry.Operator Geometry.Connection
abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M]

/-- Component of the metric pulled back along the actual coordinate map. -/
def coefficient (g : SmoothRiemannianMetric (𝓡 n) M) (φ : Coordinates n → M)
    (i j : Fin n) (z : Coordinates n) : ℝ :=
  g.inner (φ z) (mfderiv (𝓡 n) (𝓡 n) φ z (EuclideanSpace.single i 1))
    (mfderiv (𝓡 n) (𝓡 n) φ z (EuclideanSpace.single j 1))

/-- The extended uniform norm on a set also detects unbounded functions. -/
def uniformNormOn {X : Type*} (U : Set X) (f : X → ℝ) : ℝ≥0∞ :=
  ⨆ z : U, ENNReal.ofReal |f z|

theorem uniformNormOn_mono {X : Type*} {U V : Set X} (h : U ⊆ V) (f : X → ℝ) :
    uniformNormOn U f ≤ uniformNormOn V f := by
  apply iSup_le
  intro z
  exact le_iSup_of_le ⟨z.val, h z.property⟩ le_rfl

/-- A single chart on the Euclidean source ball, including both smoothness
directions and the normalized metric test for every triple of coordinates. -/
structure IsChart (g : SmoothRiemannianMetric (𝓡 n) M) (x : M) (r : ℝ)
    (φ : OpenPartialHomeomorph (Coordinates n) M) : Prop where
  radius_pos : 0 < r
  source_subset : Metric.ball 0 r ⊆ φ.source
  center : φ 0 = x
  smooth : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ (Metric.ball 0 r)
  smooth_inverse : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ.symm (φ '' Metric.ball 0 r)
  harmonic : ∀ i : Fin n, ∀ y ∈ φ '' Metric.ball 0 r,
    laplacian (LeviCivita g) g (fun w => φ.symm w i) y = 0
  metric_bound : ∀ i j k : Fin n,
    uniformNormOn (Metric.ball 0 r) (fun z => coefficient g φ i j z - if i = j then 1 else 0) +
      ENNReal.ofReal r * uniformNormOn (Metric.ball 0 r)
        (fun z => fderiv ℝ (coefficient g φ i j) z (EuclideanSpace.single k 1)) ≤
      ENNReal.ofReal (1 / 1000)

def HasChart (g : SmoothRiemannianMetric (𝓡 n) M) (x : M) (r : ℝ) : Prop :=
  ∃ φ, IsChart g x r φ

theorem IsChart.mono {g : SmoothRiemannianMetric (𝓡 n) M} {x : M} {r s : ℝ}
    {φ : OpenPartialHomeomorph (Coordinates n) M} (h : IsChart g x r φ)
    (hs : 0 < s) (hsr : s ≤ r) : IsChart g x s φ := by
  have hsub : Metric.ball (0 : Coordinates n) s ⊆ Metric.ball 0 r := Metric.ball_subset_ball hsr
  exact ⟨hs, hsub.trans h.source_subset, h.center, h.smooth.mono hsub,
    h.smooth_inverse.mono (image_mono hsub), fun i y hy => h.harmonic i y (image_mono hsub hy),
    fun i j k => (add_le_add (uniformNormOn_mono hsub _) (mul_le_mul'
      (ENNReal.ofReal_le_ofReal hsr) (uniformNormOn_mono hsub _))).trans (h.metric_bound i j k)⟩

theorem HasChart.mono {g : SmoothRiemannianMetric (𝓡 n) M} {x : M} {r s : ℝ}
    (h : HasChart g x r) (hs : 0 < s) (hsr : s ≤ r) : HasChart g x s := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, hφ.mono hs hsr⟩

end HarmonicRadius
open HarmonicRadius
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M]

/-- The uncapped harmonic radius, with supremum ∞ in unbounded flat models. -/
def harmonicRadius (g : SmoothRiemannianMetric (𝓡 n) M) (x : M) : ℝ≥0∞ :=
  ⨆ r : {s : ℝ // HasChart g x s}, ENNReal.ofReal r.val

theorem HarmonicRadius.HasChart.le_harmonicRadius {g : SmoothRiemannianMetric (𝓡 n) M}
    {x : M} {r : ℝ} (h : HasChart g x r) : ENNReal.ofReal r ≤ harmonicRadius g x :=
  le_iSup_of_le ⟨r, h⟩ le_rfl

theorem HarmonicRadius.hasChart_of_lt_harmonicRadius {g : SmoothRiemannianMetric (𝓡 n) M}
    {x : M} {r : ℝ} (hr : 0 < r) (h : ENNReal.ofReal r < harmonicRadius g x) :
    HasChart g x r := by
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp h
  exact s.property.mono hr ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp hs).le

end DifferentialGeometry
