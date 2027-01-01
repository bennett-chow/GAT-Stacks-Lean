/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Construction.Immersion
import DifferentialGeometry.Geometry.Metric.Product
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Metrics induced from a product with a fixed factor

A fixed immersion into a product inherits the quadratic time-derivative bound
of its evolving first metric factor, with the same nonnegative constant. The
second factor is arbitrary and time independent. Derivatives are within an
arbitrary time set, so this includes one-sided endpoint bounds.

A smooth map whose composition with the immersion has constant second component
preserves the pullback of the first metric exactly. This is a bilinear identity, with the
actual derivatives of the displayed maps. It does not claim metric agreement
for a graph with nonconstant height.

Smoothness of the first component follows from the displayed composition law;
no extra regularity hypothesis on that component is imposed.

These are the elementary metric identities used for the compact regular-level
construction. They do not construct that level, its connected component, a
smooth time collar or a heat kernel.
-/

noncomputable section
open Manifold Set DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] {B : Type*} [TopologicalSpace B]
  {L : ModelWithCorners ℝ A B} [L.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace B P] [IsManifold L ∞ P] [T2Space P]

/-- A product-induced family inherits the first factor's quadratic derivative
bound. The immersion and second metric factor are time independent. -/
theorem exists_derivWithin_immersionInducedMetric_prod_le
    (g : ℝ → SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : P → M × N} (hf : IsImmersion L (I.prod J) ∞ f)
    {D : Set ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hderiv : ∀ r ∈ D, ∀ x : M, ∀ v : TangentSpace I x,
      ∃ d : ℝ, HasDerivWithinAt (fun t => (g t).inner x v v) d D r ∧
        |d| ≤ C * (g r).inner x v v)
    {r : ℝ} (hr : r ∈ D) (p : P) (v : TangentSpace L p) :
    ∃ d : ℝ,
      HasDerivWithinAt (fun t => (immersionInducedMetric ((g t).prod h) hf).inner p v v)
        d D r ∧
      |d| ≤ C * (immersionInducedMetric ((g r).prod h) hf).inner p v v := by
  let w := mfderiv L (I.prod J) f p v
  obtain ⟨d, hd, hb⟩ := hderiv r hr (f p).1 w.1
  refine ⟨d, ?_, ?_⟩
  · simpa only [immersionInducedMetric_inner, SmoothRiemannianMetric.prod_inner] using
      hd.add_const (h.inner (f p).2 w.2 w.2)
  · rw [immersionInducedMetric_inner, SmoothRiemannianMetric.prod_inner]
    exact hb.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (metric_inner_self_nonneg h (f p).2 w.2)) hC)
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H' Q]

/-- An induced product metric agrees with the first factor along a map with
constant second component. This includes a graph over an open subset: its first
component is the subtype inclusion. Both pairings use the actual derivatives. -/
theorem immersionInducedMetric_prod_inner_of_comp_eq_const
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : P → M × N} (hf : IsImmersion L (I.prod J) ∞ f)
    {e : Q → P} (he : ContMDiff I' L ∞ e) (k : Q → M) (q : N)
    (hfe : ∀ x, f (e x) = (k x, q)) (x : Q) (v w : TangentSpace I' x) :
    (immersionInducedMetric (g.prod h) hf).inner (e x)
      (mfderiv I' L e x v) (mfderiv I' L e x w) =
        g.inner (k x) (mfderiv I' I k x v) (mfderiv I' I k x w) := by
  have hcomp : f ∘ e = fun x => (k x, q) := funext hfe
  have hgraph := hf.contMDiff.comp he
  change ContMDiff I' (I.prod J) ∞ (f ∘ e) at hgraph
  rw [hcomp] at hgraph
  have hk := hgraph.fst
  have hd := mfderiv_comp x (hf.contMDiff.mdifferentiableAt (by simp))
    (he.mdifferentiableAt (by simp))
  rw [hcomp] at hd
  have hp : mfderiv I' (I.prod J) (fun x => (k x, q)) x =
      (mfderiv I' I k x).prod 0 := by
    exact (mfderiv_prodMk (hk.mdifferentiableAt (by simp)) mdifferentiableAt_const).trans (by
      simp only [mfderiv_const]
      rfl)
  rw [hp] at hd
  have hv (u : TangentSpace I' x) :
      mfderiv L (I.prod J) f (e x) (mfderiv I' L e x u) = (mfderiv I' I k x u, 0) :=
    (congrArg (fun a => a u) hd).symm
  rw [immersionInducedMetric_inner, SmoothRiemannianMetric.prod_inner, hv v, hv w, hfe]
  change g.inner (k x) (mfderiv I' I k x v) (mfderiv I' I k x w) + h.inner q 0 0 = _
  rw [(h.inner q).map_zero, zero_apply, add_zero]
end RicciFlow.Geometry.Metric
