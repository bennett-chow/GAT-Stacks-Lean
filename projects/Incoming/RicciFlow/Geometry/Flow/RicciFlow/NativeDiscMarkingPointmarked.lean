/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdistmove
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointfull

/-! # Simultaneous proper distance and incoming heat approximation -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

open FCapacityReferenceVolumeRicciProof

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.ConvexLogCutoff

open GromovHausdorff
open scoped ENNReal

/-- The proper completion is marked by the given map to the target.
Both the terminal metric and the same-clock heat tests approximate its
distance uniformly, even on pairs varying in the proper completion. -/
def nativeDiscPointJoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ, F) ∞ Y] [T2Space Y] [ConnectedSpace Y]
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {N : Type*} [TopologicalSpace N]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y) (T : ℝ) (p : Y → N)
    (e : X ≃ₜ N) (G : ℝ → N → N → ℝ) : Prop :=
  let D := fun y z => dist (e.symm y) (e.symm z)
  D = (fun y z => limUnder (𝓝[<] T) (fun s => G s y z)) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T,
    let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace Y := (g t).toPseudoMetricSpace
    let Z := Completion Y
    letI : Nonempty Z := Nonempty.map (fun x : Y => (x : Z)) inferInstance
    ∃ hc : CompactSpace Z, let : CompactSpace Z := hc
    ∃ m : Z → N, Continuous m ∧ (∀ x : Y, m x = p x) ∧ Function.Surjective m ∧
      (∀ u : Z → N, Continuous u → (∀ x : Y, u x = p x) → u = m) ∧
      let err := fun a b => |dist a b - D (m a) (m b)|
      let E := sSup {r : ℝ | ∃ a b, err a b = r}
      (∃ a b, E = err a b) ∧ E < ε ∧ (∀ a b, err a b ≤ E) ∧
        ghDist Z X ≤ E / 2 ∧ (∀ x, Metric.diam (m ⁻¹' {x}) ≤ E) ∧
        ∀ a b, |dist a b - G t (m a) (m b)| < ε

/-- Transfer the original marking and use the heat limit only after
fixing the terminal homeomorphism on the regular open. -/
def nativeDiscMarkingPointmarkedContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ, F) ∞ Y] [T2Space Y] [ConnectedSpace Y]
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {N W : Type*} [TopologicalSpace N] (j : W → X) (q : W → N)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y) (T : ℝ) (p : Y → N)
    (G : ℝ → N → N → ℝ),
    nativeDiscMarkedLimit j q T G →
    (∀ e : X ≃ₜ N, (∀ x, e (j x) = q x) → nativeDiscPointDistortion g T (e.symm ∘ p)) →
    ∃ e : X ≃ₜ N, (∀ x, e (j x) = q x) ∧
      (∀ u : X → N, Continuous u → (∀ x, u (j x) = q x) → u = e) ∧
      nativeDiscPointJoint g T p e G

/-- Mark each late proper completion by the actual target and compare its
distance with the dual heat gap at that proper clock. -/
theorem native_disc_marking_pointmarked : nativeDiscMarkingPointmarkedContract := by
  intro F _ _ _ Y _ _ _ _ _ X _ _ _ N W _ j q g T p G hG hd
  obtain ⟨e, he, hu, hl, hδ, _⟩ := hG
  refine ⟨e, he, hu, hδ, ?_⟩
  intro ε hε
  have hε' := half_pos hε
  filter_upwards [hd e he (ε / 2) hε', Metric.tendstoUniformly_iff.mp hl (ε / 2) hε']
    with t ht hlim
  let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : PseudoMetricSpace Y := (g t).toPseudoMetricSpace
  let Z := Completion Y
  obtain ⟨hc, m, hm, hp, hs, huniq, hmax, hsmall, hb, hgh, hf⟩ := ht
  let u := e ∘ m
  refine ⟨hc, u, e.continuous.comp hm, ?_, e.surjective.comp hs, ?_, ?_⟩
  · intro y
    simp only [u, Function.comp_apply, hp, Homeomorph.apply_symm_apply]
  · intro v hv hvp
    have h := huniq (e.symm ∘ v) (e.symm.continuous.comp hv)
      (fun y => congrArg e.symm (hvp y))
    ext a
    exact e.symm.injective ((congrFun h a).trans (e.symm_apply_apply (m a)).symm)
  have heq (a : Z) : e.symm (u a) = m a := e.symm_apply_apply _
  simp only [heq]
  refine ⟨hmax, hsmall.trans (half_lt_self hε), hb, hgh, ?_, ?_⟩
  · intro y
    have heq' : u ⁻¹' {y} = m ⁻¹' {e.symm y} := by
      ext a
      change e (m a) = y ↔ m a = e.symm y
      exact e.toEquiv.eq_symm_apply.symm
    rw [heq']
    exact hf _
  · intro a b
    have hg : |dist (m a) (m b) - G t (u a) (u b)| < ε / 2 := by
      simpa only [Real.dist_eq, heq] using hlim (u a, u b)
    exact (abs_sub_le _ (dist (m a) (m b)) _).trans_lt
      ((add_lt_add ((hb a b).trans_lt hsmall) hg).trans_eq (add_halves ε))

end DifferentialGeometry.PDE.RicciFlow
end
