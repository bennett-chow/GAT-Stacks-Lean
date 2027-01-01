/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the supplied and returned regular point carriers.
-/
import IncomingFamily
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcompatible
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointtransport
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRowmove
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross

/-! # Changing the regular atlas without changing the marked spaces

Pull the supplied metric on U back to V. Use the same map for volume,
completion, heat tests and the algebraic marking.
-/

noncomputable section

open Set UniformSpace MeasureTheory Manifold CategoryTheory AlgebraicGeometry
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential ComplexManifold ComplexManifold.PotentialCurrent
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology
open private disc_dense_completion from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenLength
open private move_gap from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRowmove

namespace MMPCheck

universe u

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V U : Type u} [TopologicalSpace V] [TopologicalSpace U]
    [ChartedSpace F V] [ChartedSpace F U] [IsManifold 𝓘(ℂ, F) ∞ U]

local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)

/-- The supplied manifold U uses an immersed projective atlas on the same
points as V. Obtain the real pullback map with the prescribed point
identification, without postulating differentiability of that identification. -/
theorem compatible_real_atlas {X : Scheme.{0}}
    {n : ℕ} {i : X ⟶ Proj (gradeℂ n)} {r : V → (Sℂ ⟶ X)}
    (hc : nativeDiscPointCompatible n i F r)
    (a : U ≃ₜ V) (d : ℕ) (j : X ⟶ Proj (gradeℂ d)) [IsClosedImmersion j]
    (hj : nativeDiscPointImmersion (gradeℂ d) j MvPolynomial.X
      (MvPolynomial.isHomogeneous_X ℂ) F
      (fun x => r (a x) (IsLocalRing.closedPoint ℂ))
      (fun x => nativeDiscPointEvaluation (r (a x)))) :
    ∃ (f : U ≃ₘ⟮IC, IC⟯ V) (b : V ≃ₘ⟮II, II⟯ U),
      (∀ x, f x = a x) ∧ (∀ x, b (a x) = x) ∧ (∀ x, b.symm x = a x) := by
  obtain ⟨f, hf, _⟩ := hc.2.2 a d j hj
  let b : V ≃ₘ⟮II, II⟯ U :=
    ⟨f.symm.toEquiv, SchwarzPotential.contMDiff_real_of_complex f.symm.contMDiff,
      SchwarzPotential.contMDiff_real_of_complex f.contMDiff⟩
  exact ⟨f, b, hf, fun x => by rw [← hf x]; exact f.symm_apply_apply x, hf⟩

variable [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space U] [T2Space V] [ConnectedSpace U] [ConnectedSpace V]

/-- The map of the completed regular spaces is the unique extension of
the point identification. Its direction goes from the returned atlas
to the supplied one. The completed gap is unchanged for all row pairs. -/
theorem atlas_completion (b : V ≃ₘ⟮II, II⟯ U) (g : SmoothRiemannianMetric II U) :
    let h := Diffeomorph.pullbackMetricCross g b
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
    let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional II
    let : PseudoMetricSpace V := h.toPseudoMetricSpace
    let : PseudoMetricSpace U := g.toPseudoMetricSpace
    letI : MeasurableSpace V := borel V
    letI : MeasurableSpace U := borel U
    Isometry (b : V → U) ∧
      (∃! e : Completion V ≃ᵢ Completion U, ∀ x : V, e x = (b x : Completion U)) ∧
      ∀ μ ν : Measure V, nativeDiscCompletedGap (μ.map b) (ν.map b) =
        nativeDiscCompletedGap μ ν := by
  let h := Diffeomorph.pullbackMetricCross g b
  let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
  let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace V := h.toPseudoMetricSpace
  let : PseudoMetricSpace U := g.toPseudoMetricSpace
  let : MeasurableSpace V := borel V
  let : MeasurableSpace U := borel U
  let : BorelSpace V := ⟨rfl⟩
  let : BorelSpace U := ⟨rfl⟩
  have hb : Isometry (b : V → U) := by
    intro x y
    rw [g.toPseudoMetricSpace_edist, h.toPseudoMetricSpace_edist]
    exact (riemannianEDistOf_pullbackMetricCross g b x y).symm
  have hi := disc_dense_completion b hb b.surjective.denseRange
  obtain ⟨e, he⟩ := hi.exists
  exact ⟨hb, hi, move_gap b hb e he⟩

omit [ConnectedSpace V] [ConnectedSpace U] in
/-- In particular the reference Riemannian volumes correspond. -/
theorem atlas_volume [SigmaCompactSpace V] [SigmaCompactSpace U]
    (b : V ≃ₘ⟮II, II⟯ U) (g : SmoothRiemannianMetric II U) :
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    letI : MeasurableSpace U := borel U
    letI : BorelSpace U := ⟨rfl⟩
    MeasurePreserving b
      (riemannianVolumeMeasure II V (Diffeomorph.pullbackMetricCross g b))
      (riemannianVolumeMeasure II U g) := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  refine ⟨b.continuous.measurable, ?_⟩
  rw [riemannianVolumeMeasure_pullback_cross, Measure.map_map b.continuous.measurable
    b.symm.continuous.measurable]
  simp only [Function.comp_def, b.apply_symm_apply, Measure.map_id']

/-- Use the identical labelled slice for both atlases. Thus its distortion,
Gromov–Hausdorff comparison and entire fibers are unchanged. -/
theorem atlas_represents (b : V ≃ₘ⟮II, II⟯ U) (g : SmoothRiemannianMetric II U)
    {Y N : Type*} [TopologicalSpace Y] [TopologicalSpace N]
    {X : Type*} [MetricSpace X] {p : V → Y} {r : Y → N} {e : X ≃ₜ N} {B : Slice.{u} X}
    (hr : Represents (Diffeomorph.pullbackMetricCross g b) p r e B) :
    Represents g (p ∘ b.symm) r e B := by
  let h := Diffeomorph.pullbackMetricCross g b
  let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
  let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace V := h.toPseudoMetricSpace
  let : PseudoMetricSpace U := g.toPseudoMetricSpace
  obtain ⟨q, hq, _⟩ := (atlas_completion b g).2.1
  obtain ⟨i, a, ha, hm⟩ := hr
  refine ⟨q.symm.trans i, q.symm.toHomeomorph.trans a, ?_, fun z => hm (q.symm z)⟩
  intro x
  change a (q.symm (x : Completion U)) = p (b.symm x)
  have hx : q (b.symm x : V) = (x : Completion U) := by
    rw [hq, b.apply_symm_apply]
  rw [← hx, q.symm_apply_apply, ha]

end MMPCheck

end
