/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.LawData
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Liouville
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.SublevelVolume
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.LawCorrection

/-! # The global drift divergence for a Law rotation on an orbifold

The trace of the strain calculates ordinary divergence, so compatibility of the
original field and tensor is sufficient even at nontrivial isotropy. The corrected
rotation is harmonic on each chart, where Law's local stability equation applies. -/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter Manifold MeasureTheory BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.PDE.RicciFlow.Pullback
open scoped Manifold ContDiff Topology

namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}

/-- A tensor realizes the genuine metric Lie derivative of the same vector field. -/
def TensorField.IsStrain (S : TensorField A) (g : RiemannianMetric A) (W : VectorField A) : Prop :=
  ∀ p z v w, S.lift p z (vec2 (I := model) v w) = lieDerivMetric (g.lift p) (W.lift p) z v w

private theorem driftDivergence_change (W : VectorField A) (g : RiemannianMetric A)
    (f : SmoothFunction A) (S : TensorField A) (hS : S.IsStrain g W) :
    ∀ p q u v, Change (A.chart p) (A.chart q) u v →
      outwardDriftDivergence (g.lift p) (f.lift p) (W.lift p) u =
      outwardDriftDivergence (g.lift q) (f.lift q) (W.lift q) v := by
  intro p q u v T
  have hd := (S.trace_norm_change g p q u v T).1
  rw [trace_strain_eq_two_divergence _ _ _ _ (hS p u),
    trace_strain_eq_two_divergence _ _ _ _ (hS q v)] at hd
  have ha := W.action_change f p q u v T
  change divergenceG (g.lift p) (W.lift p) u + mvfderiv model (f.lift p) u (W.lift p u) =
    divergenceG (g.lift q) (W.lift q) v + mvfderiv model (f.lift q) v (W.lift q v)
  linarith only [hd, ha]

/-- The global smooth scalar div W + df(W), using the metric trace on overlapping charts. -/
def VectorField.driftDivergence (W : VectorField A) (g : RiemannianMetric A) (f : SmoothFunction A)
    (S : TensorField A) (hS : S.IsStrain g W) : SmoothFunction A :=
  SmoothFunction.ofLifts (fun p => outwardDriftDivergence (g.lift p) (f.lift p) (W.lift p))
    (driftDivergence_change W g f S hS)

theorem VectorField.driftDivergence_lift (W : VectorField A) (g : RiemannianMetric A)
    (f : SmoothFunction A) (S : TensorField A) (hS : S.IsStrain g W) (p : X) :
    (W.driftDivergence g f S hS).lift p =
      outwardDriftDivergence (g.lift p) (f.lift p) (W.lift p) := by
  ext z
  unfold VectorField.driftDivergence
  exact SmoothFunction.ofLifts_project (fun q =>
    outwardDriftDivergence (g.lift q) (f.lift q) (W.lift q)) (driftDivergence_change W g f S hS) p z

theorem VectorField.driftDivergence_eq_trace_action (W : VectorField A) (g : RiemannianMetric A)
    (f : SmoothFunction A) (S : TensorField A) (hS : S.IsStrain g W) (p : X) :
    W.driftDivergence g f S hS p = S.trace g p / 2 + W.action f p := by
  let z := (A.chart p).origin
  have ht := trace_strain_eq_two_divergence (g.lift p) (W.lift p) z _ (hS p z)
  change divergenceG (g.lift p) (W.lift p) z + mvfderiv model (f.lift p) z (W.lift p z) =
    metricTracePair0SAt (g.lift p) (S.lift p z) / 2 + mvfderiv model (f.lift p) z (W.lift p z)
  linarith only [ht]

namespace LawRotation
variable [SecondCountableTopology X]
  {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N]
  [T3Space N] [SigmaCompactSpace N] {E : SmoothExterior g f N}
  {C : NormalEndChart E.metric E.potential} {K : V →L[ℝ] V} (D : LawRotation E C K)

omit [T3Space N] [SigmaCompactSpace N] in
/-- Each corrected strain is the genuine Lie derivative of its corrected field. -/
theorem corrected_realizes (hs : SolitonEquations g f) :
    (D.strain.corrected g D.coefficient).IsStrain g (D.vector.corrected g f D.coefficient) :=
  fun p => correctedStrain_realizes (g.lift p) (f.lift p) (hs p).soliton (D.vector.lift p)
    D.coefficient (D.strain.lift p) (D.realizes p)

/-- The actual scalar obtained from the corrected field on the whole orbifold. -/
def drift (hs : SolitonEquations g f) : SmoothFunction A :=
  (D.vector.corrected g f D.coefficient).driftDivergence g f (D.strain.corrected g D.coefficient)
    (D.corrected_realizes hs)

omit [T3Space N] [SigmaCompactSpace N] in
/-- The global scalar solves the drift equation at every lift. -/
theorem drift_harmonic (hs : SolitonEquations g f)
    (hL : ∀ p, LawStrainStability (g.lift p) (f.lift p)) (p : X) (z : (A.chart p).Domain) :
    weightedLaplacian (g.lift p) (-(f.lift p)) ((D.drift hs).lift p) z = 0 := by
  let W := (D.vector.corrected g f D.coefficient).lift p
  let h := (D.strain.corrected g D.coefficient).lift p
  have hW (x : (A.chart p).Domain) : weightedVectorLaplacian (g.lift p) (-(f.lift p)) W x = 0 :=
    correctedRotation_drift (g.lift p) (f.lift p) (hs p).soliton
      (hs.local_weightedLaplacian_potential p) (D.vector.lift p) (D.harmonic p) D.coefficient x
  have hr := D.corrected_realizes hs p
  have hstab := hL p W h hW hr
  rw [drift, VectorField.driftDivergence_lift]
  exact driftDivergence_harmonic (g.lift p) (f.lift p) (hs p).soliton
    (hs.local_weightedLaplacian_potential p) W hW h hr hstab z

/-- The corrected drift divergence on the regular exterior is exactly the restriction
of the harmonic scalar on the whole orbifold. -/
theorem drift_project (hs : SolitonEquations g f) (y : N) :
    D.drift hs (E.project y) =
      outwardDriftDivergence E.metric E.potential D.onExterior.corrected y := by
  let S := D.endStrain.corrected D.coefficient
  let W := D.endVector.corrected D.coefficient
  have ht := trace_strain_eq_two_divergence E.metric W.field y (S.field y)
    (correctedStrain_realizes E.metric E.potential (E.soliton hs).soliton D.endVector.field
      D.coefficient D.endStrain.field D.realizes_end y)
  rw [drift, VectorField.driftDivergence_eq_trace_action, (S.trace_norm_project y).1,
    W.action_project y]
  change metricTracePair0SAt E.metric (S.field y) / 2 + mvfderiv model E.potential y (W.field y) =
    divergenceG E.metric W.field y + mvfderiv model E.potential y (W.field y)
  linarith only [ht]

end LawRotation
end BryantOrbifold
