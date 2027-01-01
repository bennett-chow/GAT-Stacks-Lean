/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltinitial
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcharttrace
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointminors
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointchartsplit
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalkjets
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointheight
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointnormalcurve
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlocusinput
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointordinary
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointzeros
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgraphatlas
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointimplicit
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # The analytic atlas of the entire normal projective curve -/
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

open CategoryTheory.Limits

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

/-- The original section evaluations and full rank in the projective chart
at every point of the curve, with its given topology. -/
def nativeDiscPointCurveCharts {X : Scheme.{0}} (n : ℕ) (j : X ⟶ Proj (gradeℂ n))
    (s : X ⟶ Sℂ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace (ptsℂ s)] [ChartedSpace F (ptsℂ s)] : Prop :=
  let m := fun y : ptsℂ s => y.val (IsLocalRing.closedPoint ℂ)
  let ε := fun y : ptsℂ s => nativeDiscPointEvaluation y.val
  let w : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hw : ∀ a, w a ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  nativeDiscPointSections F m ε ∧
    ∃ k : ptsℂ s → Fin (n + 1),
      (∀ p, nativeDiscRegularPatch (gradeℂ n) j w hw (m ∘ (chartAt F p).symm)
        (fun t => ε ((chartAt F p).symm t)) (chartAt F p p) (k p)) ∧
      ∀ p, Function.Injective (fderiv ℂ (fun z b =>
        nativeDiscPatchEval (gradeℂ n) j (m ∘ (chartAt F p).symm)
          (fun t => ε ((chartAt F p).symm t)) (w (k p))
          (Away.isLocalizationElem (hw (k p)) (hw b)) z) (chartAt F p p))

/-- Derive the atlas from dimension, normality and projective lines. The
identity resolution has no exceptional components. -/
def nativeDiscMarkingPointcurvechartsContract : Prop :=
  ∀ {X : Scheme.{0}} [IsIntegral X] (n : ℕ) (j : X ⟶ Proj (gradeℂ n))
    [IsClosedImmersion j] (s : X ⟶ Sℂ), j ≫ baseℂ n = s →
    Order.krullDim X = 1 → (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    nativeDiscPointHeight s 1 ∧ (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) ∧
    ∀ [TopologicalSpace (ptsℂ s)], nativeDiscPointLines n j (fun y : ptsℂ s => y.val) →
    ∀ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F],
      Module.finrank ℂ F = 1 →
      ∃ _ : ChartedSpace F (ptsℂ s), ∃ _ : IsManifold 𝓘(ℂ, F) ∞ (ptsℂ s),
        nativeDiscPointCurveCharts n j s F

/-- Normality supplies a single parameter at each closed point. Applying
the height comparison to the identity gives the actual dimension needed
for the cotangent computation, including the lower bound. -/
theorem native_disc_marking_pointcurvecharts :
    nativeDiscMarkingPointcurvechartsContract := by
  classical
  intro X _ n j _ s hj hd hn
  have := (native_disc_marking_pointgrading n).2.2.2.2.1
  have : IsProper s := hj ▸ (inferInstance : IsProper (j ≫ baseℂ n))
  have := LocallyOfFiniteType.isLocallyNoetherian s
  have := LocallyOfFiniteType.jacobsonSpace s
  have hnormal := native_disc_marking_pointnormalcurve X ⟨hd.le, hn⟩
  have hreg (x : X) : IsRegularLocalRing (X.presheaf.stalk x) := by
    have := hnormal.1 x
    infer_instance
  let Y := ptsℂ s
  let q := fun y : Y => y.val
  let m := fun y => q y (IsLocalRing.closedPoint ℂ)
  have hpar : nativeDiscPointDivisorParameters s (Empty.elim : Empty → X) 1 := by
    intro y
    obtain ⟨a, ha⟩ := hnormal.2 m y
    refine ⟨a, Empty.elim, ha, ?_⟩
    constructor
    · intro i
      cases i
    intro i
    cases i
  have hO (x : X) : (∀ i : Empty, x ∈ (Empty.elim i : X.Opens)) ↔
      ∃ O : X.Opens, 𝟙 X x ∈ O ∧ IsIso ((𝟙 X) ∣_ O) := by
    exact ⟨fun _ => ⟨⊤, by simp, by infer_instance⟩, fun _ i => nomatch i⟩
  have hdim : Order.krullDim X = ((1 : ℕ) : WithBot ℕ∞) := by simpa using hd
  have hh := (native_disc_marking_pointstalks (𝟙 X) s s (Category.id_comp s)
    Empty.elim Empty.elim 1 hdim (fun i => nomatch i) hO hpar).1
  refine ⟨hh, hreg, ?_⟩
  intro _ hlines F _ _ _ hF
  have hq (y : Y) : q y ≫ j ≫ baseℂ n = 𝟙 _ := by rw [hj]; exact y.property
  have he := native_disc_marking_pointlines n j q hq hlines
  have hr := (native_disc_marking_pointzeros n j s hj).2 he
  have hdim' := (native_disc_marking_pointheight s 1 hh).1
  have ht := native_disc_marking_pointpatchring n j q 1 hq hdim' (fun y => hreg _) hr
  have hm := native_disc_marking_pointjets.2 n j q 1 ht
  have hi := native_disc_marking_pointminors n j q 1 hm
  have hg := native_disc_marking_pointimplicit n j q F (by rwa [hF])
  obtain ⟨c, hc, k, hk, hrank⟩ := native_disc_marking_pointgraphatlas n j s hj q F
    (fun y => y.property) hg
  let ε := fun y => nativeDiscPointEvaluation (q y)
  have : ∀ y, IsLocalHom (ε y) := fun y => Scheme.isLocalHom_stalkClosedPointTo' (q y)
  have hw (p : Y) :=
    (native_disc_marking_pointconstants n j s hj (q ∘ (chartAt F p).symm)
      (fun y => ((chartAt F p).symm y).property) (chartAt F p p) (k p)).2.mp (hk p)
  have hgen := native_disc_marking_pointgrading n
  refine ⟨c, hc, ?_, k, hw, hrank⟩
  exact native_disc_marking_pointsections (gradeℂ n) j MvPolynomial.X hgen.1 hgen.2.1
    F m ε fun p => ⟨chartAt F p, k p, IsManifold.chart_mem_maximalAtlas p,
      mem_chart_source F p, hw p⟩

end DifferentialGeometry.PDE.RicciFlow
end
