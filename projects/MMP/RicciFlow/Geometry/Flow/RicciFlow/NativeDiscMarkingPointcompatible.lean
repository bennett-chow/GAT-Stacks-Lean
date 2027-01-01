/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointprobability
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
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpositive
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmodel
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointleviflow
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointback

/-! # Uniqueness of the regular projective complex atlas -/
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

universe uCarrier

/-- The chart structure represents the actual projective points. A second
projective embedding and any immersed atlas for it give the same complex
structure under the original point identification. -/
def nativeDiscPointCompatible {X : Scheme.{0}} (n : ℕ) (i : X ⟶ Proj (gradeℂ n))
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Type uCarrier} [TopologicalSpace V] [ChartedSpace F V]
    (r : V → (Sℂ ⟶ X)) : Prop :=
  let m := fun y => r y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (r y)
  nativeDiscPointSections F m ε ∧
    nativeDiscPointImmersion (gradeℂ n) i MvPolynomial.X
      (MvPolynomial.isHomogeneous_X ℂ) F m ε ∧
    ∀ {U : Type uCarrier} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℂ, F) ∞ U]
      (e : U ≃ₜ V) (d : ℕ) (j : X ⟶ Proj (gradeℂ d)) [IsClosedImmersion j],
      nativeDiscPointImmersion (gradeℂ d) j MvPolynomial.X
        (MvPolynomial.isHomogeneous_X ℂ) F (m ∘ e) (fun x => ε (e x)) →
      ∃! f : U ≃ₘ⟮𝓘(ℂ, F), 𝓘(ℂ, F)⟯ V, ∀ x, f x = e x

/-- A single full-rank projective patch at each point suffices. The
comparison requires no differential hypothesis on the homeomorphism. -/
def nativeDiscMarkingPointcompatibleContract : Prop :=
  ∀ {X : Scheme.{0}} (n : ℕ) (i : X ⟶ Proj (gradeℂ n)) [IsClosedImmersion i]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type uCarrier} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (r : V → (Sℂ ⟶ X)),
    let m := fun y => r y (IsLocalRing.closedPoint ℂ)
    let ε := fun y => nativeDiscPointEvaluation (r y)
    nativeDiscPointImmersion (gradeℂ n) i MvPolynomial.X
      (MvPolynomial.isHomogeneous_X ℂ) F m ε →
    nativeDiscPointCompatible n i F r

open private back_patch from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointback

variable {X : Scheme.{0}} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {U V : Type uCarrier} [TopologicalSpace U] [TopologicalSpace V]
  [ChartedSpace F U] [ChartedSpace F V]

private lemma compatible_sections [IsManifold 𝓘(ℂ, F) ∞ V]
    (n : ℕ) (i : X ⟶ Proj (gradeℂ n)) [IsClosedImmersion i] (r : V → (Sℂ ⟶ X))
    (hi : nativeDiscPointImmersion (gradeℂ n) i MvPolynomial.X
      (MvPolynomial.isHomogeneous_X ℂ) F (fun x => r x (IsLocalRing.closedPoint ℂ))
        (fun x => nativeDiscPointEvaluation (r x))) :
    nativeDiscPointSections F (fun x => r x (IsLocalRing.closedPoint ℂ))
      (fun x => nativeDiscPointEvaluation (r x)) := by
  let ε := fun x => nativeDiscPointEvaluation (r x)
  have : ∀ x, IsLocalHom (ε x) := fun x => Scheme.isLocalHom_stalkClosedPointTo' (r x)
  have hg := native_disc_marking_pointgrading n
  apply native_disc_marking_pointsections (gradeℂ n) i MvPolynomial.X hg.1 hg.2.1
    F (fun x => r x (IsLocalRing.closedPoint ℂ)) ε
  intro x
  obtain ⟨b, hb, _⟩ := hi x
  exact ⟨chartAt F x, b, IsManifold.chart_mem_maximalAtlas x, mem_chart_source F x, hb⟩

private lemma compatible_map [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ V]
    (n : ℕ) (i : X ⟶ Proj (gradeℂ n)) (r : V → (Sℂ ⟶ X))
    (hi : nativeDiscPointImmersion (gradeℂ n) i MvPolynomial.X
      (MvPolynomial.isHomogeneous_X ℂ) F (fun x => r x (IsLocalRing.closedPoint ℂ))
        (fun x => nativeDiscPointEvaluation (r x)))
    (hm : Continuous (fun x => r x (IsLocalRing.closedPoint ℂ)))
    (e : U ≃ₜ V) (a : U → (Sℂ ⟶ X)) (he : ∀ x, a x = r (e x))
    (hs : nativeDiscPointSections F (fun x => a x (IsLocalRing.closedPoint ℂ))
      (fun x => nativeDiscPointEvaluation (a x))) :
    ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ e := by
  have h : a = fun x => r (e x) := funext he
  subst a
  intro x
  obtain ⟨b, hb, hrank⟩ := hi (e x)
  refine back_patch (gradeℂ n) i MvPolynomial.X (MvPolynomial.isHomogeneous_X ℂ)
    (fun y => r y (IsLocalRing.closedPoint ℂ)) (fun y => nativeDiscPointEvaluation (r y))
    e x (chartAt F (e x)) b (IsManifold.chart_mem_maximalAtlas (e x))
    (mem_chart_source F (e x)) hb hm e.continuous.continuousAt ?_ hrank
  intro W hx u
  obtain ⟨E, _, hE⟩ := hs.1.2 W x hx
  have hval := Eventually.of_forall (f := 𝓝 x) fun y hy => hE y hy u
  exact ⟨fun y => E y u, hs.2 W x hx u _ hval, hval⟩

/-- Regular section values detect both directions using the local
inverse of the destination immersion in each direction. -/
theorem native_disc_marking_pointcompatible : nativeDiscMarkingPointcompatibleContract := by
  intro X n i _ E _ _ _ Y _ _ _ r m ε hi
  have hs := compatible_sections n i r hi
  refine ⟨hs, hi, ?_⟩
  intro Z _ _ _ e d j _ hj
  let a := r ∘ e
  have ht := compatible_sections d j a hj
  have h₁ := compatible_map n i r hi hs.1.1 e a (fun _ => rfl) ht
  have h₂ := compatible_map d j a hj ht.1.1 e.symm r (fun x => by simp [a]) hs
  exact ⟨⟨e.toEquiv, h₁, h₂⟩, fun _ => rfl, fun f hf => Diffeomorph.ext hf⟩

end DifferentialGeometry.PDE.RicciFlow
end
