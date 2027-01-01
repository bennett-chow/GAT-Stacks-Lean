/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlocalorder
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdualgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFullgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatmove
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarPaths
import RicciFlow.Geometry.Flow.RicciFlow.NativeProperLipschitz
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmetric
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRestore
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlimit
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgaporder
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCompactTwist
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockJets
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointtransport
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcompatible
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurveforms
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointfull
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointreach
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse

/-! # Positivity on the original regular isomorphism open -/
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

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- Strict positivity on the entire smooth source over the isomorphism locus. -/
def nativeDiscPointIsoPositive {X Y : Scheme.{0}} (p : X ⟶ Y)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (m : V → X) (B : Form F V 2) : Prop :=
  ∀ y, (∃ D : Y.Opens, p (m y) ∈ D ∧ IsIso (p ∣_ D)) → PosAt B y

/-- Use only the source projective immersion, the target ambient potentials,
and the actual isomorphism near the point. The regular source may be noncompact. -/
def nativeDiscMarkingPointisopositiveContract : Prop :=
  ∀ {X Y : Scheme.{0}} [IsIntegral X] (d n : ℕ)
    (p : X ⟶ Y) (i : X ⟶ Proj (gradeℂ d)) [IsClosedImmersion i]
    (j : Y ⟶ Proj (gradeℂ n)) [IsClosedImmersion j] (s : Y ⟶ Sℂ),
    i ≫ baseℂ d = p ≫ s → j ≫ baseℂ n = s →
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
      (r : V → (Sℂ ⟶ X)),
      Function.Injective r → (∀ y, r y ≫ p ≫ s = 𝟙 _) → nativeDiscPointCompatible d i F r →
    ∀ (a : (Sℂ ⟶ Y) → Fin (n + 1)) (P : ∀ g, ({l // l ≠ a g} → ℂ) → ℝ),
      let w : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
      let hw : ∀ l, w l ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
      let m := fun y => r y (IsLocalRing.closedPoint ℂ)
      let ε := fun y => nativeDiscPointEvaluation (r y)
      let H := fun y z => P (r y ≫ p) fun l => nativeDiscPatchEval (gradeℂ n) (p ≫ j) m ε
        (w (a (r y ≫ p))) (Away.isLocalizationElem (hw (a (r y ≫ p))) (hw l)) z
      nativeDiscPointAtlas (gradeℂ n) s j w hw a P →
      ∀ B : Form F V 2, nativeDiscPointModel H B →
        nativeDiscPointIsoPositive p m B

open private curve_levi from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurveforms

/-- The projective differential detects every nonzero vector on the full
isomorphism locus, including points missed by the resolving comparison. -/
theorem native_disc_marking_pointisopositive : nativeDiscMarkingPointisopositiveContract := by
  intro X Y _ d n p i _ j _ s hi hj F _ _ _ V _ _ _ r hin hr hC a P w hw m ε H ha B hb y hy v hv
  have hd := native_disc_marking_pointgrading d
  have hn := native_disc_marking_pointgrading n
  have : IsProper (baseℂ d) := hd.2.2.2.2.1
  have : IsProper (p ≫ s) := by rw [← hi]; infer_instance
  have hp := (native_disc_marking_pointchartsplit (gradeℂ d) i MvPolynomial.X
    (MvPolynomial.isHomogeneous_X ℂ) hd.2.1 (p ≫ s) F r hin hr hC.2.1).2.2.2 y
  have hr' (z) : (r z ≫ p) ≫ s = 𝟙 _ := by rw [Category.assoc, hr]
  have hg := (native_disc_marking_pointatlas (gradeℂ n) p s j w hw a P ha r hr' hC.1).1
  obtain ⟨hmem, hP, hpos, _⟩ := (hg y).self_of_nhds
  let c := chartAt F y
  let b := a (r y ≫ p)
  let x := c y
  let R := fun z (l : {l // l ≠ b}) => nativeDiscPatchEval (gradeℂ n) (p ≫ j) m ε
    (w b) (Away.isLocalizationElem (hw b) (hw l)) z
  let Z := R ∘ c.symm
  have hx : x ∈ c.target := c.map_source (mem_chart_source F y)
  have he : c.symm x = y := c.left_inv (mem_chart_source F y)
  have hreg : nativeDiscRegularPatch (gradeℂ n) (p ≫ j) w hw (m ∘ c.symm)
      (fun t => ε (c.symm t)) x b := by
    apply (native_disc_marking_pointconstants n (p ≫ j) (p ≫ s) (by rw [Category.assoc, hj])
      (r ∘ c.symm) (fun t => hr _) x b).2.mp
    let U := Proj.basicOpen (gradeℂ n) (w b)
    let W := (p ≫ j) ⁻¹ᵁ U
    have hW : m (c.symm x) ∈ W := by rw [he]; exact hmem
    refine ⟨(hC.1.1.1.continuousAt.comp (c.continuousAt_symm hx)).eventually
      (W.isOpen.eventually_mem hW), contDiffAt_pi.mpr ?_⟩
    intro l
    let f := nativeDiscPatchEval (gradeℂ n) (p ≫ j) m ε (w b)
      (Away.isLocalizationElem (hw b) (hw l))
    have hs : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ f (c.symm x) := by
      apply hC.1.2 W _ hW ((p ≫ j).app U (Proj.awayToSection (gradeℂ n) (w b)
        (Away.isLocalizationElem (hw b) (hw l))))
      filter_upwards with z hz
      have h : (p ≫ j) (m z) ∈ Proj.basicOpen (gradeℂ n) (w b) := hz
      unfold f nativeDiscPatchEval
      rw [dite_eq_left h]
    exact contMDiffAt_iff_contDiffAt.mp (hs.comp x
      (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) hx))
  have : ∀ z, IsLocalHom (ε z) := fun z => Scheme.isLocalHom_stalkClosedPointTo' (r z)
  obtain ⟨U, hU, k, u, G, hG, hg⟩ := hp
  have hinj : Function.Injective (fderiv ℂ Z x) :=
    (native_disc_source_inverse (gradeℂ n) p j w hw hn.2.1 (m ∘ c.symm)
      (fun t => ε (c.symm t)) x b (hC.1.1.1.continuousAt.comp (c.continuousAt_symm hx))
      (by rw [Function.comp_apply, he]; exact hy) hreg U hU k u G hG hg).2
  have hZ : ContDiffAt ℂ 2 Z x :=
    contDiffAt_pi.mpr fun l => (hreg.2.2 l).of_le (by simp)
  have hEq : Z x = R y := congrArg R he
  have hP' : ContDiffAt ℝ 2 (P (r y ≫ p)) (Z x) := by rw [hEq]; exact hP.of_le (by simp)
  rw [(hb.2 y).2, ← curve_levi]
  change 0 < nativeDiscLevi (P (r y ≫ p) ∘ Z) x (v : F)
  rw [(native_disc_pullback Z _ x hZ hP').2 (v : F), hEq]
  exact hpos _ (fun hz => hv (hinj (hz.trans (_root_.map_zero _).symm)))

end DifferentialGeometry.PDE.RicciFlow
end
