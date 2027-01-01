/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurveforms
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

/-! # The compact curve metric from the affine scalar equation -/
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

/-- The scalar equation and the curvature of its fixed adapted measure.
D is expressed in centered coordinates. The absolute real Jacobian
expresses the same density throughout each chart. -/
def nativeDiscPointCurveScalar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] (T : ℝ) (H K : Y → Y → ℝ) (χ : Form F Y 2)
    (Φ : ℝ → Y → ℝ) (D : Y → ℝ) : Prop :=
  nativeDiscPointLeviFlow (F := F) T H K Φ D ∧
    ∀ (x : Y) (v w : TangentSpace 𝓘(ℝ, F) x),
      let L := fun z =>
        let y := (extChartAt 𝓘(ℝ, F) x).symm z
        Real.log (|(tangentCoordChange 𝓘(ℝ, F) x y y : F →L[ℝ] F).det| * D y)
      χ x ![v, w] = 2 * modelDdc L (extChartAt 𝓘(ℝ, F) x x) v w

/-- Recover the physical curve metric and all chart speeds from one density.
The affine equation fixes the metric on the entire proper interval. -/
def nativeDiscMarkingPointcurvescalarContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y],
    Module.finrank ℂ F = 1 → ∀ (T t₀ : ℝ), t₀ ∈ Ioo 0 T →
    ∀ (H K : Y → Y → ℝ) (A B : Form F Y 2),
    nativeDiscPointModel H A → nativeDiscPointModel K B →
    let χ := T⁻¹ • (B - A)
    ∀ (Φ : ℝ → Y → ℝ) (D : Y → ℝ), nativeDiscPointCurveScalar T H K χ Φ D →
      ∃ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y) (φ : ℝ → C^∞⟮𝓘(ℝ, F), Y; ℝ⟯),
        (∀ t ∈ Ioo 0 T, ⇑(φ t) = Φ t) ∧
        (∀ t ∈ Ioo 0 T, ∀ x : Y, ∀ v w : TangentSpace 𝓘(ℝ, F) x,
          (g t).inner x v w = localDdc (fun y =>
            (1 - t / T) * H x y + t / T * K x y + Φ t y) x v (J x w)) ∧
        nativeDiscPointPotential g A χ A B φ T

open private levi_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointleviflow
open private frozen_form frozen_form_mul from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFrozenPotential

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]

local notation "II" => 𝓘(ℝ, F)
local notation "Sc" => C^∞⟮II, Y; ℝ⟯

private lemma curve_log_ratio (g : SmoothRiemannianMetric II Y) (D : Y → ℝ)
    (hd : ∀ x, 0 < D x) (x : Y) (z : F) (hz : z ∈ (extChartAt II x).target) :
    let y := (extChartAt II x).symm z
    Real.log (chartDensity g y y / D y) =
      logDensityE g x z - Real.log (|(tangentCoordChange II x y y : F →L[ℝ] F).det| * D y) := by
  intro y
  have hy : y ∈ (chartAt F x).source := by
    simpa only [extChartAt_source] using (extChartAt II x).map_target hz
  have hx : y ∈ (trivializationAt F (TangentSpace II) x).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  have hyy : y ∈ (trivializationAt F (TangentSpace II) y).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using mem_chart_source F y
  have hj := chartDensity_pullback_eq_abs_det_jacobian g y x hyy hx
  have hJ : |(tangentCoordChange II x y y : F →L[ℝ] F).det| ≠ 0 := by
    intro e
    rw [e, zero_mul] at hj
    exact (chartDensity_pos g x hx).ne' hj
  have hq := (chartDensity_pos g y hyy).ne'
  change _ = Real.log (chartDensity g x y) - _
  rw [hj, Real.log_div hq (hd y).ne', Real.log_mul hJ hq, Real.log_mul hJ (hd y).ne']
  abel

private lemma curve_endpoints (A B : Form F Y 2) {T : ℝ} (ht : 0 < T) :
    (∃ a : Sc, A + manifoldDdc J a a.contMDiff = A) ∧
    ∃ c : Sc, A + T • (T⁻¹ • (B - A)) + manifoldDdc J c c.contMDiff = B := by
  have h0 : frozen_form (0 : Sc) = 0 := by
    simpa only [zero_smul] using frozen_form_mul (0 : Sc) 0
  refine ⟨⟨0, ?_⟩, 0, ?_⟩
  · change A + frozen_form (0 : Sc) = A
    rw [h0, add_zero]
  change A + T • (T⁻¹ • (B - A)) + frozen_form (0 : Sc) = B
  rw [h0, add_zero, smul_inv_smul₀ ht.ne', add_sub_cancel]

/-- The recovered scalar path gives one evolving metric, independent of
the chart used for the adapted volume or for the Hessian test. -/
theorem native_disc_marking_pointcurvescalar : nativeDiscMarkingPointcurvescalarContract := by
  intro E _ _ _ V _ _ _ hE T t₀ ht H K A B ha hb χ Φ D h
  obtain ⟨hd, _, hs⟩ := native_disc_marking_pointleviflow T t₀ ht H K A B ha hb Φ D h.1
  obtain ⟨g, φ, ν, hf, hp, hv, _⟩ := native_disc_marking_pointscalar T t₀ ht A χ Φ D hd hs
  refine ⟨g, φ, hf, ?_, ?_⟩
  · intro t hₜ x v w
    obtain ⟨hk, he⟩ := hp.2.2.2 t hₜ
    have hz := congrArg (fun C : Form E V 2 => C x ![v, J x w]) he
    rw [canonicalFundamentalForm_apply _ hk.1, hk.1] at hz
    refine hz.trans ?_
    rw [levi_pair T t H K A B ha hb (Φ t) (by rw [← hf t hₜ]; exact (φ t).contMDiff)]
    change A x ![v, J x w] + t * χ x ![v, J x w] +
      manifoldDdc J (φ t) (φ t).contMDiff x ![v, J x w] = _
    rw [manifoldDdc_eq_localDdc, hf t hₜ]
  obtain ⟨ha', hb'⟩ := curve_endpoints A B (ht.1.trans ht.2)
  let L := fun (x : V) (z : E) =>
    let y := (extChartAt 𝓘(ℝ, E) x).symm z
    Real.log (|(tangentCoordChange 𝓘(ℝ, E) x y y : E →L[ℝ] E).det| * D y)
  refine ⟨ha', hb', hp.1, hp.2.2.2, L, h.2, ?_⟩
  intro t hₜ x z hz
  let y := (extChartAt 𝓘(ℝ, E) x).symm z
  have hder := hp.2.1 t hₜ y
  rw [hv t hₜ y, hE, Nat.factorial_one, Nat.cast_one, one_mul] at hder
  have he : Real.log (chartDensity (g t) y y / D y) = logDensityE (g t) x z - L x z :=
    curve_log_ratio (g t) D hd x z hz
  rwa [he] at hder

end DifferentialGeometry.PDE.RicciFlow
end
