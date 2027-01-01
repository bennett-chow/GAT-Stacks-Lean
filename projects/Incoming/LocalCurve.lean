/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu curve application.
-/
import LocalCurveInputs
import CurveScalar

/-! # The curve application with the original pointwise scalar equation -/

noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open AlgebraicGeometry.ProjectiveComplexPoints MMPCheck.Projective
namespace DifferentialGeometry.PDE.RicciFlow

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

universe uChart uCover uTarget

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

open MMPCheck _root_.Metric _root_.GromovHausdorff
open AlgebraicGeometry.AffineComplexCoordinates

set_option maxHeartbeats 3600000 in
-- Keep the underlying labels and chart data of the original curve theorem.
/-- Transfer the given solution to the canonical segment and recover
the labelled heat limits on the original manifold. -/
theorem _root_.MMPCheck.Projective.local_curve : LocalCurve.{uChart, uCover, uTarget} := by
  unfold LocalCurve
  intro n t X X' _ _ π j _ i' _ s' ht hj hd hn hb hn'
  obtain ⟨hi, hreg, H⟩ := incoming_labelled_curve.{uChart, uCover, uTarget} π j i' s'
    ht hj hd hn hb hn'
  refine ⟨hi, hreg, ?_⟩
  intro Y N
  let := ordinaryTopology (π ≫ s')
  let := ordinaryTopology s'
  intro q m
  obtain ⟨cy, ty, zy, cn, tn, zn, e, he, f, hf, hl, f', hf', hl', H⟩ := H
  refine ⟨cy, ty, zy, cn, tn, zn, e, he, f, hf, hl, f', hf', hl', ?_⟩
  intro F _ _ _ hF
  obtain ⟨cY, hm, hc, H⟩ := H F hF
  refine ⟨cY, hm, hc, ?_⟩
  intro Z _ _ _ p hbij hgerm
  obtain ⟨a, ha, hdif, cz, tz, chz, H⟩ := H p hbij hgerm
  refine ⟨a, ha, hdif, cz, tz, chz, ?_⟩
  intro ι η A B
  obtain ⟨B₀, B₁, h₀, h₁, u₀, u₁, H⟩ := H A B
  refine ⟨B₀, B₁, h₀, h₁, u₀, u₁, ?_⟩
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  intro T hT A' χ' D hA hB E P φ g hφ hg data
  obtain ⟨ex, recover⟩ := CurveInput.curve_scalar F Z T hT E χ' P φ g hφ data
  have hs : D.mkQ (T⁻¹ • (B₁ - B₀)) = D.mkQ χ' := by
    rw [map_smul, map_sub, hB, hA, add_sub_cancel_left, inv_smul_smul₀ hT.ne']
  obtain ⟨_, a₀, _, _, ea⟩ := (class_primitive id f hf p B₀ A').mp hA
  obtain ⟨_, b₀, _, _, eb⟩ := (class_primitive id f hf p _ χ').mp hs
  have applyG (ν : Measure Z) (hν : ∀ v, HasVolumeGerm ν E v (Real.exp ∘ P v)) :=
    CurveInput.curve_gauge E a₀ b₀ ν φ g ea eb (recover ν hν).1 hφ hg (recover ν hν).2
  refine ⟨ex, fun ν hν => ⟨(recover ν hν).1, a₀, b₀, applyG ν hν⟩, ?_⟩
  obtain ⟨ν, hν, _⟩ := ex
  exact H T hT _ E _ g (applyG ν hν).1 (applyG ν hν).2

end DifferentialGeometry.PDE.RicciFlow
end
