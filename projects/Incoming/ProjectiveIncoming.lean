/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import ProjectiveIncomingInputs
import LocalIncoming
import SharpRows
import PatchRestriction
import FiniteRatio

/-! # Projective application of the incoming heat identity

Take the chart data at every point, including singular centers.
Transport the given scalar flow using only the original metric on
the regular locus. The distance is evaluated on all the target labels.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open AlgebraicGeometry.ProjectiveComplexPoints MMPCheck.Projective
namespace DifferentialGeometry.PDE.RicciFlow

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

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

universe uChart uCover uFrame

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

open MMPCheck AlgebraicGeometry.AffineComplexCoordinates

set_option maxRecDepth 4096 in
set_option maxHeartbeats 13000000 in
-- Keep the charts, row measures and terminal labels from the same application.
/-- Recover the incoming heat distance and the marked limits from the local
projective and scalar hypotheses, with no target discrepancy assumption. -/
theorem _root_.MMPCheck.incoming_projective :
    ProjectiveIncoming.{uChart, uCover, uFrame} := by
  unfold ProjectiveIncoming
  intro d r t 𝒢 ℬ 𝒞 M X X' _ _ _
    p₀ π i _ j _ i' _ s' ht hi hj p'
  let := ordinaryTopology (p' ≫ s')
  let := ordinaryTopology (π ≫ s')
  let := ordinaryTopology s'
  let Xc := ptsℂ (π ≫ s')
  obtain ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, H⟩ :=
    incoming_local.{uChart, uCover, uFrame} d r t p₀ π i j i' s' ht hi hj
  refine ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, ?_⟩
  intro pts m δ Ω E _ _ _ _ n hn hd sm ho prod z₀
  obtain ⟨D₀, hz, H⟩ := H n hn hd sm ho prod
  refine ⟨D₀, hz, ?_⟩
  intro hnX
  obtain ⟨e, he, hu, H⟩ := H hnX
  refine ⟨e, he, hu, ?_⟩
  let : Algebra ℂ X.functionField := modelScalars (π ≫ s')
  obtain ⟨hstar, H⟩ := H
  refine ⟨hstar, ?_⟩
  intro α klt vol₀ hv
  obtain ⟨Q, hQ, KX, KM, hK, hM', hα, hcart, H⟩ := H α klt vol₀ hv
  refine ⟨Q, hQ, KX, KM, hK, hM', hα, hcart, ?_⟩
  intro hπ hy
  obtain ⟨G₀, hG, e₁, e₂, e₃, reg, reg', cY, hY, f, hf, hl, f', hf', hl', H⟩ := H hπ hy
  refine ⟨G₀, hG, e₁, e₂, e₃, reg, reg', cY, hY, f, hf, hl, f', hf', hl', ?_⟩
  intro ι η U₁ P₁ U₂ P₂ h₁ h₂
  have finite := FiniteRatioInput.finite_tests Xc ι f hf
  obtain ⟨A, da, pa⟩ := (finite.1 U₁ P₁).mp h₁
  obtain ⟨B₀, db, pb⟩ :=
    ((FiniteRatioInput.finite_tests _ η f' hf').1 U₂ P₂).mp h₂
  refine ⟨A, B₀, da, pa, db, pb, ?_⟩
  intro V
  obtain ⟨op, cV, hV, comp, jets, sc, tv, cv, iV, lab, fw, cc, cy', hΩ, hm, hp, H⟩ := H A B₀
  refine ⟨op, cV, hV, comp, jets, sc, tv, cv, iV, lab, fw, cc, cy', hΩ, hm, hp, ?_⟩
  intro inc projV
  obtain ⟨AV, BV, ha, hb, ua, ub, hg, H⟩ := H
  refine ⟨AV, BV, ha, hb, ua, ub, hg, ?_⟩
  intro Z
  obtain ⟨oz, cz, hz', sz, tz, compat, ag, BZ, model, unique, kZ, hk, H⟩ := H
  refine ⟨oz, cz, hz', sz, tz, compat, ag, BZ, model, unique, kZ, hk, ?_⟩
  intro ℓ hℓ vK hlK
  obtain ⟨eqs, P, hP, hdisc, hcoeff, H⟩ := H ℓ hℓ hlK
  refine ⟨eqs, P, hP, hdisc, hcoeff, ?_⟩
  intro κ U d₀ cover hd₀ hord B h hs
  let : MeasurableSpace V := borel V
  intro S volume C hC
  have smooth (j) (y : Xc) (hy : y.val (IsLocalRing.closedPoint ℂ) ∈ U j) :
      AmbientSmoothGerm (fun t => (f t).rep) y (fun t => cartierNormValue (h t) (d₀ j)) := by
    obtain ⟨a, h₀, lift⟩ := hs j y hy
    exact ((finite.2 y a h₀).2 _).mpr lift
  obtain ⟨hw, ex, coords, existsLaw, K⟩ := H U d₀ cover hd₀ hord B h smooth C hC
  refine ⟨hw, ex, coords, existsLaw, ?_⟩
  intro ν law
  obtain ⟨meas, slope, K⟩ := K ν law
  refine ⟨meas, slope, ?_⟩
  intro T τ hτ A' χ' D eA eB curv φ₀ g u₀ joint bound metric speed usc bd tests
  let : SecondCountableTopology V := ChartedSpace.secondCountable_of_sigmaCompact E V
  obtain ⟨q, basis, deg, weak⟩ := tests
  obtain ⟨_, _, _, _, ea⟩ :=
    (class_primitive (Subtype.val : Xc → _) f hf (Subtype.val ∘ inc) AV A').mp eA
  have emb : Topology.IsOpenEmbedding inc := op.isOpenEmbedding_subtypeVal
  have trace := patch_restriction (E := E) (fun y => (f y).rep) inc
    (ratio_patches_of_embedding f hf) (fun y => (f y).rep_nonzero) emb hg basis deg
    (hτ.1.trans hτ.2) g A' χ' φ₀ u₀ usc bd (isClosedReal11_of_ddc_shift ha.1 ea) metric weak
  obtain ⟨L, hL⟩ := bd
  obtain ⟨sol, a, b, h', corr, wt, vm, sl, sol', regMeas, regSol, cq, tq, labq,
    H₁, eh, conn, W, nw, ew, dw, O, eo, den, pre, k, main, measured, rest⟩ :=
    K T τ hτ A' χ' eA eB curv φ₀ g (u₀ ∘ inc) joint bound metric speed
      (usc.comp emb.continuous) ⟨L, fun x => hL (inc x)⟩ ⟨q, basis, deg, trace⟩
  refine ⟨sol, a, b, h', corr, wt, vm, sl, sol', regMeas, regSol, cq, tq, labq,
    H₁, eh, conn, W, nw, ew, dw, O, eo, den, pre, k, main, ?_, rest⟩
  let : LocallyCompactSpace O := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  let : PseudoMetricSpace O := k.toPseudoMetricSpace
  obtain ⟨flow, source, prescribed, ρ, dist, common, marked, every⟩ := measured
  obtain ⟨sharp, allRows⟩ := common_sharp (F := E) common
  exact ⟨flow, source, prescribed, ρ, dist, common, sharp, allRows, marked, every⟩

end DifferentialGeometry.PDE.RicciFlow
end
