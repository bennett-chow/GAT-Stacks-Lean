/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import LocalIncomingInputs
import IncomingPhysicalTrace
import CrossingProducts
import ScalarFrames

/-! # The local algebraic inputs and the original scalar flow

Read the discrepancies at the actual exceptional components. Construct the
single measure before using the scalar equation on each time slice, then
apply the fixed-segment theorem to the same metric and labels.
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

open private closed_equations from LocalKlt

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
-- Preserve the dependent chart, frame and label witnesses throughout both applications.
/-- The positive-dimensional noncurve application with local orders,
frame curvature and an explicit scalar equation on the given metric. -/
theorem _root_.MMPCheck.incoming_local :
    LocalIncoming.{uChart, uCover, uFrame} := by
  unfold LocalIncoming
  intro d r t 𝒢 ℬ 𝒞 M X X' _ _ _
    p₀ π i _ j _ i' _ s' ht hi hj p'
  let := ordinaryTopology (p' ≫ s')
  let := ordinaryTopology (π ≫ s')
  let := ordinaryTopology s'
  let Xc := ptsℂ (π ≫ s')
  obtain ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, H⟩ :=
    incoming_physical_trace.{uChart, uCover, uFrame} d r t p₀ π i j i' s' ht hi hj
  refine ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, ?_⟩
  intro pts m δ Ω E _ _ _ _ n hn hd sm ho prod z₀
  have hc := incident_equations p₀ prod
  have : IsProper (baseℂ d) := (native_disc_marking_pointgrading d).2.2.2.2.1
  have : IsProper (π ≫ s') := by rw [← hi]; infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace (π ≫ s')
  obtain ⟨D₀, hz, H⟩ := H n hn hd sm ho hc
  refine ⟨D₀, hz, ?_⟩
  intro hnX
  obtain ⟨e, he, hu, H⟩ := H hnX
  refine ⟨e, he, hu, ?_⟩
  let : Algebra ℂ X.functionField := modelScalars (π ≫ s')
  obtain ⟨hstar, H⟩ := H
  refine ⟨hstar, ?_⟩
  intro α klt vol₀ hv
  have sm' : AlgebraicGeometry.Smooth (p₀ ≫ π ≫ s') := by
    rw [← Category.assoc]
    exact sm
  have res := (smooth_resolution_iff p₀ (p₀ ≫ π ≫ s') (π ≫ s') rfl ho n hd).mp hc
  obtain ⟨Q₀, b, orders⟩ := klt
  let := exceptionalFintype p₀
  have real := (local_klt p₀ (π ≫ s') z₀ (n + 2) (Module.finrank ℂ E) res
    (fun i => (hz i).1) hnX e he Q₀ b α).mp orders
  obtain ⟨Q, hQ, KX, KM, hK, hM', hα, hcart, H⟩ := H α ⟨Q₀, b, real⟩ vol₀ hv
  refine ⟨Q, hQ, KX, KM, hK, hM', hα, hcart, ?_⟩
  intro hπ hy
  obtain ⟨G₀, hG, e₁, e₂, e₃, reg, reg', cY, hY, f, hf, hl, f', hf', hl', H⟩ := H hπ hy
  refine ⟨G₀, hG, e₁, e₂, e₃, reg, reg', cY, hY, f, hf, hl, f', hf', hl', ?_⟩
  intro ι η A B₀ V
  obtain ⟨op, cV, hV, comp, jets, sc, tv, cv, iV, lab, fw, cc, cy', hΩ, hm, hp, H⟩ := H A B₀
  refine ⟨op, cV, hV, comp, jets, sc, tv, cv, iV, lab, fw, cc, cy', hΩ, hm, hp, ?_⟩
  intro inc projV
  obtain ⟨AV, BV, ha, hb, ua, ub, hg, H⟩ := H
  refine ⟨AV, BV, ha, hb, ua, ub, hg, ?_⟩
  intro Z
  obtain ⟨oz, cz, hz', sz, tz, compat, ag, BZ, model, unique, kZ, hk, H⟩ := H
  refine ⟨oz, cz, hz', sz, tz, compat, ag, BZ, model, unique, kZ, hk, ?_⟩
  intro ℓ hℓ vK hlK
  have := LocallyOfFiniteType.jacobsonSpace (π ≫ s')
  obtain ⟨eqs, P, hP, hdisc, hcoeff, H⟩ := H ℓ hℓ (closed_equations vK hlK)
  refine ⟨eqs, P, hP, hdisc, hcoeff, ?_⟩
  intro κ U d₀ cover hd₀ hord B h hs
  let : MeasurableSpace V := borel V
  intro S volume C hC
  obtain ⟨hw, ex, coords, K⟩ := H U d₀ cover hd₀ hord B h hs C hC
  let L : OriginalFrames f E κ (fun _ => rfl) :=
    ⟨Q, KX, hK, ℓ, hℓ, U, d₀, cover, hd₀, hord, h, hs, C, hC⟩
  have dim : Order.krullDim X = ↑(Module.finrank ℂ E) := by rw [hn]; simpa using hd
  obtain ⟨_, _, applyS⟩ := LocalFrame.scalar_frames (π ≫ s') hnX i hi f hf hl
    dim inc hg (fun v => v.property) B L
  refine ⟨hw, ex, coords, ?_⟩
  intro N₀
  constructor
  · obtain ⟨ν, hν, uniq⟩ := ex
    exact ⟨ν, (applyS ν).1.mpr hν, fun μ hμ => uniq μ ((applyS μ).1.mp hμ)⟩
  intro ν law
  have hv : volume C ν := (applyS ν).1.mp law
  obtain ⟨sl, mono⟩ := (applyS ν).2 hv
  refine ⟨hv, sl, ?_⟩
  intro T τ hτ A' χ' D eA eB slope φ₀ g u₀ joint bound metric speed usc bd tests
  have sol : AmbientSolution (fun y => (f y).rep) inc T A' χ' ν φ₀ g u₀ :=
    ⟨joint, bound, metric, fun t ht =>
      (mono (g t) (fun v => deriv (fun a => φ₀ a v) t)).1 (speed t ht), usc, bd, tests⟩
  exact ⟨sol, (K ν law T τ hτ A' χ' eA eB ((sl χ').mp slope) φ₀ g u₀ sol).2.2⟩

end DifferentialGeometry.PDE.RicciFlow
end
