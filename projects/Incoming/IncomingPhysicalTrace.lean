/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import AffineIncomingInputs
import IncomingFixedKltTrace
import PhysicalVolume

/-! # The original volume, affine scalar and incoming marked limit

Use the original frame norm first. Keep the fixed-segment result available
for every metric on the same Cartier multiple, then apply it to the norm
of the corrected segment. Only the potentials and the adapted density
change, with the correction displayed explicitly.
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

private theorem fiber_coordinates {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (b : ℂ ≃ₗ[ℂ] Z) (ξ : Z) (h : ξ ≠ 0) : ∃! e : ℂ ≃ₗ[ℂ] Z, e 1 = ξ := by
  have hx : b.symm ξ ≠ 0 := by simpa using b.symm.injective.ne h
  let e : ℂ ≃ₗ[ℂ] Z :=
    { toFun := fun a => a • ξ
      map_add' := fun a d => add_smul a d ξ
      map_smul' := fun a d => mul_smul a d ξ
      invFun := fun w => b.symm w / b.symm ξ
      left_inv := fun a => by
        change b.symm (a • ξ) / b.symm ξ = a
        rw [map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hx]
      right_inv := fun w => by
        change (b.symm w / b.symm ξ) • ξ = w
        apply b.symm.injective
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx] }
  refine ⟨e, one_smul ℂ ξ, ?_⟩
  intro f hf
  apply LinearEquiv.ext
  intro a
  change f a = a • ξ
  rw [← hf, ← map_smul, smul_eq_mul, mul_one]

-- The consumer retains the full nested atlas and terminal open.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
-- Two applications with dependent choices of frame norm and the same resolution.
/-- Apply the normalized incoming theorem to a general affine scalar.
Both the original and corrected Borel identities are conclusions. -/
theorem _root_.MMPCheck.incoming_physical_trace :
    PhysicalIncoming.{uChart, uCover, uFrame} := by
  unfold PhysicalIncoming
  intro d r t 𝒢 ℬ 𝒞 M X X' _ _ _
    p₀ π i _ j _ i' _ s' ht hi hj p'
  let := ordinaryTopology (p' ≫ s')
  let := ordinaryTopology (π ≫ s')
  let := ordinaryTopology s'
  let Xc := ptsℂ (π ≫ s')
  obtain ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, H⟩ :=
    incoming_fixed_klt_trace.{uChart, uCover, uFrame} d r t p₀ π i j i' s' ht hi hj
  refine ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, ?_⟩
  intro pts m δ Ω E _ _ _ _ n hn hd sm ho hc z₀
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
  obtain ⟨Q, hQ, KX, KM, hK, hM', hα, hcart, H⟩ := H α klt vol₀ hv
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
  obtain ⟨eqs, P, hP, hdisc, hcoeff, H⟩ := H ℓ hℓ hlK
  refine ⟨eqs, P, hP, hdisc, hcoeff, ?_⟩
  intro κ U d₀ cover hd₀ hord B h hs
  let : MeasurableSpace V := borel V
  intro S volume C hC
  have K := H U d₀ cover hd₀ hord B
  obtain ⟨hw, ex, K₁⟩ := K h hs C hC
  let L : OriginalFrames f E κ (fun _ => rfl) :=
    ⟨Q, KX, hK, ℓ, hℓ, U, d₀, cover, hd₀, hord, h, hs, C, hC⟩
  have dim : Order.krullDim X = ↑(Module.finrank ℂ E) := by rw [hn]; simpa using hd
  obtain ⟨coords, identify⟩ := LocalFrame.physical_volume (π ≫ s') hnX i hi f hf hl
    dim inc hg (fun v => v.property) B L
  refine ⟨hw, ex, fun v => ⟨coords v, ?_⟩, ?_⟩
  · intro ξ hξ
    obtain ⟨j, hj⟩ := cover ((inc v).val (IsLocalRing.closedPoint ℂ))
    obtain ⟨b, _⟩ := cartier_norm_basis hnX vK (inc v).val (d₀ j)
      ⟨hd₀ j, U j, hj, hord j⟩
    exact fiber_coordinates b ξ hξ.1
  intro ν law T τ hτ A' χ' D eA eB slope φ₀ g u₀ sol
  have hν := (identify ν g (fun t x => φ₀ t x) hτ sol.1 (sol.2.2.2.1 τ hτ)).mp law
  refine ⟨hν, ((K₁ ν hν).1 χ').mpr slope, ?_⟩
  have hpos := (norm_atlas_data (π ≫ s') f hnX vK U d₀ hd₀ hord h hs).2
  obtain ⟨a, b, h', hgauge, hs', hμ, hsl, applySol⟩ :=
    affine_to_fixed f hf inc hg comp.1.1.1 h U d₀ (fun j q hq => (hpos j q hq).1)
      hs hℓ hν AV BV A' χ' (hτ.1.trans hτ.2) ha.1 eA eB slope
  have sol' := applySol φ₀ g u₀ sol
  refine ⟨a, b, h', hgauge, hs', hμ, hsl, sol', ?_⟩
  exact ((K h' hs' C hC).2.2 _ hμ).2 T τ hτ hsl _ g _ sol'

end DifferentialGeometry.PDE.RicciFlow
end
