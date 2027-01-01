/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialShortRank

/-! # From projective labels to the smooth marking -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "IF" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
open ComplexManifold.PotentialCurrent
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow

open scoped Matrix ComplexOrder

local notation "n" => Module.finrank ℂ E
local notation "κ" => Fin n

variable {S : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩


open CategoryTheory AlgebraicGeometry HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "gradeℂ" => (fun b : ℕ => MvPolynomial.homogeneousSubmodule (Fin (b + 1)) ℂ)
local notation "baseℂ" => (fun b : ℕ =>
  Proj.toSpecZero (gradeℂ b) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants b)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {M X : Scheme.{0}}


local notation "Sc" => C^∞⟮I, G; ℝ⟯


variable {Λ : Type*} [TopologicalSpace S] [MeasurableSpace S]
  [T2Space S] [CompactSpace S] [BorelSpace S]

open MeasureTheory.RegularMassChart

open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates

open private ratio_at_line from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlines
open private chart_injective drop_denominator from SpatialShortRank

omit [T2Space G] [CompactSpace G] [T2Space B] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ, F) ∞ B] in
/-- Projective frames supply the marking on the full resolution. The
isomorphism open is used only to recover the tangent rank. -/
theorem spatial_marked_map [IsIntegral M] (p : M ⟶ X) (base : X ⟶ Sℂ) (d a : ℕ)
    (j : M ⟶ Proj (gradeℂ d)) [IsClosedImmersion j]
    (i : X ⟶ Proj (gradeℂ a)) [IsClosedImmersion i]
    (pt : G → (Sℂ ⟶ M)) (Ω : TopologicalSpace.Opens G)
    (l : G → Projectivization ℂ (Fin (a + 1) → ℂ))
    (e : Projectivization ℂ (Fin (a + 1) → ℂ) → B) :
    SpatialMarkedMap (E := E) (F := F) p base d a j i pt Ω l e := by
  unfold SpatialMarkedMap
  intro m ε hj hi hr hin him iso line affine
  let q := p ≫ i
  let v : Fin (a + 1) → MvPolynomial (Fin (a + 1)) ℂ := MvPolynomial.X
  let hv : ∀ k, v k ∈ gradeℂ a 1 := MvPolynomial.isHomogeneous_X ℂ
  have baseQ (y : G) : pt y ≫ q ≫ baseℂ a = 𝟙 _ := by
    unfold q
    rw [Category.assoc,hi,hr]
  have coordinates (y : G) (k : Fin (a + 1)) :=
    ratio_at_line q pt y (baseQ y) (l y).rep (line y) k
  choose b hol mono same using affine
  have mark (k : Fin (a + 1)) (x : G) (h : q (m x) ∈ Proj.basicOpen (gradeℂ a) (v k)) :
      e (l x) = b k (schemeRatios q k (pt x)) := by
    rw [same k _ ((coordinates x k).1.mp h)]
    exact congrArg (b k) (funext fun r => ((coordinates x k).2 h r.val).symm)
  have sec := (native_disc_marking_pointcompatible d j E pt him).1
  have smooth : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ (e ∘ l) := by
    intro y
    obtain ⟨k,hk⟩ := (native_disc_proj_cover (gradeℂ a) v hv
      (native_disc_marking_pointgrading a).2.1).1 (q (m y))
    let U := Proj.basicOpen (gradeℂ a) (v k)
    let Z := fun t => schemeRatios q k (pt t)
    have hz : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, {r // r ≠ k} → ℂ) ∞ Z y := by
      apply contMDiffAt_pi_space.mpr
      intro r
      let u := Away.isLocalizationElem (𝒜 := gradeℂ a) (hv k) (hv r.val)
      apply sec.2 (q ⁻¹ᵁ U) _ hk (q.app U (Proj.awayToSection (gradeℂ a) (v k) u))
      filter_upwards with t ht
      change nativeDiscPatchEval (gradeℂ a) q m ε (v k) u t = _
      rw [nativeDiscPatchEval,dite_eq_left (show q (m t) ∈ U from ht)]
    refine ((hol k).contMDiffAt.comp y hz).congr_of_eventuallyEq ?_
    have hq : Continuous (fun t => q (m t)) := q.continuous.comp sec.1.1
    filter_upwards [hq.continuousAt.eventually (U.isOpen.eventually_mem hk)] with x hx
    exact mark k x hx
  refine ⟨fun k => ⟨b k,SchwarzPotential.contMDiff_real_of_complex (hol k),mark k⟩,smooth,?_⟩
  let r := fun x : Ω => pt x.val
  have hsub := retained_immersion (gradeℂ d) j MvPolynomial.X
    (MvPolynomial.isHomogeneous_X ℂ) m ε him Ω
  have hcomp := native_disc_marking_pointcompatible d j E r hsub
  have rank := composite_immersion d a p j i base hj hi r (hin.comp Subtype.val_injective)
    (fun x => hr x.val) hcomp iso
  intro x
  let c := chartAt E x
  obtain ⟨k,hk,inj⟩ := rank x
  let R := fun t j => nativeDiscPatchEval (gradeℂ a) q (fun z => m (c.symm z).val)
    (fun z => ε (c.symm z).val) (v k) (Away.isLocalizationElem (hv k) (hv j)) t
  have reg : ContDiffAt ℂ ∞ R (c x) := contDiffAt_pi.mpr hk.2.2
  have one : ∀ᶠ t in 𝓝 (c x), R t k = 1 := by
    filter_upwards [hk.1] with t ht
    have b₀ := coordinates (c.symm t).val k
    exact (b₀.2 ht k).trans (inv_mul_cancel₀ (b₀.1.mp ht))
  obtain ⟨hz,hz'⟩ := drop_denominator k R (c x) reg one inj
  have hs : ContMDiff I IF ∞ ((e ∘ l) ∘ (Subtype.val : Ω → G)) :=
    (SchwarzPotential.contMDiff_real_of_complex smooth).comp contMDiff_subtype_val
  refine chart_injective _ hs x (b k) (SchwarzPotential.contMDiff_real_of_complex (hol k))
    (mono k) _ hz hz' ?_
  filter_upwards [hk.1] with t ht
  exact (mark k (c.symm t).val ht).symm


end MMPCheck.Projective
end
