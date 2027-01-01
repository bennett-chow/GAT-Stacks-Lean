/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialProjectiveInputs
import OriginalDiscClockPoleSources

/-! # Strict lower bound on the restricted model -/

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

open DifferentialGeometry.DifferentialForm (pullback)
local notation "Met" => SmoothRiemannianMetric I G
local notation "Op" => TopologicalSpace.Opens G

omit [CompactSpace G] in
/-- An auxiliary affine interval converts the nonnegative chart
transfer to a strict margin. Its endpoint is the given semipositive
form and its midpoint retains half the metric lower bound. -/
theorem spatial_restricted_weight (Ω : Op) (h : Met) (D : Form E G 2) :
    SpatialRestrictedWeight Ω h D := by
  intro hh hD hn q l d hd he lev neg R charts
  let B := pullback (Subtype.val : Ω → G) contMDiff_subtype_val (canonicalFundamentalForm h)
  have eq (H : Form E G 2) (x : Ω) (v : E) :
      pullback (Subtype.val : Ω → G) contMDiff_subtype_val H x ![v,J x v] =
        H x.val ![v,J x.val v] := by
    simp only [DifferentialForm.pullback_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
      mfderiv_subtype_val_apply]
    erw [HolomorphicPullbackHarmonic.canonicalJ_restrictOpen]
    rfl
  have met (x : Ω) (v : E) : B x ![v,J x v] = h.inner x.val v v := by
    dsimp only [B]
    erw [eq, canonicalFundamentalForm_apply h hh.1, hh.1]
  let A := R - d • B
  let χ := (d / 2) • B
  have endpt (x : Ω) (v : E) : 0 ≤ A x ![v,J x v] + 2 * χ x ![v,J x v] := by
    dsimp only [A, χ, R]
    erw [form_sub_apply, form_smul_apply, form_smul_apply, eq]
    linarith only [hD x.val v]
  have start := native_disc_restricted_pole Ω A hn χ 2 q l he lev neg endpt
  have aux := fun hp => start hp 1 (by constructor <;> norm_num)
  suffices ∃ P : C^∞⟮I, Ω; ℝ⟯, (∀ x, P x = (1 - (1 : ℝ) / 2) * l x) ∧
      (∀ z : ℝ, IsCompact {x | z ≤ P x}) ∧ (∀ x, P x ≤ 0) ∧
      ∀ x, ∀ u : TangentSpace I x, let e := ![u, J x u]
        0 ≤ A x e + 1 * χ x e + manifoldDdc J P P.contMDiff x e by
    obtain ⟨P, _, hlev, hneg, hlow⟩ := this
    refine ⟨P, d / 2, half_pos hd, hneg, hlev, ?_⟩
    intro x v
    have lo := hlow x v
    dsimp only [A, χ, R] at lo
    erw [form_sub_apply, form_smul_apply, form_smul_apply, eq, met, manifoldDdc_eq_localDdc] at lo
    linarith only [lo]
  apply aux
  intro x
  obtain ⟨c, z, hc, hz, hx, hs, hu⟩ := charts x
  refine ⟨c, z, hc, hz, hx, hs, ?_⟩
  intro w u
  have ht := hu w
  have hm := (native_disc_restricted_frames h Ω hn c hc).2.2.1 hz
  rw [← hm] at ht
  change d * h.inner ((c.subtypeRestr hn).symm z).val u u ≤
    R ((c.subtypeRestr hn).symm z) ![u,J ((c.subtypeRestr hn).symm z) u] +
      nativeDiscLevi (l ∘ c.symm) z w at ht
  dsimp only [A]
  erw [form_sub_apply, form_smul_apply, met]
  linarith only [ht]


end MMPCheck.Projective
end
