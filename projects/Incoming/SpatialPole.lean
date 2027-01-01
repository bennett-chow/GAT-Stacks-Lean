/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialSupplyInputs

/-! # Scaling a proper comparison pole on the same resolution -/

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


local notation "Sc" => C^∞⟮I, G; ℝ⟯


variable {Λ : Type*} [TopologicalSpace S] [MeasurableSpace S]
  [CompactSpace S]

open MeasureTheory.RegularMassChart
open DifferentialGeometry.DifferentialForm (pullback)

omit [T2Space G] in
/-- Restrict a compact upper bound on the class at half the horizon,
then divide the same comparison pole by the positive constant. -/
theorem spatial_pole (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (h : SmoothRiemannianMetric I G) (P Y : Form E G 2) (A χ : Form E Ω 2) (b : ℝ) :
    SpatialPole Ω h P Y A χ b := by
  unfold SpatialPole
  intro β kh hb poles closed agree
  have ht : b / 2 ∈ Ioo (0 : ℝ) b := ⟨by linarith, by linarith⟩
  obtain ⟨ℓ, hk, hn, low⟩ := poles _ ht
  let B := P + (b / 2) • Y
  obtain ⟨c, hc, up⟩ :=
    (native_disc_class_bounds h isCompact_univ kh).2.2.2 B B (closed _ ht) (closed _ ht)
  have major : ∀ x, SemiposAt (c • canonicalFundamentalForm h - B) x := by
    simpa using (up 1 one_pos 0 (by simp)).1 0 (by simp) |>.1
  refine ⟨c⁻¹ • ℓ, fun x => mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hc).le (hn x), ?_, ?_⟩
  · intro z
    change IsCompact {x | z ≤ c⁻¹ * ℓ x}
    simp_rw [le_inv_mul_iff₀ hc]
    exact hk _
  intro x v
  have lift : β x ![v,J x v] = canonicalFundamentalForm h x.val ![v,J x.val v] := by
    dsimp only [β]
    simp only [DifferentialForm.pullback_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
      mfderiv_subtype_val_apply]
    rw [HolomorphicPullbackHarmonic.canonicalJ_restrictOpen]
    rfl
  have top := major x.val v
  erw [form_sub_apply _ _ x.val v (J x.val v), form_smul_apply _ _ x.val v (J x.val v),
    ← lift, show B = P + (b / 2) • Y from rfl, agree _ ht x v, form_add_apply,
    form_smul_apply] at top
  have bot := low x v
  dsimp only at bot
  rw [form_add_apply]
  erw [manifoldDdc_smul J c⁻¹ ℓ.contMDiff (c⁻¹ • ℓ).contMDiff]
  rw [form_smul_apply, ← div_eq_inv_mul, ← neg_le_iff_add_nonneg', le_div_iff₀ hc]
  linarith only [top, bot]


end MMPCheck.Projective
end
