/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialGeometricInputs

/-! # Transport one strict pole through the interior classes -/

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

omit [T2Space G] [CompactSpace G] in
theorem spatial_pole_family (Ω : TopologicalSpace.Opens G) (h : SmoothRiemannianMetric I G)
    (P Y : Form E G 2) (b : ℝ) : SpatialPoleFamily Ω h P Y b := by
  rintro classes ⟨ℓ,c,hc,neg,comp,lower⟩ t ht
  let r := fun a : ℝ => (t - a * (b / 2)) / (1 - a)
  have near : ∀ᶠ a in 𝓝 (0 : ℝ), r a ∈ Ioo 0 b := by
    have cont : ContinuousAt r 0 := by unfold r; fun_prop (disch := norm_num)
    exact cont.eventually (isOpen_Ioo.eventually_mem (by simpa [r] using ht))
  have pos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,ha',hr⟩ := (pos.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)).and
      (eventually_nhdsWithin_of_eventually_nhds near)) : ∀ᶠ a in 𝓝[>] (0 : ℝ),
        0 < a ∧ a < 1 ∧ r a ∈ Ioo 0 b).exists
  have eq : (1 - a) * r a = t - a * (b / 2) := by
    unfold r
    exact mul_div_cancel₀ _ (sub_pos.mpr ha').ne'
  refine ⟨a • ℓ, a * c, mul_pos ha hc, fun x =>
    mul_nonpos_of_nonneg_of_nonpos ha.le (neg x), ?_, ?_⟩
  · intro z
    change IsCompact {x | z ≤ a * ℓ x}
    simpa only [div_le_iff₀' ha] using comp (z / a)
  intro x v
  have lo := lower x v
  have sem := (classes (r a) ⟨hr.1.le,hr.2⟩).2 x.val v
  erw [form_add_apply, form_smul_apply] at lo sem
  erw [form_add_apply, form_smul_apply, ← manifoldDdc_eq_localDdc _ (a • ℓ).contMDiff,
    manifoldDdc_smul J a ℓ.contMDiff (a • ℓ).contMDiff, form_smul_apply, manifoldDdc_eq_localDdc]
  linarith only [mul_le_mul_of_nonneg_left lo ha.le,
    mul_nonneg (sub_nonneg.mpr ha'.le) sem, congrArg (fun z => z * Y x.val ![v,J x.val v]) eq]

omit [T2Space G] [CompactSpace G] in
theorem spatial_from_strict (Ω : TopologicalSpace.Opens G) (h : SmoothRiemannianMetric I G)
    (P Y : Form E G 2) (A χ : Form E Ω 2) (b : ℝ) :
    SpatialFromStrict Ω h P Y A χ b := by
  intro poles agree t ht
  obtain ⟨ℓ,c,hc,neg,comp,lower⟩ := poles t ht
  refine ⟨ℓ,comp,neg,?_⟩
  intro x v e
  have lo := lower x v
  rw [agree t ⟨ht.1.le,ht.2⟩ x v, form_add_apply, form_smul_apply] at lo
  rw [manifoldDdc_eq_localDdc]
  exact (mul_nonneg hc.le (metric_inner_self_nonneg h x.val v)).trans lo


end MMPCheck.Projective
end
