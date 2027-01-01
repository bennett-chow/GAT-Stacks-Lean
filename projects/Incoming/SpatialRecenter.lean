/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialGainInputs

/-! # Change of center in the regular charts -/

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


open MeasureTheory.RegularMassChart


omit [T2Space G] [CompactSpace G] [MeasurableSpace S] [TopologicalSpace S] in
/-- A change of center uses the basis at just that center. No continuity
of the assignment of bases is needed. -/
theorem spatial_recenter (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (A : Form E Ω 2) (e : Ω → Module.Basis κ ℂ E) : SpatialRecenter Ω C A e := by
  intro chart
  constructor
  · intro x
    let c := extChartAt I x
    let p := (e x).equivFun.symm.toContinuousLinearEquiv.toHomeomorph
    have eq : C.chart x = c.symm ∘ ((fun z => c x + z) ∘ p) := funext (chart x).1
    rw [eq, ← Filter.map_map, ← Filter.map_map, p.map_nhds_eq, show p 0 = 0 from map_zero
      (e x).equivFun.symm, map_add_left_nhds_zero]
    simpa only [show range (I : E → E) = univ from range_id, nhdsWithin_univ]
      using map_extChartAt_symm_nhdsWithin_range («I» := I) x
  intro x
  let c := extChartAt I x
  let M := (e x).equivFun.symm.toContinuousLinearEquiv
  let a := fun z => c x + M z
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (M.contDiff.restrict_scalars ℝ)
  have near : ∀ᶠ z in 𝓝 0, a z ∈ c.target := by
    apply ha.continuous.continuousAt.eventually
    have h : c.target ∈ 𝓝 (c x) := by
      simpa only [show range (I : E → E) = univ from range_id, nhdsWithin_univ]
        using extChartAt_target_mem_nhdsWithin («I» := I) x
    simpa [a] using h
  filter_upwards [near] with z hz
  have smooth : ContMDiffAt 𝓘(ℝ, κ → ℂ) I ∞ (C.chart x) z := by
    rw [show C.chart x = c.symm ∘ a from funext (chart x).1]
    have h : ContMDiffAt I I ∞ c.symm (a z) :=
      (contMDiffWithinAt_extChartAt_symm_range x hz).contMDiffAt
        (by change range (id : E → E) ∈ 𝓝 _; simp)
    exact h.comp z ha.contMDiff.contMDiffAt
  let y := C.chart x z
  let d := extChartAt I y
  let L := (e y).equivFun.toContinuousLinearEquiv
  let p := fun w => L (d w - d y)
  have hp : ContMDiffAt I 𝓘(ℝ, κ → ℂ) ∞ p y :=
    (L.contDiff.restrict_scalars ℝ).contMDiff.contMDiffAt.comp y
      (contMDiffAt_extChartAt.sub contMDiffAt_const)
  refine ⟨p ∘ C.chart x, show p y = 0 by simp [p], (hp.comp z smooth).contDiffAt, ?_⟩
  have src : d.source ∈ 𝓝 y :=
    (isOpen_extChartAt_source («I» := I) y).mem_nhds (mem_extChartAt_source y)
  filter_upwards [smooth.continuousAt.preimage_mem_nhds src] with w hw
  change C.chart x w = C.chart y (p (C.chart x w))
  rw [(chart y).1]
  change C.chart x w = d.symm (d y +
    (e y).equivFun.symm ((e y).equivFun (d (C.chart x w) - d y)))
  rw [LinearEquiv.symm_apply_apply, add_sub_cancel, d.left_inv hw]

end MMPCheck.Projective
end
