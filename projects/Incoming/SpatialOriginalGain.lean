/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialRegularBall
import SpatialPhysicalGain
import SpatialBound

/-! # Interior estimates in the regular mass chart -/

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

open private mass_ratio from SpatialBound

omit [TopologicalSpace S] [MeasurableSpace S] [CompactSpace S] in
theorem spatial_original_gain [Nontrivial E]
    (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (h : SmoothRiemannianMetric I G)
    (P Y : Form E G 2) {ι : Type*} [Fintype ι] (D : ι → Sc) (a : ι → ℝ) (q : Sc)
    (s t : ℝ) (v : S → ℝ) (A : Form E Ω 2) (e : Ω → Module.Basis κ ℂ E) :
    SpatialOriginalGain Ω C h P Y D a q s t v A e := by
  intro center st cl kh nn hp
  unfold SpatialInteriorGain
  intro l δ g u r small lim old kg form mass cap floor x
  have hl : 0 < l := inv_pos.mpr (mul_pos two_pos (sub_pos.mpr st))
  obtain ⟨Z,hZ,b,hb,lo⟩ := floor x
  obtain ⟨ℓ,exactOn⟩ := old.2.2.1
  obtain ⟨W,op,inc,tail⟩ := exactOn {x} isCompact_singleton
  obtain ⟨ρ,hρ,room⟩ := spatial_regular_ball (E := E) Ω x (Z ∩ W)
    (inter_mem hZ (op.mem_nhds (inc (mem_singleton x))))
  let c := chartAt E x.val
  let U := Metric.ball (c x.val) (3 * ρ)
  have lift (z) (hz : z ∈ closure U) : ∃ y : Ω, y ∈ Z ∩ W ∧ y.val = c.symm z := (room hz).2
  refine spatial_physical_gain Ω x (e x) (C.chart x) ρ l (P + t • Y) h D a q δ g u r
    hρ (fun _ hz => (room hz).1) hl.le (center x).1 cl kh small lim ?_ ?_ kg form ?_ cap ?_
  · intro z hz i
    obtain ⟨y,_,hy⟩ := lift z hz
    rw [← hy]
    exact hp y i
  · classical
    let Y' := fun z => if hz : c.symm z ∈ Ω then (⟨c.symm z,hz⟩ : Ω) else x
    refine ⟨fun z => v (C.inclusion (Y' z)), fun z => ℓ (Y' z), ?_⟩
    filter_upwards [tail] with j hj z hz
    obtain ⟨y,hy,eq⟩ := lift z (subset_closure hz)
    have ident : Y' z = y := by simp [Y', ← eq, y.property]
    rw [ident, ← eq]
    exact hj y hy.2
  · intro j
    exact mass_ratio h (g j) kh (kg j) _
      (smooth_exponent_ddc D a (δ j) l q (u j) (r j) (small j).1 nn).1 (mass j)
  refine ⟨b,hb,?_⟩
  rintro j _ ⟨z,hz,rfl⟩ w
  obtain ⟨y,hy,eq⟩ := lift z (subset_closure hz)
  rw [← eq]
  exact lo j y hy.1 w


end MMPCheck.Projective
end
