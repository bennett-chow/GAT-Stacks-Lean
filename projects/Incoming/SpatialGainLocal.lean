/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialRecenter
import SpatialPatchChoice

/-! # Local estimates on the original approximation -/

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


variable [T2Space S] [BorelSpace S]

/-- The regular domain is open by the actual disk cover. The estimates
therefore apply to the extension used by the approximation scheme. -/
theorem spatial_gain_local (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (L : Λ → Real.LeviMean S) (h : SmoothRiemannianMetric I G)
    (P Y : Form E G 2) {ι : Type*} [Fintype ι] (D : ι → Sc) (a : ι → ℝ) (q : Sc)
    (s t : ℝ) (v : S → ℝ) (A : Form E Ω 2) (R : Form E G 2)
    (e : Ω → Module.Basis κ ℂ E) : SpatialGainLocal Ω C L h P Y D a q s t v A R e := by
  intro Z _ _ σ P₀ m₀ model chart kh cl tests estimates
  have op : IsOpen (range C.inclusion) := by
    obtain ⟨core, K, O, cover, _, patch⟩ := model.patches
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨i, hi⟩ := cover x hx
    exact mem_of_superset ((patch i).open_core.mem_nhds hi)
      ((patch i).core_sub.trans (subset_closure.trans (patch i).regular))
  have emb : Topology.IsOpenEmbedding C.inclusion :=
    ⟨⟨model.inducing, model.inducing.injective⟩, op⟩
  unfold SpatialLocal
  intro l δ g u r hd lim old kg form mass unif
  exact spatial_patch_choice Ω C (P + t • Y) R L h δ g u _ emb
    (spatial_recenter Ω C A e chart).1 tests kh cl lim (fun j => (kg j).1) form
    (fun j x => emb.injective.extend_apply (fun y : Ω => u j y.val) (0 : S → ℝ) x)
    (estimates δ g u r hd lim old kg form mass unif)

end MMPCheck.Projective
end
