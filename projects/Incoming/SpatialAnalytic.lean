/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialAnalyticInputs
import SpatialCurvature
import SpatialMetricFloor
import SpatialGainLocal

/-! # Spatial estimates at one fixed step -/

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

/-- Realize the section laws from the given axis germs and positivity
on the dense open. No separate curvature data are prescribed. -/
theorem spatial_local_floor (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (h : SmoothRiemannianMetric I G)
    {ι : Type*} [Fintype ι] (D : ι → Sc) (a : ι → ℝ) (q : Sc) (δ : ℕ → ℝ)
    (A A₀ : Form E G 2) (l : ℝ) (g : ℕ → SmoothRiemannianMetric I G) (u r : ℕ → Sc) :
    SpatialLocalFloor Ω h D a q δ A A₀ l g u r := by
  rintro dense kh axes pos small semi cl pole hl old kg form mass ⟨N, cap⟩
  have laws (i : ι) : ∃ χ, SectionLaw (D i) χ := by
    have weights : SectionGerms (D i) := by
      intro y
      obtain ⟨_, f, H, _, _, e, _⟩ := axes y
      exact ⟨f i, H i, e.mono fun _ hw => hw i⟩
    have full : Dense {y | 0 < D i y} := dense.mono (fun y hy => pos ⟨y, hy⟩ i)
    obtain ⟨χ, law, _⟩ := (section_realization (D i) weights full).exists
    exact ⟨χ, law⟩
  obtain ⟨p, B, M, hb, upper, lower, ric⟩ := spatial_curvature Ω h D a q δ A A₀ l g u r
    kh laws pos small semi cl hl old kg form mass
  exact spatial_metric_floor Ω h A δ g u p l B M N kh pole hl.le hb
    (fun j => (small j).1.le) kg form cap upper lower ric

variable [T2Space S] [BorelSpace S]

/-- The local metric comparison and the disk margins are consequences
of the same compact equations, for each fixed elliptic step. -/
theorem spatial_analytic (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (C : RegularMassChart Ω S n)
    (L : Λ → Real.LeviMean S) (h : SmoothRiemannianMetric I G)
    (P Y : Form E G 2) {ι : Type*} [Fintype ι] (D : ι → Sc) (a : ι → ℝ) (q : Sc)
    (s t : ℝ) (v : S → ℝ) (A : Form E Ω 2) (R : Form E G 2)
    (e : Ω → Module.Basis κ ℂ E) : SpatialAnalytic Ω C L h P Y D a q s t v A R e := by
  intro dense kh axes pos semi cl pole st Z _ _ σ P₀ m₀ model chart closed tests interior
  refine spatial_gain_local Ω C L h P Y D a q s t v A R e Z σ P₀ m₀
    model chart kh closed tests ?_
  unfold SpatialEstimates
  intro l δ g u r small lim old kg form mass cap
  have hl : 0 < l := inv_pos.mpr (mul_pos two_pos (sub_pos.mpr st))
  have floor := spatial_local_floor Ω h D a q δ (P + t • Y) (P + s • Y) l g u r
    dense kh axes pos small semi cl pole hl old.2.2.2 kg form mass cap
  have reg := interior δ g u r small lim old kg form mass cap floor
  intro x
  obtain ⟨U, hu, c, hc, bd⟩ := floor x
  exact ⟨⟨U, hu, c, hc, Eventually.of_forall bd⟩, reg x⟩

end MMPCheck.Projective
end
