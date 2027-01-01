/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison functions from the endpoint gauge.
-/
import CoverGauge
import RegularCoverTrace
import PolePullback

noncomputable section
open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.DifferentialForm (pullback)
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck
open Projective
attribute [local instance] ComplexManifold.realIsManifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {M V : Type}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

set_option maxHeartbeats 1000000 in
-- Compare both restricted forms with the affine family on the resolution open.
/-- A single pole at the proper endpoint gives comparison functions
throughout the shorter outgoing interval, in the prescribed gauge. -/
theorem lifted_cover_poles (Ω : TopologicalSpace.Opens M)
    (j : Ω → V) (hj : ContMDiff IC IC ∞ j)
    {X Y Z α ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Fintype α] [DecidableEq α] {n : ℕ}
    (p : X → Z) (f : X → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hf : Topology.IsClosedEmbedding f) {w : Y → α → ℂ}
    {P : KahlerCover w ι} {Q : KahlerCover (fun x => (f x).rep) κ}
    (pM : M → Y) (qM : M → X) (lab₀ : V → Y) (lab : V → X)
    (cp : Continuous pM) (cq : Continuous qM) (cl₀ : Continuous lab₀) (cl : Continuous lab)
    (hY : ∀ x z, ProjectiveGerm w (pM x) z → ContMDiffAt IC 𝓘(ℂ) ∞ (z ∘ pM) x)
    (hX : ∀ x z, ProjectiveGerm (fun y => (f y).rep) (qM x) z →
      ContMDiffAt IC 𝓘(ℂ) ∞ (z ∘ qM) x)
    (compat₀ : ∀ x : Ω, lab₀ (j x) = pM x.val)
    (compat : ∀ x : Ω, lab (j x) = qM x.val)
    {A₀ B₀ χ : Form E V 2} (ha : ModelsCover P lab₀ A₀) (hb : ModelsCover Q lab B₀)
    {B : Form E M 2} (hB : ModelsCover Q qM B)
    {T : ℝ} (hT : 0 < T)
    (hclass : let H := ambientDdc (F := E) p f hf (p ∘ lab)
              H.mkQ B₀ = H.mkQ A₀ + T • H.mkQ χ)
    (ℓ : C^∞⟮II, Ω; ℝ⟯) (hkℓ : ∀ z : ℝ, IsCompact {x | z ≤ ℓ x}) (hn : ∀ x, ℓ x ≤ 0)
    (hpole : ∀ x, SemiposAt (manifoldDdc J ℓ ℓ.contMDiff +
      (1 : ℝ) • pullback (Subtype.val : Ω → M) contMDiff_subtype_val B) x) :
    let cj := SchwarzPotential.contMDiff_real_of_complex hj
    ComparisonPoles T (pullback j cj A₀) (pullback j cj χ) := by
  intro cj
  obtain ⟨A, ⟨hA, hApos⟩, _⟩ := pulled_cover P cp hY
  obtain ⟨eA, _, b₁, hend⟩ :=
    cover_gauge p f hf lab qM cq hX Ω j hj compat A B A₀ B₀ χ T
      hclass cl pM lab₀ cp cl₀ compat₀ hA ha hB hb
  rw [← eA]
  exact positive_poles_of_resolution Ω hT (open_semipos Ω hApos) b₁ hend ℓ hkℓ hn hpole

end MMPCheck
end
