/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of both reference forms and the endpoint correction.
-/
import ResolutionCover
import ResolutionGauge

/-! # The two ambient covers and the smooth endpoint correction

The initial potential patches live on the common target Y₀. The
proper-time patches live on the outgoing model Y. Compare each pair
of forms using its own point maps before applying the class identity
on the outgoing regular locus.
-/

noncomputable section
open Bundle Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.DifferentialForm (pullback)
open scoped Manifold ContDiff Topology

namespace MMPCheck
open Projective

attribute [local instance] ComplexManifold.realIsManifold

variable {Y Z E M V : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V] [T2Space V]
    {n : ℕ}

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

/-- Restriction to the common open gives the actual pullback of each
regular form. The primitive correcting the endpoint is smooth on M. -/
theorem cover_gauge (p : Y → Z) (f : Y → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hf : Topology.IsClosedEmbedding f) (lab : V → Y) (pM : M → Y) (cpM : Continuous pM)
    (hh : ∀ x g, ProjectiveGerm (fun y => (f y).rep) (pM x) g →
      ContMDiffAt IC 𝓘(ℂ) ∞ (g ∘ pM) x)
    (Ω : TopologicalSpace.Opens M) (k : Ω → V) (hk : ContMDiff IC IC ∞ k)
    (compat : ∀ x : Ω, lab (k x) = pM x.val)
    (A B : Form E M 2) (A₀ B₀ χ : Form E V 2) (T : ℝ)
    (hclass : let D := ambientDdc (F := E) p f hf (p ∘ lab)
              D.mkQ B₀ = D.mkQ A₀ + T • D.mkQ χ)
    (clab : Continuous lab)
    {Y₀ β₀ ι₀ ι : Type*} [TopologicalSpace Y₀] [Fintype β₀] [DecidableEq β₀]
    {w₀ : Y₀ → β₀ → ℂ} {P₀ : KahlerCover w₀ ι₀}
    {P : KahlerCover (fun y => (f y).rep) ι}
    (p₀ : M → Y₀) (lab₀ : V → Y₀) (cp₀ : Continuous p₀) (clab₀ : Continuous lab₀)
    (compat₀ : ∀ x : Ω, lab₀ (k x) = p₀ x.val)
    (hA : ModelsCover P₀ p₀ A) (hA₀ : ModelsCover P₀ lab₀ A₀)
    (hB : ModelsCover P pM B) (hB₀ : ModelsCover P lab B₀) :
    pullback (Subtype.val : Ω → M) contMDiff_subtype_val A =
      pullback k (SchwarzPotential.contMDiff_real_of_complex hk) A₀ ∧
    pullback (Subtype.val : Ω → M) contMDiff_subtype_val B =
      pullback k (SchwarzPotential.contMDiff_real_of_complex hk) B₀ ∧
    ∃ b₁ : C^∞⟮II, M; ℝ⟯,
      let j := (Subtype.val : Ω → M)
      let R := fun w : Form E M 2 => pullback j contMDiff_subtype_val w
      let ρplus := (-(1 / 2 : ℝ)) • pullback k (SchwarzPotential.contMDiff_real_of_complex hk) χ
      R B = R A - (2 * T) • ρplus +
        manifoldDdc J (b₁ ∘ j) (b₁.contMDiff.comp contMDiff_subtype_val) := by
  have ha := resolution_cover Ω k hk cp₀ clab₀ compat₀ hA hA₀
  have hb := resolution_cover Ω k hk cpM clab compat hB hB₀
  exact ⟨ha, hb, resolution_gauge p f hf lab pM cpM hh Ω k hk compat A B A₀ B₀ χ T
    hclass ha hb⟩

end MMPCheck
end
