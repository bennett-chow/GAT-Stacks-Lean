/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the same ambient form on a resolution open.
-/
import ModelPullback

/-! # Comparing the actual endpoint forms

Two maps into the space carrying an ambient cover agree after composition
with holomorphic maps from a common source. At each point the common
center selects the same potential. Its two composites agree, so their
complex Hessians on the common source agree on both real tangent slots.
-/

noncomputable section
open Bundle Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff Topology
open private pluri_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpluri
open private bc_transport from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointbc

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {M V S : Type*} [TopologicalSpace M] [TopologicalSpace V] [TopologicalSpace S]
    [ChartedSpace F M] [ChartedSpace F V] [ChartedSpace F S]
    [IsManifold 𝓘(ℂ, F) ∞ M] [IsManifold 𝓘(ℂ, F) ∞ V] [IsManifold 𝓘(ℂ, F) ∞ S]
    [T2Space M] [T2Space V]
    {Y β ι : Type*} [TopologicalSpace Y] [Fintype β] [DecidableEq β]
    {w : Y → β → ℂ}

local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)

/-- Compare two pullbacks of a single ambient cover. Neither holomorphic
map needs to be invertible. -/
theorem models_cover_compare (i : S → M) (hi : ContMDiff IC IC ∞ i)
    (k : S → V) (hk : ContMDiff IC IC ∞ k)
    {P : KahlerCover w ι} {p : M → Y} {q : V → Y}
    (hp : Continuous p) (hq : Continuous q) (compat : ∀ x, q (k x) = p (i x))
    {A : Form F M 2} {B : Form F V 2} (hA : ModelsCover P p A) (hB : ModelsCover P q B) :
    pullback i (SchwarzPotential.contMDiff_real_of_complex hi) A =
      pullback k (SchwarzPotential.contMDiff_real_of_complex hk) B := by
  apply ContMDiffSection.ext
  intro x
  obtain ⟨hs, ha⟩ := (cover_centered hp hA).2 (i x)
  obtain ⟨ht, hb⟩ := (cover_centered hq hB).2 (k x)
  let G := (P.atCenter (p (i x)) ∘ p) ∘ i
  have he : (P.atCenter (q (k x)) ∘ q) ∘ k = G := by
    funext y
    change P.atCenter (q (k x)) (q (k y)) = P.atCenter (p (i x)) (p (i y))
    rw [compat x, compat y]
  have hpair (u v : TangentSpace II x) :
      pullback i (SchwarzPotential.contMDiff_real_of_complex hi) A x ![u, v] =
        pullback k (SchwarzPotential.contMDiff_real_of_complex hk) B x ![u, v] := by
    rw [pluri_pair, pluri_pair, ha, hb]
    exact (bc_transport i hi x G _ hs EventuallyEq.rfl u v).trans
      (bc_transport k hk x G _ ht (EventuallyEq.of_eq he) u v).symm
  ext t
  have hv : ![t 0, t 1] = t := by funext l; fin_cases l <;> rfl
  simpa only [hv] using hpair (t 0) (t 1)

/-- Restriction of the global form on the resolution equals the pullback
of the regular form along the lift of the same labels. -/
theorem resolution_cover (Ω : TopologicalSpace.Opens M) (k : Ω → V)
    (hk : ContMDiff IC IC ∞ k) {P : KahlerCover w ι} {p : M → Y} {q : V → Y}
    (hp : Continuous p) (hq : Continuous q) (compat : ∀ x : Ω, q (k x) = p x.val)
    {A : Form F M 2} {B : Form F V 2} (hA : ModelsCover P p A) (hB : ModelsCover P q B) :
    pullback (Subtype.val : Ω → M) contMDiff_subtype_val A =
      pullback k (SchwarzPotential.contMDiff_real_of_complex hk) B :=
  models_cover_compare (Subtype.val : Ω → M) contMDiff_subtype_val k hk hp hq compat hA hB

end MMPCheck.Projective
end
