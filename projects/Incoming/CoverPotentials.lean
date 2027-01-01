/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted choice of the local correction in the chart averages.
-/
import AmbientCoverForm
import RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTest
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscIntrinsicLevi

/-! # Smooth potentials near each center

Choose one incident patch at a center and extend its pulled-back
potential by a cutoff. The extension gives the same form on a whole
neighborhood of the center. For two covers the sum of the extensions
works on the intersection of those neighborhoods.
-/

noncomputable section
open Bundle Set Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff Topology
open private smooth_extension from RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTest

namespace MMPCheck
open Projective
attribute [local instance] ComplexManifold.realIsManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

/-- The witness may depend on the center. Only its complex Hessian
near that center is prescribed. -/
def HasLocalPotentials (A : Form E M 2) : Prop :=
  ∀ p : M, ∃ w : C^∞⟮II, M; ℝ⟯, ∀ᶠ x in 𝓝 p, ∀ u v : TangentSpace II x,
    A x ![u, v] = manifoldDdc J w w.contMDiff x ![u, v]

/-- The pullback of a potential from the chosen patch models the form
at every nearby point. Its global smooth extension has the same germ. -/
theorem cover_potentials [T2Space M] {Y β ι : Type*} [TopologicalSpace Y]
    [Fintype β] [DecidableEq β] {f : Y → β → ℂ} {P : KahlerCover f ι}
    {q : M → Y} {A : Form E M 2} (hq : Continuous q) (hA : ModelsCover P q A) :
    HasLocalPotentials A := by
  intro p
  obtain ⟨j, hj⟩ := P.covers (q p)
  have ho : IsOpen (q ⁻¹' P.domain j) := (P.isOpen j).preimage hq
  have hp : p ∈ q ⁻¹' P.domain j := hj
  obtain ⟨w, hw⟩ := smooth_extension (E := E) (isCompact_singleton (x := p)) ho
    (singleton_subset_iff.mpr hp) (P.potential j ∘ q) (fun x hx => (hA.2 j x hx).1)
  refine ⟨w, ?_⟩
  filter_upwards [ho.eventually_mem hp, (hw p rfl).eventuallyEq_nhds] with x hx he
  intro u v
  rw [manifoldDdc_eq_localDdc, localDdc_congr he]
  exact (hA.2 j x hx).2 u v

/-- The sum of the two endpoint forms has a common local potential. -/
theorem HasLocalPotentials.add {A B : Form E M 2} (hA : HasLocalPotentials A)
    (hB : HasLocalPotentials B) : HasLocalPotentials (A + B) := by
  intro p
  obtain ⟨a, ha⟩ := hA p
  obtain ⟨b, hb⟩ := hB p
  refine ⟨a + b, ?_⟩
  have hadd : manifoldDdc J (a + b) (a + b).contMDiff =
      manifoldDdc J a a.contMDiff + manifoldDdc J b b.contMDiff :=
    manifoldDdc_add J a.contMDiff b.contMDiff (a + b).contMDiff
  filter_upwards [ha, hb] with x hx hy
  intro u v
  rw [hadd]
  exact congrArg₂ (· + ·) (hx u v) (hy u v)

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

/-- In a holomorphic chart the local potential gives exactly the
correction required in the Levi comparison for smooth averages. -/
theorem potential_chart_levi (H : Form E M 2) (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas IC ∞ M) (w : C^∞⟮II, M; ℝ⟯)
    {D : Set E} (hd : D ⊆ c.target)
    (hw : ∀ z ∈ D, ∀ u v : TangentSpace II (c.symm z),
      H (c.symm z) ![u, v] = manifoldDdc J w w.contMDiff (c.symm z) ![u, v]) :
    ∀ z ∈ D, ContDiffAt ℝ 2 (⇑w ∘ c.symm) z ∧
      let d := mfderiv II II c.symm z
      ∀ v, H (c.symm z) ![d v, J (c.symm z) (d v)] ≤ nativeDiscLevi (⇑w ∘ c.symm) z v := by
  intro z hz
  obtain ⟨hs, he⟩ := native_disc_intrinsic_levi w c.symm z (⇑w ∘ c.symm)
    (contMDiffAt_symm_of_mem_maximalAtlas hc (hd hz)) EventuallyEq.rfl
  refine ⟨hs, ?_⟩
  intro d v
  exact ((hw z hz (d v) (J (c.symm z) (d v))).trans (he v).symm).le

end MMPCheck
end
