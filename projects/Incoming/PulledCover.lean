/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted construction of the forms on the common resolution.
-/
import CoverSemipos

/-! # The form defined by a potential cover

At every point in a fixed patch use the ambient representative at that
point to obtain real smoothness. Changes on overlaps are real parts of
holomorphic germs. Glue the resulting complex Hessians on the source.
-/

noncomputable section
open Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff Topology
open private model_glue from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmodel
open private ambient_real_zero from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointambient

namespace MMPCheck.Projective
attribute [local instance] ComplexManifold.realIsManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {Y β ι : Type*} [TopologicalSpace Y] [Fintype β] [DecidableEq β]
    {f : Y → β → ℂ} {q : M → Y}

local notation "IC" => 𝓘(ℂ, E)
local notation "II" => 𝓘(ℝ, E)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The potential in each incident patch becomes a smooth germ on M. -/
theorem pulled_cover_smooth (P : KahlerCover f ι) (hq : Continuous q)
    (hh : ∀ x g, ProjectiveGerm f (q x) g → ContMDiffAt IC 𝓘(ℂ) ∞ (g ∘ q) x)
    (j : ι) (x : M) (hx : q x ∈ P.domain j) :
    ContMDiffAt II 𝓘(ℝ) ∞ (P.potential j ∘ q) x := by
  obtain ⟨m, C, Q, hC, hQ, he⟩ := P.strict j (q x) hx
  have hc : ContMDiffAt IC 𝓘(ℂ, Fin m → ℂ) ∞ (C ∘ q) x :=
    contMDiffAt_pi_space.mpr fun l => hh x _ (hC.1 l)
  have hr : ContMDiffAt II 𝓘(ℝ, Fin m → ℂ) ∞ (C ∘ q) x := by
    rw [contMDiffAt_iff] at hc ⊢
    refine ⟨hc.1, ?_⟩
    simpa only [mfld_simps] using hc.2.restrict_scalars ℝ
  refine (hQ.self_of_nhds.1.contMDiffAt.comp x hr).congr_of_eventuallyEq ?_
  filter_upwards [hq.continuousAt.eventually he] with y hy
  exact hy.symm

/-- There is exactly one form with these potential germs, including
over the exceptional locus. The derivative of q may lose rank there. -/
theorem pulled_cover [T2Space M] (P : KahlerCover f ι) (hq : Continuous q)
    (hh : ∀ x g, ProjectiveGerm f (q x) g → ContMDiffAt IC 𝓘(ℂ) ∞ (g ∘ q) x) :
    ∃! A : Form E M 2, ModelsCover P q A ∧ ∀ x, SemiposAt A x := by
  let H := fun x => P.atCenter (q x) ∘ q
  have hs (x : M) : ∀ᶠ z in 𝓝 x, ContMDiffAt II 𝓘(ℝ) ∞ (H x) z := by
    filter_upwards [hq.continuousAt.eventually
      ((P.isOpen _).eventually_mem (P.covers (q x)).choose_spec)] with z hz
    exact pulled_cover_smooth P hq hh _ z hz
  have hd (p : M) : ∀ᶠ y in 𝓝 p, ∀ c : OpenPartialHomeomorph M E,
      c ∈ IsManifold.maximalAtlas IC ∞ M → y ∈ c.source → ∀ v,
      nativeDiscLevi (H y ∘ c.symm - H p ∘ c.symm) (c y) v = 0 := by
    filter_upwards [hq.continuousAt.eventually (cover_changes P (q p))] with y hy
    intro c hc hcy
    obtain ⟨g, hg, he⟩ := hy
    have hc' := contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hcy)
    have hm : ContMDiffAt IC 𝓘(ℂ) ∞ (g ∘ q) (c.symm (c y)) := by
      rw [c.left_inv hcy]
      exact hh y g hg
    refine ambient_real_zero ((g ∘ q) ∘ c.symm) _ _
      ((hm.comp _ hc').contDiffAt.of_le (by simp)) ?_
    have ht : Tendsto c.symm (𝓝 (c y)) (𝓝 y) := by
      simpa only [ContinuousAt, c.left_inv hcy] using c.continuousAt_symm (c.map_source hcy)
    exact ht.eventually (hq.continuousAt.eventually he)
  obtain ⟨A, ha, _⟩ := model_glue H hs hd
  have hA := cover_form P q hq hh ha
  exact ⟨A, ⟨hA, cover_semipos hq hh hA⟩, fun _ h => cover_form_unique hq h.1 hA⟩

end MMPCheck.Projective
end
