/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.GraphPreservingSmoothing
import RicciFlow.Topology.Manifold.PartialDiffeomorph.CompactExtension
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact

/-! # Smoothing a C1 diffeomorphism inside a pair of smooth charts

The compact set, charts and open condition on the graph are specified; the
cutoff, perturbation tolerance and actual global C1 replacement are constructed.
All previously smooth points are retained. This supplies the local step for a
finite chart argument on a compact manifold.
-/

noncomputable section
open Set Filter Function Manifold
open scoped Topology ContDiff Manifold
namespace Diffeomorph
variable {E P Q H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ P H} {J : ModelWithCorners ℝ Q G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N] [T2Space N]

/-- A compact set lying in a pair of smooth charts can be smoothed by an
actual global C1 diffeomorphism, preserving old smooth points and an arbitrary
open condition on the graph. -/
theorem exists_C1_smoothing_in_charts
    (f : M ≃ₘ^1⟮I, J⟯ N)
    (c : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    (d : PartialDiffeomorph J 𝓘(ℝ, E) N E ∞)
    {K : Set M} (hK : IsCompact K) (hKc : K ⊆ c.source)
    (hKd : MapsTo f K d.source) {W : Set (M × N)} (hW : IsOpen W)
    (hgraph : ∀ x, (x, f x) ∈ W) :
    ∃ g : M ≃ₘ^1⟮I, J⟯ N,
      (∀ x ∈ K, ContMDiffAt I J ∞ g x) ∧
      (∀ x, ContMDiffAt I J ∞ f x → ContMDiffAt I J ∞ g x) ∧
      ∀ x, (x, g x) ∈ W := by
  let c₁ : PartialDiffeomorph I 𝓘(ℝ, E) M E 1 :=
    { c with contMDiffOn_toFun := c.contMDiffOn.of_le (by simp)
             contMDiffOn_invFun := c.symm.contMDiffOn.of_le (by simp) }
  let d₁ : PartialDiffeomorph J 𝓘(ℝ, E) N E 1 :=
    { d with contMDiffOn_toFun := d.contMDiffOn.of_le (by simp)
             contMDiffOn_invFun := d.symm.contMDiffOn.of_le (by simp) }
  let e := (c₁.symm.trans f.toPartialDiffeomorph).trans d₁
  have hsrc (z : E) : z ∈ e.source ↔
      z ∈ c.target ∧ f (c.toPartialEquiv.symm z) ∈ d.source := by
    change (z ∈ c.target ∧ c.toPartialEquiv.symm z ∈ (univ : Set M)) ∧
      f (c.toPartialEquiv.symm z) ∈ d.source ↔ _
    simp only [mem_univ, and_true]
  have he (z : E) : e z = d (f (c.toPartialEquiv.symm z)) := rfl
  have hkc : IsCompact (c '' K) :=
    hK.image_of_continuousOn (c.contMDiffOn.continuousOn.mono hKc)
  have hke : c '' K ⊆ e.source := by
    rintro _ ⟨x, hx, rfl⟩
    apply (hsrc _).mpr
    rw [c.toPartialEquiv.left_inv (hKc hx)]
    exact ⟨c.toPartialEquiv.map_source (hKc hx), hKd hx⟩
  obtain ⟨χ, hχ, hc, hone, hs, _⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact hkc e.open_source hke
  let V : Set (E × E) := (c.target ×ˢ d.target) ∩
    (fun z : E × E => (c.toPartialEquiv.symm z.1, d.toPartialEquiv.symm z.2)) ⁻¹' W
  have hV : IsOpen V := by
    exact (c.symm.contMDiffOn.continuousOn.prodMap
      d.symm.contMDiffOn.continuousOn).isOpen_inter_preimage
        (c.open_target.prod d.open_target) hW
  have hVe (z : E) (hz : z ∈ e.source) : (z, e z) ∈ V := by
    obtain ⟨hz, hfz⟩ := (hsrc z).mp hz
    refine ⟨⟨hz, ?_⟩, ?_⟩
    · rw [he]
      exact d.toPartialEquiv.map_source hfz
    · change (c.toPartialEquiv.symm z, d.toPartialEquiv.symm (e z)) ∈ W
      rw [he, d.toPartialEquiv.left_inv hfz]
      exact hgraph _
  obtain ⟨q, hqfix, hqgraph, hqpres, hqsmooth⟩ :=
    e.exists_C1_local_smoothing_in_open_relation hχ hc hs hV hVe
  have himage : e '' tsupport χ ⊆ d.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hVe z (hs hz)).1.2
  have hec : IsCompact (e '' tsupport χ) :=
    hc.image_of_continuousOn (e.contMDiffOn.continuousOn.mono hs)
  obtain ⟨D, hD, hDfix⟩ := d₁.symm.exists_compact_extension q hec himage hqfix
  let g := f.trans D
  let C := d.toPartialEquiv.symm '' (e '' tsupport χ)
  have hC : IsCompact C :=
    hec.image_of_continuousOn (d.symm.contMDiffOn.continuousOn.mono himage)
  have houtside (x : M) (hx : f x ∉ C) : (g : M → N) =ᶠ[𝓝 x] f := by
    filter_upwards [f.continuous.continuousAt.preimage_mem_nhds
      (hC.isClosed.isOpen_compl.mem_nhds hx)] with y hy
    exact hDfix hy
  have hCin (x : M) (hx : f x ∈ C) : x ∈ c.source ∧ f x ∈ d.source := by
    obtain ⟨w, ⟨z, hz, rfl⟩, hzx⟩ := hx
    have hzsrc := (hsrc z).mp (hs hz)
    have hzEq : c.toPartialEquiv.symm z = x := by
      apply f.injective
      change d.toPartialEquiv.symm (e z) = f x at hzx
      rw [he, d.toPartialEquiv.left_inv hzsrc.2] at hzx
      exact hzx
    rw [← hzEq]
    exact ⟨c.toPartialEquiv.map_target hzsrc.1, hzsrc.2⟩
  have hcz (x : M) (hx : x ∈ c.source) (hfx : f x ∈ d.source) : c x ∈ e.source := by
    apply (hsrc _).mpr
    rw [c.toPartialEquiv.left_inv hx]
    exact ⟨c.toPartialEquiv.map_source hx, hfx⟩
  have hgformula (x : M) (hx : x ∈ c.source) (hfx : f x ∈ d.source) :
      g x = d.toPartialEquiv.symm (q (e (c x))) := by
    have hh := hD (d (f x)) (d.toPartialEquiv.map_source hfx)
    change D (d.toPartialEquiv.symm (d (f x))) =
      d.toPartialEquiv.symm (q (d (f x))) at hh
    rw [d.toPartialEquiv.left_inv hfx] at hh
    change D (f x) = _
    rw [he, c.toPartialEquiv.left_inv hx]
    exact hh
  have hglocal (x : M) (hx : x ∈ c.source) (hfx : f x ∈ d.source) :
      (g : M → N) =ᶠ[𝓝 x] d.toPartialEquiv.symm ∘ (q ∘ e) ∘ c := by
    filter_upwards [c.open_source.mem_nhds hx,
      f.continuous.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hfx)] with y hy hfy
    exact hgformula y hy hfy
  have hgsm (x : M) (hx : x ∈ c.source) (hfx : f x ∈ d.source)
      (hqe : ContDiffAt ℝ ∞ (q ∘ e) (c x)) : ContMDiffAt I J ∞ g x := by
    have htarget := (hqgraph (c x) (hcz x hx hfx)).1.2
    have hh := (d.symm.contMDiffOn.contMDiffAt (d.open_target.mem_nhds htarget)).comp x
      (hqe.contMDiffAt.comp x (c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hx)))
    exact hh.congr_of_eventuallyEq (hglocal x hx hfx)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x hx
    apply hgsm x (hKc hx) (hKd hx)
    have hone' : χ =ᶠ[𝓝 (c x)] 1 := hone.filter_mono (nhds_le_nhdsSet ⟨x, hx, rfl⟩)
    have hplateau : c x ∈ interior {z | χ z = 1} := mem_interior_iff_mem_nhds.mpr hone'
    exact hqsmooth.contDiffAt (isOpen_interior.mem_nhds hplateau)
  · intro x hfxsm
    by_cases hxC : f x ∈ C
    · obtain ⟨hx, hfx⟩ := hCin x hxC
      apply hgsm x hx hfx
      apply hqpres (c x) (hcz x hx hfx)
      have hcs := c.symm.contMDiffOn.contMDiffAt
        (c.open_target.mem_nhds (c.toPartialEquiv.map_source hx))
      have hds := d.contMDiffOn.contMDiffAt (d.open_source.mem_nhds hfx)
      have hfsm : ContMDiffAt I J ∞ f (c.toPartialEquiv.symm (c x)) := by
        rw [c.toPartialEquiv.left_inv hx]
        exact hfxsm
      have hdsm : ContMDiffAt J 𝓘(ℝ, E) ∞ d (f (c.toPartialEquiv.symm (c x))) := by
        rw [c.toPartialEquiv.left_inv hx]
        exact hds
      have hh := hdsm.comp (c x) (hfsm.comp (c x) hcs)
      exact hh.contDiffAt
    · exact hfxsm.congr_of_eventuallyEq (houtside x hxC)
  · intro x
    by_cases hxC : f x ∈ C
    · obtain ⟨hx, hfx⟩ := hCin x hxC
      have hh := (hqgraph (c x) (hcz x hx hfx)).2
      change (c.toPartialEquiv.symm (c x), d.toPartialEquiv.symm (q (e (c x)))) ∈ W at hh
      rwa [c.toPartialEquiv.left_inv hx, ← hgformula x hx hfx] at hh
    · rw [(houtside x hxC).eq_of_nhds]
      exact hgraph x

end Diffeomorph
