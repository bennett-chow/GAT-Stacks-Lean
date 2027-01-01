/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.MarkedHeights
import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph

/-! # Keeping whole transverse spherical collars inside a superlevel

Use the actual potential as the collar coordinate and then use compactness
of the spherical slice to take a uniform smaller collar in the designated open
set. This works even when different angles cross the given level at different
original axial parameters.
-/
noncomputable section
open Set Filter Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "S" => Metric.sphere (0 : Euc 4) 1
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]

/-- Restrict whole-link transverse necks to any open set containing a full
superlevel of the given smooth potential. -/
theorem HasCofinalTransverseSphericalNecks.restrict_of_superlevel
    {f : C^∞⟮I₄, M; ℝ⟯} (h : HasCofinalTransverseSphericalNecks f)
    (U : TopologicalSpace.Opens M) (hn : Nonempty U) (b : ℝ)
    (hsub : ∀ x, b < f x → x ∈ U) : HasCofinalTransverseSphericalNecks (fun x : U => f x.val) := by
  intro B
  obtain ⟨c,hc,Φ,l,r,hlr,hband,haxis,hends⟩ := h (max B (b+1))
  have hbc : b < c := by linarith [(le_max_right B (b+1)).trans hc]
  obtain ⟨H,hHs,hHt,hH,hcross⟩ :=
    exists_transverse_height_coordinates Φ f hlr hband haxis hends
  let e := H.symm.trans Φ
  have hval (q : S × ℝ) (hq : q ∈ e.source) : f (e q) = q.2 := by
    exact (congrArg Prod.snd (congrFun hH (H.symm q))).symm.trans
      (congrArg Prod.snd (H.right_inv hq.1))
  let d := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph I₄ U hn
  let ψ := e.trans d.symm
  have hz (θ : S) : (θ,c) ∈ ψ.source := by
    obtain ⟨s,hs,hc⟩ := hcross θ
    have ht : (θ,c) ∈ H.target := by
      rw [hHt]; exact ⟨(θ,s),hs,Prod.ext rfl hc⟩
    have hm := H.map_target ht
    rw [hHs] at hm
    have he : (θ,c) ∈ e.source := ⟨ht,hband _ _ (Ioo_subset_Icc_self hm)⟩
    refine ⟨he,?_⟩
    change e (θ,c) ∈ d.symm.source
    rw [show d.symm.source = (U : Set M) from
      DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target I₄ U hn]
    exact hsub _ ((hval (θ,c) he).symm ▸ hbc)
  have hin : (univ : Set S) ×ˢ ({c} : Set ℝ) ⊆ ψ.source := by
    rintro ⟨θ,s⟩ ⟨_,rfl : s = c⟩
    exact hz θ
  obtain ⟨A,J,_,hJ,hA,hcJ,hprod⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    ψ.open_source hin
  obtain ⟨l',r',_,hnb,hinterval⟩ := exists_Icc_mem_subset_of_mem_nhds
    (hJ.mem_nhds (hcJ (mem_singleton c)))
  have hinter : c ∈ interior (Icc l' r') := mem_interior_iff_mem_nhds.mpr hnb
  rw [interior_Icc] at hinter
  obtain ⟨hl,hr⟩ := hinter
  have hs (θ : S) (t : ℝ) (ht : t ∈ Icc l' r') : (θ,t) ∈ ψ.source :=
    hprod ⟨hA (mem_univ θ),hinterval ht⟩
  have hv (q : S × ℝ) (hq : q ∈ ψ.source) : f (ψ q).val = q.2 := by
    have he : e q ∈ U := by
      have hh := hq.2
      change e q ∈ d.target at hh
      rwa [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target] at hh
    change f (d.symm (e q)).val = _
    rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply I₄ U hn he]
    exact hval q hq.1
  refine ⟨c,(le_max_left ..).trans hc,ψ,l',r',hl.trans hr,hs,?_,?_⟩
  · intro θ t ht
    have he : (fun s => f (ψ (θ,s)).val) =ᶠ[𝓝 t] id := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s h
      exact hv (θ,s) (hs θ s h)
    rw [he.deriv_eq]
    simp
  · intro θ
    change f (ψ (θ,l')).val < c ∧ c < f (ψ (θ,r')).val
    rw [hv (θ,l') (hs θ l' (left_mem_Icc.mpr (hl.trans hr).le)),
      hv (θ,r') (hs θ r' (right_mem_Icc.mpr (hl.trans hr).le))]
    exact ⟨hl,hr⟩

end BryantBlueprint
