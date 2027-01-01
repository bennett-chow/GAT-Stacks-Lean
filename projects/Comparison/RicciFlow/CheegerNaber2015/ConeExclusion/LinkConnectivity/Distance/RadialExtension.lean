import RicciFlow.CheegerNaber2015.ConeExclusion.LinkConnectivity.Distance.PuncturedExtension

/-! An isometry extension criterion for radial length spaces. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Metric
variable {X Y A : Type*} [MetricSpace X] [MetricSpace Y] [TopologicalSpace A]

private def extendPunctured (o : X) (p : Y) (h : {x : X // x ≠ o} → {y : Y // y ≠ p}) :
    X → Y := by
  classical
  exact fun x => if hx : x = o then p else (h ⟨x, hx⟩).val

omit [MetricSpace X] [MetricSpace Y] in
private theorem extendPunctured_self (o : X) (p : Y) (h : {x : X // x ≠ o} → {y : Y // y ≠ p}) :
    extendPunctured o p h o = p := by simp [extendPunctured]

omit [MetricSpace X] [MetricSpace Y] in
private theorem extendPunctured_sub (o : X) (p : Y) (h : {x : X // x ≠ o} → {y : Y // y ≠ p})
    (x : {x : X // x ≠ o}) : extendPunctured o p h x.val = (h x).val := by
  simp [extendPunctured, x.property]

private theorem nonexpanding_of_common_punctured_coordinates
    (o : X) (p : Y) (i : A ≃ₜ {x : X // x ≠ o}) (j : A ≃ₜ {y : Y // y ≠ p})
    (f : X → Y) (hf0 : f o = p) (hf : ∀ a, f (i a).val = (j a).val)
    (hr : ∀ a, dist (j a).val p = dist (i a).val o)
    (hl : ∀ a, ∃ U ∈ 𝓝 a, ∀ s ∈ U, ∀ t ∈ U, dist (j s).val (j t).val = dist (i s).val (i t).val)
    (hgeo : ∀ a b : X, ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    (x y : X) : dist (f x) (f y) ≤ dist x y := by
  have hf' (a : {x : X // x ≠ o}) : f a.val = (j (i.symm a)).val := by
    rw [← hf, i.apply_symm_apply]
  apply dist_map_le_of_geodesics_of_local_off_point f o _ _ hgeo
  · intro a
    by_cases h : a = o
    · simp [h]
    · let a' : {x : X // x ≠ o} := ⟨a, h⟩
      rw [hf0, hf' a', hr, i.apply_symm_apply]
  · intro a ha
    let a' : {x : X // x ≠ o} := ⟨a, ha⟩
    obtain ⟨V, hV, hv⟩ := hl (i.symm a')
    have hm := i.symm.continuous.continuousAt.preimage_mem_nhds hV
    have hn : 𝓝 a' = comap (Subtype.val : {x : X // x ≠ o} → X) (𝓝 a) :=
      nhds_subtype {x : X | x ≠ o} a'
    rw [hn] at hm
    obtain ⟨U, hU, hsub⟩ := mem_comap.mp hm
    refine ⟨U ∩ {o}ᶜ, inter_mem hU (isOpen_compl_singleton.mem_nhds ha), ?_⟩
    intro s hs t ht
    let s' : {x : X // x ≠ o} := ⟨s, hs.2⟩
    let t' : {x : X // x ≠ o} := ⟨t, ht.2⟩
    rw [hf' s', hf' t', hv _ (hsub (show s' ∈ Subtype.val ⁻¹' U from hs.1)) _
      (hsub (show t' ∈ Subtype.val ⁻¹' U from ht.1)), i.apply_symm_apply, i.apply_symm_apply]

/-- A common parametrization of the punctured spaces that measures the same radii
and the same local pairwise distances gives a global, marked isometry. -/
theorem exists_isometryEquiv_of_common_punctured_coordinates
    (o : X) (p : Y) (i : A ≃ₜ {x : X // x ≠ o}) (j : A ≃ₜ {y : Y // y ≠ p})
    (hr : ∀ a, dist (j a).val p = dist (i a).val o)
    (hl : ∀ a, ∃ U ∈ 𝓝 a, ∀ s ∈ U, ∀ t ∈ U, dist (j s).val (j t).val = dist (i s).val (i t).val)
    (hX : ∀ a b : X, ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    (hY : ∀ a b : Y, ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b) :
    ∃ e : X ≃ᵢ Y, e o = p ∧ ∀ a, e (i a).val = (j a).val := by
  let F := i.symm.trans j
  let f := extendPunctured o p F
  let g := extendPunctured p o F.symm
  have fo := extendPunctured_self o p F
  have gp := extendPunctured_self p o F.symm
  have fi (a : A) : f (i a).val = (j a).val := by simp [f, F, extendPunctured_sub]
  have gj (a : A) : g (j a).val = (i a).val := by simp [g, F, extendPunctured_sub]
  have gf (x : X) : g (f x) = x := by
    by_cases hx : x = o
    · rw [hx, show f o = p from fo, show g p = o from gp]
    · let x' : {x : X // x ≠ o} := ⟨x, hx⟩
      change g (f x'.val) = x'.val
      dsimp only [f, g]
      rw [extendPunctured_sub o p F x', extendPunctured_sub p o F.symm, F.symm_apply_apply]
  have fg (x : Y) : f (g x) = x := by
    by_cases hx : x = p
    · rw [hx, show g p = o from gp, show f o = p from fo]
    · let x' : {y : Y // y ≠ p} := ⟨x, hx⟩
      change f (g x'.val) = x'.val
      dsimp only [f, g]
      rw [extendPunctured_sub p o F.symm x', extendPunctured_sub o p F, F.apply_symm_apply]
  have fl := nonexpanding_of_common_punctured_coordinates o p i j f fo fi hr hl hX
  have gl := nonexpanding_of_common_punctured_coordinates p o j i g gp gj (fun a => (hr a).symm)
    (fun a => by
      obtain ⟨U, hU, he⟩ := hl a
      exact ⟨U, hU, fun s hs t ht => (he s hs t ht).symm⟩) hY
  refine ⟨⟨⟨f, g, gf, fg⟩, isometry_iff_dist_eq.mpr fun x y => ?_⟩, fo, fi⟩
  exact le_antisymm (fl x y) (by simpa only [gf] using gl (f x) (f y))

end Metric
