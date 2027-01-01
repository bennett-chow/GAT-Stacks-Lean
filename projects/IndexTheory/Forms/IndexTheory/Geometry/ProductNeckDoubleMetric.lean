import IndexTheory.Geometry.ProductNeckDoubleBundle
import IndexTheory.Geometry.ProductNeckDoubleMetricAtlas

/-!
# The metric of the double of a product-neck domain

`transition_eqOn`: the transitions of the three patches of the double are the identity or the
neck reflection. `Domain.exists_metric`: if the neck is isometric from `h + ds²`, the double
carries a metric for which every patch is an isometry.
-/

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace NeckDouble

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "IR" => (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ))

section Transitions

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  [CompactSpace Y]
  {c : PartialDiffeomorph IR (𝓡 4) (Y × ℝ) M ∞} {ε : ℝ} (hε : 0 < ε)
  (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) {K : Set M}
  (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
  (hK : IsCompact K) [Nonempty K] (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
/-- **The transitions of the double** are the identity or the neck reflection. -/
theorem transition_eqOn (i j : DPatch) :
    EqOn (fun x => (patch hε hsrc hside hK hfr j).symm (patch hε hsrc hside hK hfr i x)) id
        ((patch hε hsrc hside hK hfr i).trans (patch hε hsrc hside hK hfr j).symm).source ∨
      (EqOn (fun x => (patch hε hsrc hside hK hfr j).symm (patch hε hsrc hside hK hfr i x))
          (neckReflect (c := c))
          ((patch hε hsrc hside hK hfr i).trans (patch hε hsrc hside hK hfr j).symm).source ∧
        ((patch hε hsrc hside hK hfr i).trans (patch hε hsrc hside hK hfr j).symm).source ⊆
          {x | x ∈ c.target ∧ c.symm x ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ))}) := by
  classical
  have hid : ∀ (s : Set M) (f : M → M), EqOn f id s →
      EqOn f id s ∨ (EqOn f (neckReflect (c := c)) s ∧
        s ⊆ {x | x ∈ c.target ∧ c.symm x ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ))}) :=
    fun s f h => Or.inl h
  have hrefl : ∀ (s : Set M) (f : M → M),
      s ⊆ {x | x ∈ c.target ∧ c.symm x ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ))} →
      EqOn f (neckReflect (c := c)) s →
      EqOn f id s ∨ (EqOn f (neckReflect (c := c)) s ∧
        s ⊆ {x | x ∈ c.target ∧ c.symm x ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ))}) :=
    fun s f hs h => Or.inr ⟨h, hs⟩
  have hhalf : ∀ x : M, c.symm x ∈ (univ ×ˢ Ioo (-(ε / 2)) (ε / 2) : Set (Y × ℝ)) →
      c.symm x ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)) :=
    fun x hx => ⟨mem_univ _, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  cases i <;> cases j
  -- pos → pos
  · exact hid _ _ fun x hx => (patch hε hsrc hside hK hfr .pos).left_inv hx.1
  -- pos → neg : empty
  · refine Or.inl fun x hx => ?_
    exfalso
    have h1 : 0 < dHeight hε hsrc hside (patch hε hsrc hside hK hfr .pos x) :=
      (patch hε hsrc hside hK hfr .pos).map_source hx.1
    have h2 : dHeight hε hsrc hside (patch hε hsrc hside hK hfr .pos x) < 0 := hx.2
    linarith
  -- pos → seam : identity
  · refine hid _ _ fun x hx => ?_
    have hxK : x ∈ K := interior_subset hx.1
    have hw : |dHeight hε hsrc hside (patch hε hsrc hside hK hfr .pos x)| < ε / 2 := hx.2.1
    change (seamPatchM hε hsrc hside hK).symm (posPatch hε hsrc hside hfr hK x) = x
    rw [seamPatchM_symm_apply]
    have hp : posPatch hε hsrc hside hfr hK x = doublePositive (seamB c ε K) ⟨x, hxK⟩ := by
      change (if h : x ∈ K then _ else _) = _
      simp only [hxK, ↓reduceDIte]
    rw [hp, doubleFold_positive, dHeight_pos]
    change |dHeight hε hsrc hside (posPatch hε hsrc hside hfr hK x)| < ε / 2 at hw
    rw [hp, dHeight_pos] at hw
    have hlt : height c ε x < ε / 2 := by
      rwa [abs_of_nonneg (height_nonneg hε _)] at hw
    exact (eq_neck_of_height_lt hsrc hside hxK hlt).2.2
  -- neg → pos : empty
  · refine Or.inl fun x hx => ?_
    exfalso
    have h1 : dHeight hε hsrc hside (patch hε hsrc hside hK hfr .neg x) < 0 :=
      (patch hε hsrc hside hK hfr .neg).map_source hx.1
    have h2 : 0 < dHeight hε hsrc hside (patch hε hsrc hside hK hfr .neg x) := hx.2
    linarith
  -- neg → neg
  · exact hid _ _ fun x hx => (patch hε hsrc hside hK hfr .neg).left_inv hx.1
  -- neg → seam : reflection
  · have hxdata : ∀ x ∈ ((patch hε hsrc hside hK hfr .neg).trans
        (patch hε hsrc hside hK hfr .seam).symm).source,
        x ∈ K ∧ height c ε x < ε / 2 := by
      intro x hx
      have hxK : x ∈ K := interior_subset hx.1
      have hw : |dHeight hε hsrc hside (patch hε hsrc hside hK hfr .neg x)| < ε / 2 := hx.2.1
      have hn : negPatch hε hsrc hside hfr hK x = doubleNegative (seamB c ε K) ⟨x, hxK⟩ := by
        change (if h : x ∈ K then _ else _) = _
        simp only [hxK, ↓reduceDIte]
      change |dHeight hε hsrc hside (negPatch hε hsrc hside hfr hK x)| < ε / 2 at hw
      rw [hn, dHeight_neg, abs_neg, abs_of_nonneg (height_nonneg hε _)] at hw
      exact ⟨hxK, hw⟩
    refine hrefl _ _ (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨hxK, hlt⟩ := hxdata x hx
      obtain ⟨hW, -, -⟩ := eq_neck_of_height_lt hsrc hside hxK hlt
      exact ⟨neckSet_subset_target hsrc hW, (symm_mem_of_mem_neckSet hsrc hW).1⟩
    · obtain ⟨hxK, hlt⟩ := hxdata x hx
      obtain ⟨-, hs2, -⟩ := eq_neck_of_height_lt hsrc hside hxK hlt
      change (seamPatchM hε hsrc hside hK).symm (negPatch hε hsrc hside hfr hK x) = neckReflect x
      have hn : negPatch hε hsrc hside hfr hK x = doubleNegative (seamB c ε K) ⟨x, hxK⟩ := by
        change (if h : x ∈ K then _ else _) = _
        simp only [hxK, ↓reduceDIte]
      rw [seamPatchM_symm_apply, hn, doubleFold_negative, dHeight_neg, neg_neg]
      unfold neckReflect
      rw [hs2, neg_neg]
  -- seam → pos : identity
  · refine hid _ _ fun x hx => ?_
    obtain ⟨hxT, hq⟩ := mem_seamPatchM_source hε hsrc hside hK hx.1
    have hpos : 0 < dHeight hε hsrc hside (seamPatchM hε hsrc hside hK x) := hx.2
    rw [seamPatchM_apply, seamFun_height hε hsrc hside hq] at hpos
    change ((doubleFold (seamB c ε K) (seamPatchM hε hsrc hside hK x) : K) : M) = x
    rw [seamPatchM_apply, seamFun_fold hε hside hq, abs_of_neg (by linarith), neg_neg, Prod.mk.eta]
    exact c.toPartialEquiv.right_inv hxT
  -- seam → neg : reflection
  · refine hrefl _ _ (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨hxT, hq⟩ := mem_seamPatchM_source hε hsrc hside hK hx.1
      exact ⟨hxT, hhalf x hq⟩
    · obtain ⟨hxT, hq⟩ := mem_seamPatchM_source hε hsrc hside hK hx.1
      have hneg : dHeight hε hsrc hside (seamPatchM hε hsrc hside hK x) < 0 := hx.2
      rw [seamPatchM_apply, seamFun_height hε hsrc hside hq] at hneg
      change ((doubleFold (seamB c ε K) (seamPatchM hε hsrc hside hK x) : K) : M) = neckReflect x
      rw [seamPatchM_apply, seamFun_fold hε hside hq, abs_of_pos (by linarith)]
      rfl
  -- seam → seam
  · exact hid _ _ fun x hx => (patch hε hsrc hside hK hfr .seam).left_inv hx.1


end Transitions

section Metric

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  [CompactSpace Y]

/-- **The metric of the double**: every patch is an isometry. -/
theorem Domain.exists_metric (d : Domain M Y) (g : SmoothRiemannianMetric (𝓡 4) M)
    (h : SmoothRiemannianMetric (𝓡 3) Y)
    (hiso : ∀ p ∈ (univ ×ˢ Ioo (-d.ε) d.ε : Set (Y × ℝ)), ∀ v w : TangentSpace IR p,
      g.inner (d.c p) (mfderiv IR (𝓡 4) d.c p v) (mfderiv IR (𝓡 4) d.c p w) =
        (Collar.productMetric h).inner p v w) :
    ∃ G : SmoothRiemannianMetric (𝓡 4) d.D, ∀ i, ∀ x ∈ (d.patchPD i).source,
      ∀ a b : TangentSpace (𝓡 4) x,
        G.inner (d.patchPD i x) (mfderiv (𝓡 4) (𝓡 4) (d.patchPD i) x a)
          (mfderiv (𝓡 4) (𝓡 4) (d.patchPD i) x b) = g.inner x a b := by
  refine exists_metric_of_isometric_atlas d.patchPD g
    (fun w => patch_cover d.hε d.hsrc d.hside d.hK d.hfr w) ?_
  intro i j x hx hxj a b
  have hS : x ∈ ((NeckDouble.patch d.hε d.hsrc d.hside d.hK d.hfr i).trans
      (NeckDouble.patch d.hε d.hsrc d.hside d.hK d.hfr j).symm).source := ⟨hx, hxj⟩
  have hSo := ((NeckDouble.patch d.hε d.hsrc d.hside d.hK d.hfr i).trans
      (NeckDouble.patch d.hε d.hsrc d.hside d.hK d.hfr j).symm).open_source
  rcases transition_eqOn d.hε d.hsrc d.hside d.hK d.hfr i j with hE | ⟨hE, hsub⟩
  · have hev : (fun y => (d.patchPD j).symm (d.patchPD i y)) =ᶠ[𝓝 x] id := by
      filter_upwards [hSo.mem_nhds hS] with y hy
      exact hE hy
    have hx' : (d.patchPD j).symm (d.patchPD i x) = x := hE hS
    rw [mfderiv_apply_of_eventuallyEq hev a, mfderiv_apply_of_eventuallyEq hev b, mfderiv_id, hx']
    rfl
  · have hev : (fun y => (d.patchPD j).symm (d.patchPD i y)) =ᶠ[𝓝 x] neckReflect (c := d.c) := by
      filter_upwards [hSo.mem_nhds hS] with y hy
      exact hE hy
    have hx' : (d.patchPD j).symm (d.patchPD i x) = neckReflect (c := d.c) x := hE hS
    rw [mfderiv_apply_of_eventuallyEq hev a, mfderiv_apply_of_eventuallyEq hev b, hx']
    exact neckReflect_isometry d.hsrc g h hiso (hsub hS) a b

end Metric

end NeckDouble

end IndexTheory
