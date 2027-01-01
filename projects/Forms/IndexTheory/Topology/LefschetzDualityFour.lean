import IndexTheory.Topology.BoundaryFundamentalClass
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeComparison
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CochainHomotopy
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ModuleHomologyConnecting
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeHomeomorphism
import DifferentialGeometry.Topology.Homology.Relative.SingularExcision
import IndexTheory.DeRham.SSetCupCommTwo

/-!
# Lefschetz duality for compact four-manifolds with boundary

Capping with an integral relative fundamental class gives a bijection
`H^k(M, ∂M; ℤ) → H_m(M; ℤ)` in every degree with `k + m = n + 1`. Capping with its boundary maps
`H^j(∂M; ℤ)` onto `H_m(∂M; ℤ)` for `m ≠ 0` (via the collar slab), and a four-lemma gives
surjectivity of the second Lefschetz map. In dimension four and degree two the real Lefschetz
pairing against the canonical real relative fundamental class has both radicals zero. Other
degrees of the real left radical are not proved here.
-/
noncomputable section

open Set TopologicalSpace
open DifferentialGeometry.Topology

namespace IndexTheory.Topology

section IntegralInjectivity

variable {E X : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X]

omit [T2Space X] in
/-- The identity map sends `A` into the complement of the image of any subset of `Aᶜ`. -/
theorem mapsTo_id_compl_image_val {A : Set X} (K : Set (Aᶜ : Set X)) :
    MapsTo (ContinuousMap.id X) A
      ((⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)) '' K)ᶜ := by
  rintro x hx ⟨y, _, hyx⟩
  have hy : (y : X) = x := hyx
  exact y.property (hy ▸ hx)

omit [T2Space X] in
private theorem cohomologyMap_comp_apply_eq {X' Y Y' Z : Type} [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace Z] (k : ℕ)
    (f : C(X', Y)) (g : C(Y, Z)) (f' : C(X', Y')) (g' : C(Y', Z))
    {A : Set X'} {B : Set Y} {B' : Set Y'} {D : Set Z}
    (hf : MapsTo f A B) (hg : MapsTo g B D) (hf' : MapsTo f' A B') (hg' : MapsTo g' B' D)
    (h : g.comp f = g'.comp f') (x : integralRelativeCohomology k D) :
    integralRelativeCohomologyMap k f hf (integralRelativeCohomologyMap k g hg x) =
      integralRelativeCohomologyMap k f' hf' (integralRelativeCohomologyMap k g' hg' x) := by
  have h1 := LinearMap.congr_fun (integralRelativeCohomologyMap_comp k f g hf hg) x
  have h2 := LinearMap.congr_fun (integralRelativeCohomologyMap_comp k f' g' hf' hg') x
  rw [LinearMap.comp_apply] at h1 h2
  rw [← h1, ← h2]
  have key : ∀ (F : C(X', Z)) (hF : MapsTo F A D) (hF' : MapsTo (g'.comp f') A D),
      F = g'.comp f' →
        integralRelativeCohomologyMap k F hF x = integralRelativeCohomologyMap k _ hF' x := by
    rintro F hF hF' rfl
    rfl
  exact key _ _ _ h

/-- **Integral Lefschetz injectivity.** Let `A ⊆ X` be closed with complement `U` charted on
`E`, and `μ ∈ H_{k+m}(X, A; ℤ)` a class whose image in `H_{k+m}(X, X ∖ p; ℤ)` generates it for
every `p ∉ A`. Suppose some compact `K₀ ⊆ U` has every class of `H^k(X, A; ℤ)` coming from
`H^k(X, X ∖ K₀; ℤ)`, and `H_m(U; ℤ) → H_m(X; ℤ)` is injective. Then capping with `μ` is
injective on `H^k(X, A; ℤ)`. -/
theorem injective_integralRelativeCohomologyCapToAbsolute_of_interior
    {A : Set X} (hA : IsClosed A) [ChartedSpace E (Aᶜ : Set X)]
    (k m : ℕ) (hkm : k + m = Module.finrank ℝ E)
    (μ : integralRelativeHomology (k + m) A)
    (hμ : ∀ (p : X) (hp : p ∉ A), Function.Bijective (fun z : ℤ => z •
      integralRelativeHomologyMap (k + m) (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) A ({p}ᶜ : Set X) from
          fun _x hx hxp => hp ((mem_singleton_iff.mp hxp) ▸ hx)) μ))
    (K₀ : Compacts (Aᶜ : Set X))
    (hK₀ : Function.Surjective (integralRelativeCohomologyMap k (ContinuousMap.id X)
      (mapsTo_id_compl_image_val (K₀ : Set (Aᶜ : Set X)))))
    (hinj : Function.Injective (integralSingularHomologyMap m
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Aᶜ : Set X), X)))) :
    Function.Injective (fun α : integralRelativeCohomology k A =>
      integralRelativeCohomologyCapToAbsolute A k m α μ) := by
  let U := (Aᶜ : Set X)
  let ι : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : Topology.IsOpenEmbedding ι := hA.isOpen_compl.isOpenEmbedding_subtypeVal
  let eK : ∀ K : Compacts U, integralRelativeHomology (k + m) (K : Set U)ᶜ ≃
      integralRelativeHomology (k + m) (ι '' (K : Set U))ᶜ := fun K =>
    Equiv.ofBijective _ (integralRelativeHomologyMap_bijective_of_isOpenEmbedding (k + m) ι hι K)
  let cU : ∀ K : Compacts U, integralRelativeHomology (k + m) (K : Set U)ᶜ := fun K =>
    (eK K).symm (integralRelativeHomologyMap (k + m) (ContinuousMap.id X)
      (mapsTo_id_compl_image_val (K : Set U)) μ)
  have heK : ∀ K, eK K (cU K) = integralRelativeHomologyMap (k + m) (ContinuousMap.id X)
      (mapsTo_id_compl_image_val (K : Set U)) μ := fun K => (eK K).apply_symm_apply _
  have hcU : ∀ (K L : Compacts U) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id U)
        (show (L : Set U)ᶜ ⊆ (K : Set U)ᶜ from compl_subset_compl.mpr h) (cU L) = cU K := by
    intro K L h
    apply (eK K).injective
    rw [heK K]
    change integralRelativeHomologyMap (k + m) ι _
        (integralRelativeHomologyMap (k + m) (ContinuousMap.id U) _ (cU L)) = _
    have h1 := LinearMap.congr_fun (integralRelativeHomologyMap_comp (k + m)
      (ContinuousMap.id U) ι (show MapsTo (ContinuousMap.id U) (L : Set U)ᶜ (K : Set U)ᶜ from
        compl_subset_compl.mpr h)
      (mapsTo_iff_image_subset.mpr (image_compl_subset hι.injective))) (cU L)
    have h2 := LinearMap.congr_fun (integralRelativeHomologyMap_comp (k + m) ι
      (ContinuousMap.id X)
      (mapsTo_iff_image_subset.mpr (image_compl_subset hι.injective))
      (show MapsTo (ContinuousMap.id X) (ι '' (L : Set U))ᶜ (ι '' (K : Set U))ᶜ from
        compl_subset_compl.mpr (image_mono h))) (cU L)
    rw [LinearMap.comp_apply] at h1 h2
    rw [← h1]
    erw [h2]
    change integralRelativeHomologyMap (k + m) (ContinuousMap.id X) _ (eK L (cU L)) = _
    rw [heK L]
    have h3 := LinearMap.congr_fun (integralRelativeHomologyMap_comp (k + m)
      (ContinuousMap.id X) (ContinuousMap.id X) (mapsTo_id_compl_image_val (L : Set U))
      (show MapsTo (ContinuousMap.id X) (ι '' (L : Set U))ᶜ (ι '' (K : Set U))ᶜ from
        compl_subset_compl.mpr (image_mono h))) μ
    rw [LinearMap.comp_apply] at h3
    rw [← h3]
    rfl
  have hpU : ∀ p : U, Function.Bijective (fun z : ℤ => z • cU {p}) := by
    intro p
    apply (integralRelativeHomology_generator_bijective_iff_of_isOpenEmbedding (k + m) ι hι p
      (cU {p}) _ rfl).mpr
    have hsing : MapsTo (ContinuousMap.id X) (ι '' ({p} : Set U))ᶜ ({ι p}ᶜ : Set X) := by
      intro x hx hxp
      exact hx ⟨p, rfl, (mem_singleton_iff.mp hxp).symm⟩
    have h1 := LinearMap.congr_fun (integralRelativeHomologyMap_comp (k + m) ι
      (ContinuousMap.id X)
      (mapsTo_iff_image_subset.mpr (image_compl_subset hι.injective)) hsing) (cU {p})
    rw [LinearMap.comp_apply] at h1
    erw [h1]
    change Function.Bijective (fun z : ℤ => z • integralRelativeHomologyMap (k + m)
      (ContinuousMap.id X) hsing (eK {p} (cU {p})))
    rw [heK {p}]
    have h2 := LinearMap.congr_fun (integralRelativeHomologyMap_comp (k + m)
      (ContinuousMap.id X) (ContinuousMap.id X) (mapsTo_id_compl_image_val ({p} : Set U)) hsing) μ
    rw [LinearMap.comp_apply] at h2
    rw [← h2]
    exact hμ (ι p) p.property
  obtain ⟨D, ⟨hD, hDbij⟩, -⟩ :=
    exists_unique_integralCompactlySupportedCohomology_cap_bijective_of_chartedSpace
      (E := E) (X := U) k m hkm cU hcU hpU
  -- cap of a class pulled back along the identity from `(X, X ∖ K)`
  have hcapK : ∀ (K : Compacts U) (β : integralRelativeCohomology k (ι '' (K : Set U))ᶜ),
      integralSingularHomologyMap m ι
          (integralRelativeCohomologyCapToAbsolute (K : Set U)ᶜ k m
            (integralRelativeCohomologyMap k ι
              (mapsTo_iff_image_subset.mpr (image_compl_subset hι.injective)) β) (cU K)) =
        integralRelativeCohomologyCapToAbsolute A k m
          (integralRelativeCohomologyMap k (ContinuousMap.id X)
            (mapsTo_id_compl_image_val (K : Set U)) β) μ := by
    intro K β
    have hnat1 := integralRelativeCohomologyCapToAbsolute_natural k m (ContinuousMap.id X)
      (mapsTo_id_compl_image_val (K : Set U)) β μ
    rw [integralSingularHomologyMap_id, LinearMap.id_apply] at hnat1
    rw [hnat1, ← heK K]
    exact integralRelativeCohomologyCapToAbsolute_natural k m ι
      (mapsTo_iff_image_subset.mpr (image_compl_subset hι.injective)) β (cU K)
  suffices hker : ∀ α : integralRelativeCohomology k A,
      integralRelativeCohomologyCapToAbsolute A k m α μ = 0 → α = 0 by
    intro α α' h
    refine sub_eq_zero.mp (hker (α - α') ?_)
    rw [map_sub, LinearMap.sub_apply]
    exact sub_eq_zero.mpr h
  intro α hα
  obtain ⟨β, rfl⟩ := hK₀ α
  let γ := integralRelativeCohomologyMap k ι
    (mapsTo_iff_image_subset.mpr (image_compl_subset hι.injective)) β
  have hγ0 : integralRelativeCohomologyCapToAbsolute (K₀ : Set U)ᶜ k m γ (cU K₀) = 0 := by
    apply hinj
    rw [map_zero]
    exact (hcapK K₀ β).trans hα
  have hξ : integralRelativeToCompactlySupportedCohomology k K₀ γ = 0 := by
    apply hDbij.1
    rw [map_zero, hD]
    exact hγ0
  obtain ⟨L, hKL, hL⟩ := (integralRelativeToCompactlySupportedCohomology_eq_zero_iff k K₀ γ).mp hξ
  have hLX : MapsTo (ContinuousMap.id X) (ι '' (L : Set U))ᶜ (ι '' (K₀ : Set U))ᶜ :=
    compl_subset_compl.mpr (image_mono hKL)
  have hβL : integralRelativeCohomologyMap k (ContinuousMap.id X) hLX β = 0 := by
    apply (integralRelativeCohomologyMap_bijective_of_isOpenEmbedding k ι hι L).1
    rw [map_zero, ← hL]
    exact cohomologyMap_comp_apply_eq k ι (ContinuousMap.id X) (ContinuousMap.id U) ι _ _ _ _
      rfl β
  have h := LinearMap.congr_fun (integralRelativeCohomologyMap_comp k (ContinuousMap.id X)
    (ContinuousMap.id X) (mapsTo_id_compl_image_val (L : Set U)) hLX) β
  rw [LinearMap.comp_apply, hβL, map_zero] at h
  exact h

end IntegralInjectivity

end IndexTheory.Topology


namespace IndexTheory.Topology

open Set Function _root_.Topology
open DifferentialGeometry.Topology

section CollarDeformation

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (r : C(X, ℝ)) {a : ℝ}
  (c : C(Y × Icc (0 : ℝ) a, X)) (hc : IsEmbedding c)

private theorem pushMem {b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (t : unitInterval)
    (q : Icc (0 : ℝ) a) : max q.val (t.val * b) ∈ Icc (0 : ℝ) a := by
  have ht0 := t.property.1
  have ht1 := t.property.2
  refine ⟨le_max_of_le_left q.property.1, max_le q.property.2 ?_⟩
  nlinarith

open Classical in
/-- Push the collar coordinate up to at least `t * b`; points outside the collar are fixed. -/
private def pushMap {b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (p : unitInterval × X) : X :=
  if hx : p.2 ∈ range c then
    c ((hc.toHomeomorph.symm ⟨p.2, hx⟩).1,
      ⟨max (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val (p.1.val * b),
        pushMem hb0 hba p.1 (hc.toHomeomorph.symm ⟨p.2, hx⟩).2⟩)
  else p.2

private theorem collarApplySymm (x : X) (hx : x ∈ range c) :
    c (hc.toHomeomorph.symm ⟨x, hx⟩) = x :=
  congrArg Subtype.val (hc.toHomeomorph.apply_symm_apply ⟨x, hx⟩)

variable (hr : ∀ q, r (c q) = q.2.val)
include hr

private theorem pushMap_eq_self {b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (p : unitInterval × X)
    (hx : p.2 ∈ range c) (hle : p.1.val * b ≤ r p.2) : pushMap c hc hb0 hba p = p.2 := by
  simp only [pushMap, dite_eq_left hx]
  have hs : (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val = r p.2 := by
    rw [← hr, collarApplySymm c hc p.2 hx]
  have hq : ((hc.toHomeomorph.symm ⟨p.2, hx⟩).1,
      (⟨max (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val (p.1.val * b),
        pushMem hb0 hba p.1 (hc.toHomeomorph.symm ⟨p.2, hx⟩).2⟩ : Icc (0 : ℝ) a)) =
      hc.toHomeomorph.symm ⟨p.2, hx⟩ := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change max (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val (p.1.val * b) =
      (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val
    rw [hs]
    exact max_eq_left hle
  rw [hq, collarApplySymm c hc p.2 hx]

private theorem pushMap_height {b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (p : unitInterval × X)
    (hx : p.2 ∈ range c) : r (pushMap c hc hb0 hba p) = max (r p.2) (p.1.val * b) := by
  simp only [pushMap, dite_eq_left hx]
  rw [hr]
  change max (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val (p.1.val * b) = _
  rw [← hr, collarApplySymm c hc p.2 hx]

include hc in
/-- A collar gives a deformation of the identity, never decreasing the height `r`, into the
superlevel set `{b ≤ r}`. -/
theorem exists_collar_deformation (hrange : range c = {x | r x ≤ a})
    (hn : ∀ x, 0 ≤ r x) {b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) :
    ∃ H : C(unitInterval × X, X), (∀ x, H (0, x) = x) ∧ (∀ x, b ≤ r (H (1, x))) ∧
      ∀ t x, r x ≤ r (H (t, x)) := by
  have hcont : Continuous (pushMap c hc hb0 hba) := by
    rw [← continuousOn_univ]
    have hcover : (univ ×ˢ {x | r x ≤ a} ∪ univ ×ˢ {x | a ≤ r x} : Set (unitInterval × X)) =
        univ := by
      apply eq_univ_of_forall
      rintro ⟨t, x⟩
      rcases le_total (r x) a with h | h
      · exact Or.inl ⟨mem_univ _, h⟩
      · exact Or.inr ⟨mem_univ _, h⟩
    rw [← hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_univ.prod (isClosed_le r.continuous continuous_const))
      (isClosed_univ.prod (isClosed_le continuous_const r.continuous))
    · rw [← hrange, continuousOn_iff_continuous_domRestrict]
      have heq : (univ ×ˢ range c).domRestrict (pushMap c hc hb0 hba) =
          fun p => c ((hc.toHomeomorph.symm ⟨p.val.2, p.property.2⟩).1,
            ⟨max (hc.toHomeomorph.symm ⟨p.val.2, p.property.2⟩).2.val (p.val.1.val * b),
              pushMem hb0 hba p.val.1 (hc.toHomeomorph.symm ⟨p.val.2, p.property.2⟩).2⟩) := by
        funext p
        simp only [domRestrict_apply, pushMap, dite_eq_left p.property.2]
      rw [heq]
      have hw : Continuous fun p : (univ ×ˢ range c : Set (unitInterval × X)) =>
          hc.toHomeomorph.symm ⟨p.val.2, p.property.2⟩ :=
        hc.toHomeomorph.symm.continuous.comp
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      refine c.continuous.comp ((continuous_fst.comp hw).prodMk (Continuous.subtype_mk ?_ _))
      exact (continuous_subtype_val.comp (continuous_snd.comp hw)).max
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).mul
          continuous_const)
    · refine continuous_snd.continuousOn.congr ?_
      rintro ⟨t, x⟩ ⟨_, hx⟩
      change a ≤ r x at hx
      by_cases hxc : x ∈ range c
      · refine pushMap_eq_self r c hc hr hb0 hba (t, x) hxc ?_
        have ht1 := t.property.2
        have ht0 := t.property.1
        change t.val * b ≤ r x
        nlinarith
      · simp only [pushMap, dite_eq_right hxc]
  refine ⟨⟨pushMap c hc hb0 hba, hcont⟩, fun x => ?_, fun x => ?_, fun t x => ?_⟩
  · change pushMap c hc hb0 hba (0, x) = x
    by_cases hxc : x ∈ range c
    · refine pushMap_eq_self r c hc hr hb0 hba (0, x) hxc ?_
      change (0 : ℝ) * b ≤ r x
      rw [zero_mul]
      exact hn x
    · simp only [pushMap, dite_eq_right hxc]
  · change b ≤ r (pushMap c hc hb0 hba (1, x))
    by_cases hxc : x ∈ range c
    · rw [pushMap_height r c hc hr hb0 hba (1, x) hxc]
      change b ≤ max (r x) (1 * b)
      rw [one_mul]
      exact le_max_right _ _
    · simp only [pushMap, dite_eq_right hxc]
      have hx : ¬ r x ≤ a := fun h => hxc (by rw [hrange]; exact h)
      linarith
  · change r x ≤ r (pushMap c hc hb0 hba (t, x))
    by_cases hxc : x ∈ range c
    · rw [pushMap_height r c hc hr hb0 hba (t, x) hxc]
      exact le_max_left _ _
    · simp only [pushMap, dite_eq_right hxc]
      exact le_rfl

end CollarDeformation

/-- If a deformation of the identity of `X` keeps an open set `U` inside `U` and ends inside
`U`, then `H_m(U; ℤ) → H_m(X; ℤ)` is injective. -/
theorem injective_integralSingularHomologyMap_of_deformation {X : Type} [TopologicalSpace X]
    (U : Set X) (H : C(unitInterval × X, X)) (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) ∈ U)
    (hU : ∀ t, ∀ x ∈ U, H (t, x) ∈ U) (m : ℕ) :
    Function.Injective (integralSingularHomologyMap m
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))) := by
  let ι : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(X, U) := ⟨fun x => ⟨H (1, x), h1 x⟩,
    (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hhom : (ContinuousMap.id U).Homotopic (g.comp ι) :=
    ⟨{ toFun := fun p => ⟨H (p.1, p.2.val), hU p.1 p.2.val p.2.property⟩
       continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
       map_zero_left := fun x => Subtype.ext (h0 x.val)
       map_one_left := fun _ => rfl }⟩
  have hleft : ∀ z, integralSingularHomologyMap m g (integralSingularHomologyMap m ι z) = z := by
    intro z
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp,
      ← integralSingularHomologyMap_homotopic m hhom, integralSingularHomologyMap_id,
      LinearMap.id_apply]
  exact Function.LeftInverse.injective hleft

end IndexTheory.Topology

namespace IndexTheory.DeRham

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff

section ManifoldLefschetzDuality

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]

/-- **Integral Lefschetz duality on a compact manifold with boundary.** Let
`μ ∈ H_{k+m}(M, ∂M; ℤ)` (`k + m = dim M`) generate the local homology at every interior point.
Then capping with `μ` is a bijection `H^k(M, ∂M; ℤ) ≃ H_m(M; ℤ)`. -/
theorem bijective_integralRelativeCohomologyCapToAbsolute_boundary (k m : ℕ)
    (hkm : k + m = n + 1) (μ : integralRelativeHomology (k + m) ((𝓡∂ (n + 1)).boundary M))
    (hgen : ∀ (p : M) (hp : p ∉ (𝓡∂ (n + 1)).boundary M), Function.Bijective (fun z : ℤ => z •
      integralRelativeHomologyMap (k + m) (ContinuousMap.id M)
        (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) ({p}ᶜ : Set M) from
          fun _x hx hxp => hp ((mem_singleton_iff.mp hxp) ▸ hx)) μ)) :
    Function.Bijective (fun α : integralRelativeCohomology k ((𝓡∂ (n + 1)).boundary M) =>
      integralRelativeCohomologyCapToAbsolute _ k m α μ) := by
  let _ := boundaryComplChartedSpace (n := n) (M := M)
  have hA : IsClosed ((𝓡∂ (n + 1)).boundary M) := (𝓡∂ (n + 1)).isClosed_boundary (n := ∞) (by simp)
  have hkm' : k + m = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin]
    exact hkm
  obtain ⟨r, hrn, hrzero, a, ha, c', hc', _, hcr, hrange⟩ :=
    IndexTheory.Topology.exists_definingFunction_boundary_collar (n := n) (M := M)
  have hrA : ∀ x, x ∈ (𝓡∂ (n + 1)).boundary M ↔ r x = 0 := fun x => (hrzero x).symm
  have hU : ∀ x, x ∈ (((𝓡∂ (n + 1)).boundary M)ᶜ : Set M) ↔ 0 < r x := by
    intro x
    rw [mem_compl_iff, hrA x]
    exact ⟨fun h => lt_of_le_of_ne (hrn x) (Ne.symm h), fun h => h.ne'⟩
  -- surjectivity (already known)
  obtain ⟨f, hf, hfa⟩ := IndexTheory.Topology.exists_homotopic_id_superlevel r c'
    hc'.isEmbedding hcr hrange hrn ha.le le_rfl
  have hfU : ∀ x, f x ∈ (((𝓡∂ (n + 1)).boundary M)ᶜ : Set M) := fun x => (hU _).mpr (lt_of_lt_of_le ha (hfa x))
  have hsurj := IndexTheory.Topology.surjective_integralRelativeCohomologyCapToAbsolute_of_interior
    (E := EuclideanSpace ℝ (Fin (n + 1))) hA k m hkm' μ hgen
    (IndexTheory.Topology.surjective_integralSingularHomologyMap_of_homotopic _ f hf hfU m)
  refine ⟨?_, hsurj⟩
  -- injectivity
  obtain ⟨H, h0, h1, hmono⟩ := IndexTheory.Topology.exists_collar_deformation r c'
    hc'.isEmbedding hcr hrange hrn ha.le le_rfl
  have hinj := IndexTheory.Topology.injective_integralSingularHomologyMap_of_deformation
    (((𝓡∂ (n + 1)).boundary M)ᶜ : Set M) H h0 (fun x => (hU _).mpr (lt_of_lt_of_le ha (h1 x)))
    (fun t x hx => (hU _).mpr (lt_of_lt_of_le ((hU x).mp hx) (hmono t x))) m
  have hcpt : ∀ b : ℝ, 0 < b → IsCompact {x | b ≤ r x} := fun b _ =>
    (isClosed_le continuous_const r.continuous).isCompact
  let K₀ := IndexTheory.Topology.superlevelCompacts r hrA hcpt a ha
  have himg := IndexTheory.Topology.image_superlevelCompacts r hrA hcpt a ha
  have hset : ((⟨Subtype.val, continuous_subtype_val⟩ : C((((𝓡∂ (n + 1)).boundary M)ᶜ : Set M), M)) ''
      (K₀ : Set (((𝓡∂ (n + 1)).boundary M)ᶜ : Set M)))ᶜ = {x | r x < a} := by
    rw [himg]
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, not_le]
  obtain ⟨e, he⟩ := IndexTheory.Topology.exists_homotopyEquiv_zero_level_sublevel r c'
    hc'.isEmbedding hcr hrange hrn hrA ha le_rfl
  have hbij : ∀ (hB : MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) {x | r x < a}),
      Function.Bijective (integralRelativeCohomologyMap k (ContinuousMap.id M) hB) := by
    intro hB
    refine integralRelativeCohomologyMap_bijective_of_absolute_and_subspace _ hB
      (fun j => ?_) (fun j => ?_) k
    · rw [integralSingularCohomologyMap_id]
      exact Function.bijective_id
    · have heq : singularPairRestriction (ContinuousMap.id M) hB = ⟨e, e.continuous⟩ := by
        ext x
        exact (he x).symm
      rw [heq]
      exact integralSingularCohomologyMap_bijective_of_homotopyEquiv e j
  have key : ∀ (B : Set M) (hB : MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) B), B = {x | r x < a} →
      Function.Surjective (integralRelativeCohomologyMap k (ContinuousMap.id M) hB) := by
    rintro B hB rfl
    exact (hbij hB).2
  exact IndexTheory.Topology.injective_integralRelativeCohomologyCapToAbsolute_of_interior
    (E := EuclideanSpace ℝ (Fin (n + 1))) hA k m hkm' μ hgen K₀
    (key _ _ hset) hinj

end ManifoldLefschetzDuality

end IndexTheory.DeRham

end

noncomputable section

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry.Topology

namespace IndexTheory.Topology

section SecondForm

variable {X : Type} [TopologicalSpace X]

private theorem capCocycleBoundarySigned (k m : ℕ)
    (φ : integralSingularCochain k X) (hφ : integralSingularCoboundary X k (k + 1) φ = 0)
    (b : (integralSingularChains X).X (k + m + 1)) :
    (-1 : ℤ) ^ k • integralSingularCapProduct k m φ
        ((integralSingularChains X).d (k + m + 1) (k + m) b) =
      (integralSingularChains X).d (m + 1) m (integralSingularCapProduct k (m + 1) φ b) := by
  have h := LinearMap.congr_fun (integralSingularCapProduct_boundary k m φ) b
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at h
  have heval := map_zsmul
    (LinearMap.applyₗ (R := ℤ) (M₂ := (integralSingularChains X).X m) b)
    ((-1 : ℤ) ^ k) (((integralSingularChains X).d (m + 1) m).hom.comp
      (integralSingularCapProduct k (m + 1) φ))
  rw [hφ, map_zero, LinearMap.zero_apply, zero_add] at h
  have hp : integralSingularCapProduct k m φ
      ((integralSingularChains X).d (k + m + 1) (k + m) b) =
      (-1 : ℤ) ^ k • (integralSingularChains X).d (m + 1) m
        (integralSingularCapProduct k (m + 1) φ b) := h.trans heval
  rcases Nat.even_or_odd k with hk | hk
  · simpa only [hk.neg_one_pow, one_zsmul] using hp
  · simpa only [hk.neg_one_pow, neg_one_zsmul, neg_neg] using congrArg Neg.neg hp

private theorem connectingCocycleClosed (k : ℕ)
    (φ : LinearMap.ker ((integralSingularCochains X).sc k).g.hom) :
    integralSingularCoboundary X k (k + 1) φ.val = 0 := by
  have h := φ.property
  change integralSingularCoboundary X k ((ComplexShape.up ℕ).next k) φ.val = 0 at h
  rwa [CochainComplex.next] at h

private theorem capProduct_connecting (A : Set X) (k m : ℕ)
    (α : integralSingularCohomology k X) (c : integralRelativeHomology (k + (m + 1)) A) :
    integralRelativeConnecting m A (integralRelativeCohomologyCapProduct A k (m + 1) α c) =
      (-1 : ℤ) ^ k • integralSingularCohomologyCapProduct k m
        (integralSingularCohomologyMap k (singularSubspaceInclusion A) α)
        (integralRelativeConnecting (k + m) A c) := by
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains X).sc k) α
  obtain ⟨c, rfl⟩ := moduleHomologyClass_surjective ((integralRelativeChains A).sc (k + (m + 1))) c
  obtain ⟨b, a, hb, ha⟩ := exists_moduleCycle_connecting_lifts
    (integralRelativeChainSequence_shortExact A) (k + m + 1) (k + m) (by simp) c
  let P := (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) k).map
    (integralSingularCochainMap (singularSubspaceInclusion A))
  let ψ := moduleCycleMap P φ
  let ac := integralSingularCapCycleMap k m ψ.val (connectingCocycleClosed k ψ) a
  let bc := integralSingularCapProduct k (m + 1) φ.val b
  let cc := integralRelativeCapCycleMap A k (m + 1) φ c
  have hφ : integralSingularCohomologyMap k (singularSubspaceInclusion A)
      (moduleHomologyClass ((integralSingularCochains X).sc k) φ) =
      moduleHomologyClass ((integralSingularCochains A).sc k) ψ :=
    moduleHomologyClass_map P φ
  have hδ : integralRelativeConnecting (k + m) A
      (moduleHomologyClass ((integralRelativeChains A).sc (k + (m + 1))) c) =
      moduleHomologyClass ((integralSingularChains A).sc (k + m)) a :=
    moduleHomologyClass_connecting (integralRelativeChainSequence_shortExact A)
      (k + m + 1) (k + m) (by simp) c b hb a ha
  have hbc : (integralRelativeChainSequence A).g.f (m + 1) bc = cc.val := by
    dsimp only [bc, cc]
    rw [integralRelativeCapCycleMap_apply]
    exact (integralRelativeCapProduct_π A k (m + 1) φ.val b).symm.trans
      (congrArg (integralRelativeCapProduct A k (m + 1) φ.val) hb)
  have hnatural : (integralSingularChainMap (singularSubspaceInclusion A)).f m ac.val =
      integralSingularCapProduct k m φ.val
        ((integralSingularChainMap (singularSubspaceInclusion A)).f (k + m) a.val) := by
    exact congrArg (fun L : (integralSingularChains A).X (k + m) →ₗ[ℤ]
      (integralSingularChains X).X m => L a.val)
      (integralSingularCapProduct_natural k m (singularSubspaceInclusion A) φ.val)
  have hac : (integralRelativeChainSequence A).f.f m ((-1 : ℤ) ^ k • ac).val =
      (integralSingularChains X).d (m + 1) m bc := by
    change (integralSingularChainMap (singularSubspaceInclusion A)).f m
      ((-1 : ℤ) ^ k • ac.val) = _
    erw [map_zsmul, hnatural, ha]
    exact capCocycleBoundarySigned k m φ.val (connectingCocycleClosed k φ) b
  have hδcap : integralRelativeConnecting m A
      (moduleHomologyClass ((integralRelativeChains A).sc (m + 1)) cc) =
      moduleHomologyClass ((integralSingularChains A).sc m) ((-1 : ℤ) ^ k • ac) :=
    moduleHomologyClass_connecting (integralRelativeChainSequence_shortExact A) (m + 1) m (by simp) cc bc hbc
      ((-1 : ℤ) ^ k • ac) hac
  rw [hφ, hδ]
  erw [integralRelativeCohomologyCapProduct_class, integralSingularCohomologyCapProduct_class]
  exact hδcap.trans (map_zsmul (moduleHomologyClass ((integralSingularChains A).sc m))
    ((-1 : ℤ) ^ k) ac)


/-- **Lefschetz duality, second form, from the first form and duality on the subspace (four
lemma).** Let `μ ∈ H_{m+k+1}(X, A; ℤ)`. If capping with `μ` maps `H^m(X, A)` onto `H_{k+1}(X)`
and is injective on `H^{m+1}(X, A)`, and capping with `∂μ ∈ H_{m+k}(A)` maps `H^m(A)` onto
`H_k(A)`, then capping with `μ` maps `H^m(X)` onto `H_{k+1}(X, A)`. -/
theorem surjective_integralRelativeCohomologyCapProduct_of_ladder (A : Set X) (m k : ℕ)
    (μ : integralRelativeHomology (m + k + 1) A)
    (hΦ : Function.Surjective (fun α : integralRelativeCohomology m A =>
      integralRelativeCohomologyCapToAbsolute A m (k + 1) α μ))
    (hΦ' : Function.Injective (fun α : integralRelativeCohomology (m + 1) A =>
      integralRelativeCohomologyCapToAbsolute A (m + 1) k α
        ((eqToHom (congrArg (fun j => integralRelativeHomology j A)
          (show m + k + 1 = (m + 1) + k by omega))) μ)))
    (hΘ : Function.Surjective (fun z : integralSingularCohomology m A =>
      integralSingularCohomologyCapProduct m k z (integralRelativeConnecting (m + k) A μ))) :
    Function.Surjective (fun β : integralSingularCohomology m X =>
      integralRelativeCohomologyCapProduct A m (k + 1) β μ) := by
  intro w
  obtain ⟨z, hz⟩ := hΘ (integralRelativeConnecting k A w)
  have hz' : integralSingularCohomologyCapProduct m k z (integralRelativeConnecting (m + k) A μ) =
      integralRelativeConnecting k A w := hz
  -- the coboundary of `z` vanishes
  have hδ : integralRelativeCohomologyConnecting m A z = 0 := by
    apply hΦ'
    have h3 := integralRelativeCohomologyCapToAbsolute_connecting A m k z μ
    change integralRelativeCohomologyCapToAbsolute A (m + 1) k
        (integralRelativeCohomologyConnecting m A z) _ =
      integralRelativeCohomologyCapToAbsolute A (m + 1) k 0 _
    rw [h3, hz', (integralRelative_exact_subspace k A).apply_apply_eq_zero, map_zero,
      LinearMap.zero_apply]
  obtain ⟨y, hy⟩ := (integralRelativeCohomology_exact_subspace m A z).mp hδ
  -- compare boundaries
  have h2 := capProduct_connecting A m k y μ
  rw [hy, hz'] at h2
  have hker : integralRelativeConnecting k A
      (w - integralRelativeCohomologyCapProduct A m (k + 1) ((-1 : ℤ) ^ m • y) μ) = 0 := by
    have hΨ : integralRelativeCohomologyCapProduct A m (k + 1) ((-1 : ℤ) ^ m • y) μ =
        (-1 : ℤ) ^ m • integralRelativeCohomologyCapProduct A m (k + 1) y μ := by
      rw [map_zsmul]
      rfl
    rw [map_sub, hΨ, map_zsmul, h2, smul_smul,
      ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, sub_self]
  obtain ⟨v, hv⟩ := (integralRelative_exact_relative k A _).mp hker
  obtain ⟨u, rfl⟩ := hΦ v
  refine ⟨(-1 : ℤ) ^ m • y + integralRelativeToAbsoluteCohomology m A u, ?_⟩
  have h1 := integralRelativeCohomologyCapToAbsolute_project A m (k + 1) u μ
  change integralRelativeCohomologyCapProduct A m (k + 1)
    ((-1 : ℤ) ^ m • y + integralRelativeToAbsoluteCohomology m A u) μ = w
  rw [map_add, LinearMap.add_apply, ← h1]
  rw [hv]
  abel

end SecondForm

end IndexTheory.Topology

end

noncomputable section

open CategoryTheory
open DifferentialGeometry.Topology DifferentialGeometry.Topology.SingularPair
open scoped Simplicial

namespace IndexTheory.DeRham

section HamelCopies

variable {X : SSet.{0}}

/-- The Hamel basis of `ℝ` over `ℚ`. -/
private abbrev hamelB : Module.Basis (Module.Basis.ofVectorSpaceIndex ℚ ℝ) ℚ ℝ :=
  Module.Basis.ofVectorSpace ℚ ℝ

/-- The `i`-th rational Hamel coordinate, as an additive map `ℝ → ℝ`. -/
private def hamelC (i : Module.Basis.ofVectorSpaceIndex ℚ ℝ) : ℝ →+ ℝ :=
  (algebraMap ℚ ℝ).toAddMonoidHom.comp
    ((Finsupp.lapply i).comp hamelB.repr.toLinearMap).toAddMonoidHom

private theorem hamelC_apply (i : Module.Basis.ofVectorSpaceIndex ℚ ℝ) (x : ℝ) :
    hamelC i x = ((hamelB.repr x i : ℚ) : ℝ) := rfl

private theorem sum_hamelC (x : ℝ) (S : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℝ))
    (hS : (hamelB.repr x).support ⊆ S) :
    ∑ i ∈ S, hamelB i * hamelC i x = x := by
  have h := hamelB.linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hS _
    (fun i _ => zero_smul ℚ (hamelB i))] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hamelC_apply, Rat.smul_def, mul_comm]

private theorem exists_hamelDecomp {k : ℕ} (z : (ssetChains X).X k) :
    ∃ S : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℝ),
      z = ∑ i ∈ S, hamelB i • ssetChainCoeffMap (hamelC i) k z := by
  let S := (ssetChainRepr X k z).support.biUnion
    (fun σ => (hamelB.repr (ssetChainRepr X k z σ)).support)
  refine ⟨S, (ssetChainRepr X k).injective ?_⟩
  ext σ
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, ssetChainRepr_ssetChainCoeffMap]
  refine (sum_hamelC _ S ?_).symm
  by_cases hσ : σ ∈ (ssetChainRepr X k z).support
  · exact Finset.subset_biUnion_of_mem
      (fun σ => (hamelB.repr (ssetChainRepr X k z σ)).support) hσ
  · rw [Finsupp.notMem_support_iff.mp hσ, map_zero, Finsupp.support_zero]
    exact Finset.empty_subset _

private theorem exists_intMultiple {k : ℕ} (z : (ssetChains X).X k)
    (i : Module.Basis.ofVectorSpaceIndex ℚ ℝ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ σ, ∃ n : ℤ,
      ssetChainRepr X k ((N : ℝ) • ssetChainCoeffMap (hamelC i) k z) σ = n := by
  let q : X _⦋k⦌ → ℚ := fun σ => hamelB.repr (ssetChainRepr X k z σ) i
  let N : ℕ := ∏ σ ∈ (ssetChainRepr X k z).support, (q σ).den
  refine ⟨N, Finset.prod_ne_zero_iff.mpr fun σ _ => (q σ).den_nz, fun σ => ?_⟩
  rw [map_smul, Finsupp.smul_apply, ssetChainRepr_ssetChainCoeffMap, hamelC_apply,
    smul_eq_mul]
  by_cases hσ : σ ∈ (ssetChainRepr X k z).support
  · obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun σ => (q σ).den) hσ
    refine ⟨m * (q σ).num, ?_⟩
    change (N : ℝ) * ((q σ : ℚ) : ℝ) = _
    rw [show N = (q σ).den * m from hm]
    have hq : ((q σ : ℚ) : ℝ) * ((q σ).den : ℝ) = (q σ).num := by
      exact_mod_cast Rat.mul_den_eq_num (q σ)
    push_cast
    calc ((q σ).den : ℝ) * (m : ℝ) * ((q σ : ℚ) : ℝ)
        = (m : ℝ) * (((q σ : ℚ) : ℝ) * ((q σ).den : ℝ)) := by ring
      _ = (m : ℝ) * ((q σ).num : ℝ) := by rw [hq]
  · refine ⟨0, ?_⟩
    rw [Finsupp.notMem_support_iff.mp hσ, map_zero, Finsupp.zero_apply]
    simp

end HamelCopies

section RelativeDetection

variable {T : Type} [TopologicalSpace T]

private theorem chainπ_d_eq_zero (P : SSetPair.{0}) (j : ℕ) (x : (ssetChains P.right).X (j + 1))
    (hx : (P.chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) x ∈
      complexCycles (P.chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1)) :
    (P.chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f j
      ((ssetChains P.right).d (j + 1) j x) = 0 := by
  rw [mem_complexCycles_succ] at hx
  have hc := congrArg (fun F => F x) (congrArg ModuleCat.Hom.hom
    ((P.chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).comm (j + 1) j))
  change (P.chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))).d (j + 1) j
      ((P.chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) x) =
    (P.chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f j ((ssetChains P.right).d (j + 1) j x)
    at hc
  rw [← hc]
  exact hx

/-- **Integer cycles detect real relative cohomology.** A real relative class of `(T, A)` that
pairs to zero with the real class of every integral relative cycle is zero. -/
theorem ssetRelativeCohomology_eq_zero_of_integral_cycles (A : Set T) (j : ℕ)
    (x : ssetRelativeCohomology (pair (TopCat.of T) A) (j + 1))
    (h : ∀ (vZ : (integralSingularChains T).X (j + 1))
      (aZ : (integralSingularChains (A : Set T)).X j),
      (integralSingularChains T).d (j + 1) j vZ =
        (integralSingularChainMap (singularSubspaceInclusion A)).f j aZ →
      ∀ (hcyc : ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
          (intChainToReal (j + 1) vZ) ∈
        complexCycles ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ)))
          (j + 1)),
      ssetRelativeKroneckerPairing _ (j + 1) x (complexCycleClass _ (j + 1) ⟨_, hcyc⟩) = 0) :
    x = 0 := by
  apply ssetRelativeKroneckerPairing_injective
  rw [map_zero]
  refine LinearMap.ext fun y => ?_
  rw [LinearMap.zero_apply]
  obtain ⟨z, rfl⟩ := complexCycleClass_surjective _ (j + 1) y
  obtain ⟨w₀, hw₀⟩ := (ModuleCat.epi_iff_surjective
    (((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1))).mp
      inferInstance z.val
  let w : (ssetChains (TopCat.toSSet.obj (TopCat.of T))).X (j + 1) := w₀
  have hw : ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) w =
      z.val := hw₀
  have hwz : ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) w ∈
      complexCycles ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1) :=
    hw ▸ z.property
  have hz : z = ⟨_, hwz⟩ := Subtype.ext hw.symm
  obtain ⟨a₀, ha₀⟩ := exists_chainComplexMap_of_chainComplexπ_eq_zero (pair (TopCat.of T) A) j _
    (chainπ_d_eq_zero _ j w hwz)
  let a : (ssetChains (TopCat.toSSet.obj (TopCat.of (A : Set T)))).X j := a₀
  have ha : (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion A)))
      (ModuleCat.of ℝ (ULift.{0} ℝ))).f j a =
      (ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (j + 1) j w := ha₀
  obtain ⟨S, hS⟩ := exists_hamelDecomp w
  have hcyc : ∀ k, ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f
      (j + 1) (ssetChainCoeffMap (hamelC k) (j + 1) w) ∈
      complexCycles ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ)))
        (j + 1) := by
    intro k
    rw [mem_complexCycles_succ]
    have hc := congrArg (fun F => F (ssetChainCoeffMap (hamelC k) (j + 1) w))
      (congrArg ModuleCat.Hom.hom
        (((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).comm (j + 1) j))
    change (((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))).d (j + 1) j)
        (((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
          (ssetChainCoeffMap (hamelC k) (j + 1) w)) =
      ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f j
        ((ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (j + 1) j
          (ssetChainCoeffMap (hamelC k) (j + 1) w)) at hc
    rw [hc]
    erw [ssetChains_d_ssetChainCoeffMap, ← ha, ssetChainCoeffMap_chainComplexMap]
    exact congrArg (fun F => F (ssetChainCoeffMap (hamelC k) j a)) (congrArg
      ModuleCat.Hom.hom ((pair (TopCat.of T) A).chainComplex_condition_f
        (ModuleCat.of ℝ (ULift.{0} ℝ)) j))
  have hsum : (⟨_, hwz⟩ : complexCycles ((pair (TopCat.of T) A).chainComplex
      (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1)) =
      ∑ k ∈ S, hamelB k • (⟨_, hcyc k⟩ : complexCycles ((pair (TopCat.of T) A).chainComplex
        (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1)) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    conv_lhs => rw [hS]
    erw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by erw [map_smul]; rfl
  rw [hz, hsum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, map_smul]
  -- each rational component pairs to zero
  have hva : (SSet.chainComplexMap (TopCat.toSSet.map
      (TopCat.ofHom (singularSubspaceInclusion A))) (ModuleCat.of ℝ (ULift.{0} ℝ))).f j
        (ssetChainCoeffMap (hamelC k) j a) =
      (ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (j + 1) j
        (ssetChainCoeffMap (hamelC k) (j + 1) w) := by
    rw [ssetChains_d_ssetChainCoeffMap, ← ha, ssetChainCoeffMap_chainComplexMap]
  obtain ⟨N, hN, vZ, aZ, hvZ, -, hd⟩ := exists_integral_lift_of_rational A j _ _ hva
    (exists_intMultiple w k) (exists_intMultiple a k)
  have hcycZ : ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
      (intChainToReal (j + 1) vZ) ∈
      complexCycles ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ)))
        (j + 1) := by
    rw [hvZ]
    erw [map_smul]
    exact Submodule.smul_mem _ _ (hcyc k)
  have h0 := h vZ aZ hd hcycZ
  have hscale : (⟨_, hcycZ⟩ : complexCycles ((pair (TopCat.of T) A).chainComplex
      (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1)) = (N : ℝ) • ⟨_, hcyc k⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_smul]
    change ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
      (intChainToReal (j + 1) vZ) = _
    rw [hvZ]
    erw [map_smul]
    rfl
  rw [hscale, map_smul, map_smul] at h0
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [(smul_eq_zero.mp h0).resolve_left hNne, smul_zero]

end RelativeDetection

section LeftRadicalTwo

variable {T : Type} [TopologicalSpace T]

private theorem dSuccOfDPrev {C : ChainComplex (ModuleCat.{0} ℤ) ℕ} (m j : ℕ)
    (hj : j = m + 1) (b : C.X j) :
    ∃ b' : C.X (m + 1), (C.d (m + 1) m).hom b' = (C.d j m).hom b := by
  subst hj
  exact ⟨b, rfl⟩

private theorem evalShortExact (A : Set T) (j : ℕ) :
    ((integralRelativeChainSequence A).map
      (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) j)).ShortExact :=
  (integralRelativeChainSequence_shortExact A).map_of_exact _

private theorem exists_boundary_add_subspace (A : Set T) (j : ℕ)
    (c c' : (integralSingularChains T).X (j + 1))
    (hc : (integralRelativeChainSequence A).g.f (j + 1) c ∈
      LinearMap.ker ((integralRelativeChains A).sc (j + 1)).g.hom)
    (hc' : (integralRelativeChainSequence A).g.f (j + 1) c' ∈
      LinearMap.ker ((integralRelativeChains A).sc (j + 1)).g.hom)
    (h : moduleHomologyClass ((integralRelativeChains A).sc (j + 1)) ⟨_, hc⟩ =
      moduleHomologyClass ((integralRelativeChains A).sc (j + 1)) ⟨_, hc'⟩) :
    ∃ (bt : (integralSingularChains T).X (j + 1 + 1))
      (a : (integralSingularChains (A : Set T)).X (j + 1)),
      c - c' = (integralSingularChains T).d (j + 1 + 1) (j + 1) bt +
        (integralSingularChainMap (singularSubspaceInclusion A)).f (j + 1) a := by
  obtain ⟨b, hb⟩ := (moduleHomologyClass_eq_iff _ _ _).mp h
  obtain ⟨b', hb'⟩ := dSuccOfDPrev (C := integralRelativeChains A) (j + 1) _
    (ChainComplex.prev ℕ (j + 1)) b
  have hepi := (evalShortExact A (j + 1 + 1)).epi_g
  obtain ⟨b₀, hb₀⟩ := (ModuleCat.epi_iff_surjective _).mp hepi b'
  let bt : (integralSingularChains T).X (j + 1 + 1) := b₀
  have hbt : (integralRelativeChainSequence A).g.f (j + 1 + 1) bt = b' := hb₀
  have hcomm := congrArg (fun F => F bt) (congrArg ModuleCat.Hom.hom
    ((integralRelativeChainSequence A).g.comm (j + 1 + 1) (j + 1)))
  change (integralRelativeChains A).d (j + 1 + 1) (j + 1)
      ((integralRelativeChainSequence A).g.f (j + 1 + 1) bt) =
    (integralRelativeChainSequence A).g.f (j + 1)
      ((integralSingularChains T).d (j + 1 + 1) (j + 1) bt) at hcomm
  have hdiff : (integralRelativeChainSequence A).g.f (j + 1)
      (c - c' - (integralSingularChains T).d (j + 1 + 1) (j + 1) bt) = 0 := by
    erw [map_sub, map_sub, ← hcomm, hbt, hb']
    exact sub_eq_zero.mpr (by exact hb.symm)
  obtain ⟨a₀, ha₀⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (evalShortExact A (j + 1)).exact _ hdiff
  refine ⟨bt, a₀, ?_⟩
  have ha : (integralSingularChainMap (singularSubspaceInclusion A)).f (j + 1) a₀ =
      c - c' - (integralSingularChains T).d (j + 1 + 1) (j + 1) bt := ha₀
  rw [ha]
  abel

private theorem coboundary_intCochainToReal_eq_zero (k : ℕ)
    (φ : integralSingularCochain k T)
    (hφ : integralSingularCoboundary T k (k + 1) φ = 0) :
    ssetCoboundary (TopCat.toSSet.obj (TopCat.of T)) k (intCochainToReal k φ) = 0 := by
  funext σ
  have h := ssetKronecker_ssetCoboundary k (intCochainToReal k φ)
    (intChainToReal (k + 1) (integralSimplexChain (k + 1) σ))
  rw [intChainToReal_d, ssetKronecker_intCochainToReal, intChainToReal_simplex,
    ssetKronecker_ι, one_mul] at h
  rw [h]
  have h2 := LinearMap.congr_fun hφ (integralSimplexChain (k + 1) σ)
  change φ ((integralSingularChains T).d (k + 1) k (integralSimplexChain (k + 1) σ)) = 0 at h2
  rw [h2]
  simp

private theorem cocycle_closed (k : ℕ)
    (φ : LinearMap.ker ((integralSingularCochains T).sc k).g.hom) :
    integralSingularCoboundary T k (k + 1) φ.val = 0 := by
  have h := φ.property
  change integralSingularCoboundary T k ((ComplexShape.up ℕ).next k) φ.val = 0 at h
  rwa [CochainComplex.next] at h

private theorem kron_eq_of_homologous (A : Set T) (g : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) 2)
    (hgz : ssetCoboundary (TopCat.toSSet.obj (TopCat.of T)) 2 g = 0)
    (hgrel : ssetCochainPullback (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion A)))
      2 g = 0)
    (v w : (integralSingularChains T).X 2) (bt : (integralSingularChains T).X (2 + 1))
    (e : (integralSingularChains (A : Set T)).X 2)
    (hbe : w - v = (integralSingularChains T).d (2 + 1) 2 bt +
        (integralSingularChainMap (singularSubspaceInclusion A)).f 2 e) :
    ssetKronecker (TopCat.toSSet.obj (TopCat.of T)) 2 g (intChainToReal 2 v) =
      ssetKronecker (TopCat.toSSet.obj (TopCat.of T)) 2 g (intChainToReal 2 w) := by
  have hv : intChainToReal 2 v = intChainToReal 2 w -
      ((ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (2 + 1) 2 (intChainToReal (2 + 1) bt) +
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion A)))
        (ModuleCat.of ℝ (ULift.{0} ℝ))).f 2 (intChainToReal 2 e)) := by
    rw [intChainToReal_d, ← intChainToReal_map, ← map_add, ← hbe, map_sub, sub_sub_cancel]
  rw [hv]
  erw [map_sub, map_add]
  have hd0 : ssetKronecker (TopCat.toSSet.obj (TopCat.of T)) 2 g
      ((ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (2 + 1) 2
        (intChainToReal (2 + 1) bt)) = 0 := by
    have h1 := ssetKronecker_ssetCoboundary 2 g (intChainToReal (2 + 1) bt)
    rw [hgz, map_zero, LinearMap.zero_apply] at h1
    exact h1.symm
  have he0 : ssetKronecker (TopCat.toSSet.obj (TopCat.of T)) 2 g
      ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion A)))
        (ModuleCat.of ℝ (ULift.{0} ℝ))).f 2 (intChainToReal 2 e)) = 0 := by
    have h1 := ssetKronecker_ssetCochainPullback
      (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion A))) 2 g (intChainToReal 2 e)
    rw [hgrel, map_zero, LinearMap.zero_apply] at h1
    exact h1.symm
  erw [hd0, he0]
  rw [add_zero, sub_zero]

private theorem kron_cup_swap (A : Set T) (g φℝ : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) 2)
    (hgz : ssetCoboundary (TopCat.toSSet.obj (TopCat.of T)) 2 g = 0)
    (hφz : ssetCoboundary (TopCat.toSSet.obj (TopCat.of T)) 2 φℝ = 0)
    (hgrel : ssetCochainPullback (pair (TopCat.of T) A).hom 2 g = 0)
    (c : (integralSingularChains T).X (2 + 2))
    (hcℝ : ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (2 + 2)
        (intChainToReal (2 + 2) c) ∈
      complexCycles ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (2 + 2)) :
    ssetKronecker (TopCat.toSSet.obj (TopCat.of T)) (2 + 2) (ssetCupTo (2 + 2) rfl φℝ g)
        (intChainToReal (2 + 2) c) =
      ssetKronecker (TopCat.toSSet.obj (TopCat.of T)) (2 + 2) (ssetCupTo (2 + 2) rfl g φℝ)
        (intChainToReal (2 + 2) c) := by
  change ssetKronecker (TopCat.toSSet.obj (TopCat.of T)) (3 + 1) (ssetCupTo 4 rfl φℝ g)
        (intChainToReal (3 + 1) c) =
      ssetKronecker (TopCat.toSSet.obj (TopCat.of T)) (3 + 1) (ssetCupTo 4 rfl g φℝ)
        (intChainToReal (3 + 1) c)
  have hcℝ' : ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (3 + 1)
        (intChainToReal (3 + 1) c) ∈
      complexCycles ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (3 + 1) :=
    hcℝ
  have hcomm := ssetCupCommCochainTwo_coboundary g φℝ hgz hφz
  have hswap : ssetCupTo 4 rfl φℝ g =
      ssetCupTo 4 rfl g φℝ -
        ssetCoboundary (TopCat.toSSet.obj (TopCat.of T)) 3 (ssetCupCommCochainTwo g φℝ) := by
    rw [hcomm, sub_sub_cancel]
  rw [hswap, map_sub, LinearMap.sub_apply]
  have h1 := ssetKronecker_ssetCoboundary 3 (ssetCupCommCochainTwo g φℝ)
    (intChainToReal (3 + 1) c)
  obtain ⟨a, ha⟩ := exists_chainComplexMap_of_chainComplexπ_eq_zero (pair (TopCat.of T) A) 3 _
    (chainπ_d_eq_zero _ 3 _ hcℝ')
  have h2 := ssetKronecker_ssetCochainPullback (pair (TopCat.of T) A).hom 3
    (ssetCupCommCochainTwo g φℝ) a
  rw [ssetCupCommCochainTwo_pullback_eq_zero_left (pair (TopCat.of T) A).hom g φℝ hgrel,
    map_zero, LinearMap.zero_apply] at h2
  have hδ0 : ssetKronecker (TopCat.toSSet.obj (TopCat.of T)) (3 + 1)
      (ssetCoboundary (TopCat.toSSet.obj (TopCat.of T)) 3 (ssetCupCommCochainTwo g φℝ))
      (intChainToReal (3 + 1) c) = 0 := by
    rw [h1]
    erw [← ha]
    exact h2.symm
  rw [hδ0, sub_zero]

private theorem exists_cap_homologous (A : Set T) (c : (integralSingularChains T).X (2 + 2))
    (hc : (integralRelativeChainSequence A).g.f (2 + 2) c ∈
      LinearMap.ker ((integralRelativeChains A).sc (2 + 2)).g.hom)
    (φ : LinearMap.ker ((integralSingularCochains T).sc 2).g.hom)
    (vZ : (integralSingularChains T).X (1 + 1))
    (hcZ : (integralRelativeChainSequence A).g.f (1 + 1) vZ ∈
      LinearMap.ker ((integralRelativeChains A).sc (1 + 1)).g.hom)
    (hβ : integralRelativeCohomologyCapProduct A 2 2
      (moduleHomologyClass ((integralSingularCochains T).sc 2) φ)
      (moduleHomologyClass ((integralRelativeChains A).sc (2 + 2)) ⟨_, hc⟩) =
      moduleHomologyClass _ ⟨_, hcZ⟩) :
    ∃ (bt : (integralSingularChains T).X (2 + 1))
      (e : (integralSingularChains (A : Set T)).X 2),
      integralSingularCapProduct 2 2 φ.val c - vZ =
        (integralSingularChains T).d (2 + 1) 2 bt +
          (integralSingularChainMap (singularSubspaceInclusion A)).f 2 e := by
  rw [integralRelativeCohomologyCapProduct_class] at hβ
  have hcapcyc : (integralRelativeChainSequence A).g.f (1 + 1)
      (integralSingularCapProduct 2 2 φ.val c) ∈
      LinearMap.ker ((integralRelativeChains A).sc (1 + 1)).g.hom := by
    have h := (integralRelativeCapCycleMap A 2 2 φ ⟨_, hc⟩).property
    rw [integralRelativeCapCycleMap_apply] at h
    erw [integralRelativeCapProduct_π] at h
    exact h
  have hcl : moduleHomologyClass ((integralRelativeChains A).sc (1 + 1)) ⟨_, hcapcyc⟩ =
      moduleHomologyClass ((integralRelativeChains A).sc (1 + 1)) ⟨_, hcZ⟩ := by
    refine Eq.trans ?_ hβ
    congr 1
    apply Subtype.ext
    rw [integralRelativeCapCycleMap_apply]
    erw [integralRelativeCapProduct_π]
  exact exists_boundary_add_subspace A 1 _ _ hcapcyc hcZ hcl

private theorem lefschetz_eval (A : Set T)
    (f : (ssetRelativeCoboundary (pair (TopCat.of T) A) 2).ker)
    (φℝ : (ssetCoboundary (pair (TopCat.of T) A).right 2).ker)
    (c : (integralSingularChains T).X (2 + 2))
    (hcℝ : ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (2 + 2)
        (intChainToReal (2 + 2) c) ∈
      complexCycles ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (2 + 2)) :
    ssetLefschetzPairing (pair (TopCat.of T) A) 2 2 (2 + 2) rfl
        (complexCycleClass _ (2 + 2) ⟨_, hcℝ⟩) (ssetRelativeCocycleClass _ 2 f)
        (ssetCocycleClass 2 φℝ) =
      ssetKronecker (TopCat.toSSet.obj (TopCat.of T)) (2 + 2)
        (ssetCupTo (2 + 2) rfl f.val.val φℝ.val) (intChainToReal (2 + 2) c) := by
  rw [ssetLefschetzPairing_apply, ssetRelativeCohomologyCup_class,
    ssetRelativeKroneckerPairing_apply]
  exact ssetRelativeKronecker_projection _ (2 + 2) _ _

private theorem relative_eval (A : Set T)
    (f : (ssetRelativeCoboundary (pair (TopCat.of T) A) (1 + 1)).ker)
    (v : (integralSingularChains T).X (1 + 1))
    (hcyc : ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (1 + 1)
        (intChainToReal (1 + 1) v) ∈
      complexCycles ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (1 + 1)) :
    ssetRelativeKroneckerPairing _ (1 + 1) (ssetRelativeCocycleClass _ (1 + 1) f)
        (complexCycleClass _ (1 + 1) ⟨_, hcyc⟩) =
      ssetKronecker (TopCat.toSSet.obj (TopCat.of T)) (1 + 1) f.val.val
        (intChainToReal (1 + 1) v) := by
  rw [ssetRelativeKroneckerPairing_apply]
  exact ssetRelativeKronecker_projection _ (1 + 1) _ _

/-- **Left radical of the degree-two Lefschetz pairing.** Let `c` be an integral relative cycle
of `(T, A)` in degree four. If every integral relative class in `H₂(T, A; ℤ)` is the cap product
`β ⌢ [c]` of an absolute integral class `β ∈ H²(T; ℤ)` (Lefschetz duality, second form), then a
real relative class `x ∈ H²(T, A; ℝ)` with `⟨x ⌣ y, [c]⟩ = 0` for all `y ∈ H²(T; ℝ)` is zero. -/
theorem ker_ssetLefschetzPairing_two_eq_bot_of_surjective_cap (A : Set T)
    (c : (integralSingularChains T).X (2 + 2))
    (hc : (integralRelativeChainSequence A).g.f (2 + 2) c ∈
      LinearMap.ker ((integralRelativeChains A).sc (2 + 2)).g.hom)
    (hcℝ : ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (2 + 2)
        (intChainToReal (2 + 2) c) ∈
      complexCycles ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (2 + 2))
    (hΨ : Function.Surjective (fun β : integralSingularCohomology 2 T =>
      integralRelativeCohomologyCapProduct A 2 2 β
        (moduleHomologyClass ((integralRelativeChains A).sc (2 + 2)) ⟨_, hc⟩))) :
    LinearMap.ker (ssetLefschetzPairing (pair (TopCat.of T) A) 2 2 (2 + 2) rfl
      (complexCycleClass _ (2 + 2) ⟨_, hcℝ⟩)) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  obtain ⟨f, rfl⟩ := ssetRelativeCocycleClass_surjective _ 2 x
  let g : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) 2 := f.val.val
  have hgz : ssetCoboundary (TopCat.toSSet.obj (TopCat.of T)) 2 g = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp f.property)
  have hgrel : ssetCochainPullback (pair (TopCat.of T) A).hom 2 g = 0 := f.val.property
  apply ssetRelativeCohomology_eq_zero_of_integral_cycles A 1
  intro vZ aZ hd hcyc
  have hcZ := integralRelativeCycle_of_d_eq A 1 vZ aZ hd
  obtain ⟨β, hβ⟩ := hΨ (moduleHomologyClass _ ⟨_, hcZ⟩)
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains T).sc 2) β
  obtain ⟨bt, e, hbe⟩ := exists_cap_homologous A c hc φ vZ hcZ hβ
  rw [relative_eval A f vZ hcyc]
  change ssetKronecker (TopCat.toSSet.obj (TopCat.of T)) 2 g (intChainToReal 2 vZ) = 0
  rw [kron_eq_of_homologous A g hgz hgrel vZ _ bt e hbe,
    ← ssetKronecker_cup_intChainToReal 2 2 φ.val g c]
  let φℝ : SSetCochain (TopCat.toSSet.obj (TopCat.of T)) 2 := intCochainToReal 2 φ.val
  have hφz : ssetCoboundary (TopCat.toSSet.obj (TopCat.of T)) 2 φℝ = 0 :=
    coboundary_intCochainToReal_eq_zero 2 φ.val (cocycle_closed 2 φ)
  change ssetKronecker (TopCat.toSSet.obj (TopCat.of T)) (2 + 2) (ssetCupTo (2 + 2) rfl φℝ g)
    (intChainToReal (2 + 2) c) = 0
  rw [kron_cup_swap A g φℝ hgz hφz hgrel c hcℝ]
  have hpair := LinearMap.congr_fun (LinearMap.mem_ker.mp hx)
    (ssetCocycleClass 2 (⟨φℝ, LinearMap.mem_ker.mpr hφz⟩ :
      (ssetCoboundary (pair (TopCat.of T) A).right 2).ker))
  rw [lefschetz_eval A f _ c hcℝ, LinearMap.zero_apply] at hpair
  exact hpair

end LeftRadicalTwo

end IndexTheory.DeRham

end

noncomputable section

namespace IndexTheory.DeRham

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry.Topology DifferentialGeometry.Topology.SingularPair
open scoped Manifold ContDiff

open DifferentialGeometry

section FourDimensionalLefschetz

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [CompactSpace M]

/-- **Integral Lefschetz duality for the canonical class in dimension four.** Capping with
`[M, ∂M]_ℤ` is a bijection `H²(M, ∂M; ℤ) ≃ H₂(M; ℤ)`. -/
theorem bijective_cap_integralRelativeFundamentalClass_two (o : ManifoldOrientation (𝓡∂ 4) M 4) :
    Function.Bijective (fun α : integralRelativeCohomology 2 ((𝓡∂ 4).boundary M) =>
      integralRelativeCohomologyCapToAbsolute _ 2 2 α
        (IndexTheory.Topology.integralRelativeFundamentalClass (n := 3) o)) :=
  bijective_integralRelativeCohomologyCapToAbsolute_boundary (n := 3) 2 2 rfl _
    (IndexTheory.Topology.integralRelativeFundamentalClass_localGenerator (n := 3) o)

private theorem eqToHom_relHom_self {X : Type} [TopologicalSpace X] (A : Set X) {N : ℕ}
    (h : N = N) (x : integralRelativeHomology N A) :
    (eqToHom (congrArg (fun j => integralRelativeHomology j A) h)) x = x := by
  rw [eqToHom_refl]
  rfl

/-- **Left radical of the real Lefschetz pairing in dimension four, from duality on the
boundary.** For a compact oriented smooth four-manifold `M` with boundary, suppose capping with
`∂[M, ∂M]_ℤ ∈ H₃(∂M; ℤ)` maps `H²(∂M; ℤ)` onto `H₁(∂M; ℤ)` (Poincaré duality of the closed
three-manifold `∂M`, surjective half). Then a real class `x ∈ H²(M, ∂M; ℝ)` with
`⟨x ⌣ y, [M, ∂M]_ℝ⟩ = 0` for all `y ∈ H²(M; ℝ)` is zero. -/
theorem ker_ssetLefschetzPairing_realRelativeFundamentalClass_of_boundary
    (o : ManifoldOrientation (𝓡∂ 4) M 4)
    (hΘ : Function.Surjective (fun z : integralSingularCohomology 2 ((𝓡∂ 4).boundary M) =>
      integralSingularCohomologyCapProduct 2 1 z (integralRelativeConnecting (2 + 1) _
        (IndexTheory.Topology.integralRelativeFundamentalClass (n := 3) o)))) :
    LinearMap.ker (ssetLefschetzPairing (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2 2 4 rfl
      (realRelativeFundamentalClass (n := 3) o)) = ⊥ := by
  set μ := IndexTheory.Topology.integralRelativeFundamentalClass (n := 3) o with hμdef
  have hgen := IndexTheory.Topology.integralRelativeFundamentalClass_localGenerator (n := 3) o
  have hΦ : Function.Surjective (fun α : integralRelativeCohomology 2 ((𝓡∂ 4).boundary M) =>
      integralRelativeCohomologyCapToAbsolute _ 2 (1 + 1) α μ) :=
    (bijective_integralRelativeCohomologyCapToAbsolute_boundary (n := 3) 2 2 rfl μ hgen).2
  have hΦ' : Function.Injective (fun α : integralRelativeCohomology (2 + 1) ((𝓡∂ 4).boundary M) =>
      integralRelativeCohomologyCapToAbsolute _ (2 + 1) 1 α
        ((eqToHom (congrArg (fun j => integralRelativeHomology j ((𝓡∂ 4).boundary M))
          (show 2 + 1 + 1 = (2 + 1) + 1 by omega))) μ)) := by
    have h := (bijective_integralRelativeCohomologyCapToAbsolute_boundary (n := 3) 3 1 rfl μ
      hgen).1
    intro α β hαβ
    apply h
    simp only [eqToHom_relHom_self] at hαβ
    exact hαβ
  have hΨ := IndexTheory.Topology.surjective_integralRelativeCohomologyCapProduct_of_ladder
    ((𝓡∂ 4).boundary M) 2 1 μ hΦ hΦ' hΘ
  obtain ⟨c, hc, hclass, hcℝ⟩ := exists_integralRelativeCycle_rep ((𝓡∂ 4).boundary M) 3 μ
  have hreal : realRelativeFundamentalClass (n := 3) o = complexCycleClass _ (3 + 1) ⟨_, hcℝ⟩ :=
    realRelativeClass_eq _ 3 μ c hc hcℝ hclass
  rw [hreal]
  refine ker_ssetLefschetzPairing_two_eq_bot_of_surjective_cap ((𝓡∂ 4).boundary M) c hc hcℝ ?_
  intro ζ
  obtain ⟨β, hβ⟩ := hΨ ζ
  refine ⟨β, ?_⟩
  change integralRelativeCohomologyCapProduct _ 2 2 β
    (moduleHomologyClass ((integralRelativeChains ((𝓡∂ 4).boundary M)).sc (3 + 1)) ⟨_, hc⟩) = ζ
  rw [hclass]
  exact hβ

end FourDimensionalLefschetz

end IndexTheory.DeRham

end

noncomputable section

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry.Topology

namespace IndexTheory.Topology

section ClopenSplitting

variable {Y : Type} [TopologicalSpace Y]

theorem integralSingularSimplexMap_subtype_injective (n : ℕ) (S : Set Y) :
    Function.Injective (integralSingularSimplexMap n (singularSubspaceInclusion S)) := by
  intro σ τ h
  apply (integralSingularSimplexEquiv n S).injective
  have h' := congrArg (integralSingularSimplexEquiv n Y) h
  rw [integralSingularSimplexMap_apply, integralSingularSimplexMap_apply] at h'
  ext t
  exact DFunLike.congr_fun h' t

/-- The chain map of a subspace inclusion is injective. -/
theorem integralSingularChainMap_subtype_injective (n : ℕ) (S : Set Y) :
    Function.Injective ((integralSingularChainMap (singularSubspaceInclusion S)).f n) := by
  let L := ((integralSingularChainMap (singularSubspaceInclusion S)).f n).hom
  let L' : (integralSingularChains (S : Set Y)).X n →ₗ[ℤ] (integralSingularChains Y).X n :=
    (integralSingularChainRepr n Y).symm.toLinearMap.comp
      ((Finsupp.lmapDomain ℤ ℤ (integralSingularSimplexMap n (singularSubspaceInclusion S))).comp
        (integralSingularChainRepr n S).toLinearMap)
  have hLL : L = L' := by
    apply (integralSingularChainBasis n S).ext
    intro σ
    simp only [L, L', integralSingularChainBasis_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    rw [integralSimplexChain_map, integralSingularChainRepr_simplex, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    apply (integralSingularChainRepr n Y).injective
    rw [LinearEquiv.apply_symm_apply, integralSingularChainRepr_simplex]
  change Function.Injective L
  rw [hLL]
  simp only [L', LinearMap.coe_comp, LinearEquiv.coe_coe]
  exact (integralSingularChainRepr n Y).symm.injective.comp
    ((Finsupp.mapDomain_injective (integralSingularSimplexMap_subtype_injective n S)).comp
      (integralSingularChainRepr n S).injective)

theorem integralSingularChainsIn_union_le_of_closed {n : ℕ} {A B : Set Y} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : Disjoint A B) :
    integralSingularChainsIn n (A ∪ B) ≤
      integralSingularChainsIn n A ⊔ integralSingularChainsIn n B := by
  refine (integralSingularChainsIn_eq_span_basis n (A ∪ B)).le.trans ?_
  rw [Submodule.span_le]
  rintro _ ⟨σ, hσ, rfl⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp
    (isPreconnected_range (integralSingularSimplexEquiv n Y σ).continuous) A B hA hB hσ
    (by rw [hAB.inter_eq, inter_empty]) with hσA | hσB
  · have hmem : integralSingularChainBasis n Y σ ∈ integralSingularChainsIn n A := by
      rw [integralSingularChainsIn_eq_span_basis]
      exact Submodule.subset_span ⟨σ, hσA, rfl⟩
    exact Submodule.mem_sup_left hmem
  · have hmem : integralSingularChainBasis n Y σ ∈ integralSingularChainsIn n B := by
      rw [integralSingularChainsIn_eq_span_basis]
      exact Submodule.subset_span ⟨σ, hσB, rfl⟩
    exact Submodule.mem_sup_right hmem

private theorem mem_ker_sc_succ {Z : Type} [TopologicalSpace Z] (q : ℕ)
    (z : (integralSingularChains Z).X (q + 1)) :
    z ∈ LinearMap.ker ((integralSingularChains Z).sc (q + 1)).g.hom ↔
      (integralSingularChains Z).d (q + 1) q z = 0 := by
  change ((integralSingularChains Z).d (q + 1) ((ComplexShape.down ℕ).next (q + 1))).hom z = 0 ↔ _
  rw [ChainComplex.next_nat_succ]

private theorem homologyMap_class {Z : Type} [TopologicalSpace Z] (q : ℕ) (f : C(Z, Y))
    (w : LinearMap.ker ((integralSingularChains Z).sc q).g.hom) :
    ∃ hw : (integralSingularChainMap f).f q w.val ∈
        LinearMap.ker ((integralSingularChains Y).sc q).g.hom,
      integralSingularHomologyMap q f (moduleHomologyClass _ w) =
        moduleHomologyClass _ ⟨_, hw⟩ := by
  let P := (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q).map
    (integralSingularChainMap f)
  exact ⟨(moduleCycleMap P w).property, moduleHomologyClass_map P w⟩

/-- **Homology of a space split into two disjoint closed pieces.** Every class in positive
degree is the sum of classes coming from the two pieces. -/
theorem exists_eq_add_of_closed_cover (Y₀ Y₁ : Set Y) (h₀ : IsClosed Y₀) (h₁ : IsClosed Y₁)
    (hd : Disjoint Y₀ Y₁) (hcov : Y₀ ∪ Y₁ = univ) (q : ℕ)
    (x : integralSingularHomology (q + 1) Y) :
    ∃ (x₀ : integralSingularHomology (q + 1) (Y₀ : Set Y))
      (x₁ : integralSingularHomology (q + 1) (Y₁ : Set Y)),
      x = integralSingularHomologyMap (q + 1) (singularSubspaceInclusion Y₀) x₀ +
        integralSingularHomologyMap (q + 1) (singularSubspaceInclusion Y₁) x₁ := by
  obtain ⟨z, rfl⟩ := moduleHomologyClass_surjective ((integralSingularChains Y).sc (q + 1)) x
  let zv : (integralSingularChains Y).X (q + 1) := z.val
  have hz : zv ∈ integralSingularChainsIn (q + 1) Y₀ ⊔ integralSingularChainsIn (q + 1) Y₁ := by
    apply integralSingularChainsIn_union_le_of_closed h₀ h₁ hd
    rw [hcov, integralSingularChainsIn_univ]
    exact Submodule.mem_top
  obtain ⟨z₀, hz₀, z₁, hz₁, hsum⟩ := Submodule.mem_sup.mp hz
  rw [integralSingularChainsIn_eq_range] at hz₀ hz₁
  obtain ⟨w₀, hw₀⟩ := hz₀
  obtain ⟨w₁, hw₁⟩ := hz₁
  let f₀ := (integralSingularChainMap (singularSubspaceInclusion Y₀)).f
  let f₁ := (integralSingularChainMap (singularSubspaceInclusion Y₁)).f
  have hw₀' : f₀ (q + 1) w₀ = z₀ := hw₀
  have hw₁' : f₁ (q + 1) w₁ = z₁ := hw₁
  have hdz : (integralSingularChains Y).d (q + 1) q zv = 0 := (mem_ker_sc_succ q zv).mp z.2
  have hcomm : ∀ (S : Set Y) (w : (integralSingularChains (S : Set Y)).X (q + 1)),
      (integralSingularChains Y).d (q + 1) q
          ((integralSingularChainMap (singularSubspaceInclusion S)).f (q + 1) w) =
        (integralSingularChainMap (singularSubspaceInclusion S)).f q
          ((integralSingularChains (S : Set Y)).d (q + 1) q w) := by
    intro S w
    have h := congrArg (fun F => F w) (congrArg ModuleCat.Hom.hom
      ((integralSingularChainMap (singularSubspaceInclusion S)).comm (q + 1) q))
    exact h
  have hdsum : (integralSingularChains Y).d (q + 1) q z₀ +
      (integralSingularChains Y).d (q + 1) q z₁ = 0 := by
    rw [← map_add, hsum]
    exact hdz
  have hm₀ : (integralSingularChains Y).d (q + 1) q z₀ ∈ integralSingularChainsIn q Y₀ := by
    rw [← hw₀', hcomm, integralSingularChainsIn_eq_range]
    exact ⟨_, rfl⟩
  have hm₁ : (integralSingularChains Y).d (q + 1) q z₁ ∈ integralSingularChainsIn q Y₁ := by
    rw [← hw₁', hcomm, integralSingularChainsIn_eq_range]
    exact ⟨_, rfl⟩
  have hd0 : (integralSingularChains Y).d (q + 1) q z₀ = 0 := by
    have hmem : (integralSingularChains Y).d (q + 1) q z₀ ∈ integralSingularChainsIn q (Y₀ ∩ Y₁) := by
      rw [integralSingularChainsIn_inter]
      refine ⟨hm₀, ?_⟩
      rw [eq_neg_of_add_eq_zero_left hdsum]
      exact Submodule.neg_mem _ hm₁
    rw [hd.inter_eq, integralSingularChainsIn_empty] at hmem
    exact hmem
  have hd1 : (integralSingularChains Y).d (q + 1) q z₁ = 0 := by
    rw [hd0, zero_add] at hdsum
    exact hdsum
  have hd₀ : (integralSingularChains (Y₀ : Set Y)).d (q + 1) q w₀ = 0 := by
    apply integralSingularChainMap_subtype_injective q Y₀
    rw [map_zero, ← hcomm]
    exact hw₀'.symm ▸ hd0
  have hd₁ : (integralSingularChains (Y₁ : Set Y)).d (q + 1) q w₁ = 0 := by
    apply integralSingularChainMap_subtype_injective q Y₁
    rw [map_zero, ← hcomm]
    exact hw₁'.symm ▸ hd1
  obtain ⟨hv₀, e₀⟩ := homologyMap_class (q + 1) (singularSubspaceInclusion Y₀)
    ⟨w₀, (mem_ker_sc_succ q w₀).mpr hd₀⟩
  obtain ⟨hv₁, e₁⟩ := homologyMap_class (q + 1) (singularSubspaceInclusion Y₁)
    ⟨w₁, (mem_ker_sc_succ q w₁).mpr hd₁⟩
  refine ⟨moduleHomologyClass _ ⟨w₀, (mem_ker_sc_succ q w₀).mpr hd₀⟩,
    moduleHomologyClass _ ⟨w₁, (mem_ker_sc_succ q w₁).mpr hd₁⟩, ?_⟩
  rw [e₀, e₁]
  erw [← map_add]
  congr 1
  apply Subtype.ext
  change zv = f₀ (q + 1) w₀ + f₁ (q + 1) w₁
  rw [hw₀', hw₁', hsum]

end ClopenSplitting

end IndexTheory.Topology

end

noncomputable section

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open _root_.Topology

namespace IndexTheory.Topology

section LocalBij

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- Local homology at a point is unchanged under an open embedding. -/
theorem bijective_localHomologyMap_of_isOpenEmbedding (n : ℕ) (f : C(X, Y))
    (hf : _root_.Topology.IsOpenEmbedding f) (p : X) :
    Function.Bijective (integralRelativeHomologyMap n f
      (show MapsTo f ({p}ᶜ : Set X) ({f p}ᶜ : Set Y) from
        fun _ hx h => hx (hf.injective h))) := by
  have hmap := integralRelativeHomologyMap_bijective_of_isOpenEmbedding_of_isClosed_image
    n f hf {p} (by rw [Set.image_singleton]; exact isClosed_singleton)
  have hmap' (B : Set Y) (hB : B = f '' ({p} : Set X))
      (hAB : MapsTo f ({p}ᶜ : Set X) Bᶜ) :
      Function.Bijective (integralRelativeHomologyMap n f hAB) := by
    subst B
    exact hmap
  exact hmap' {f p} Set.image_singleton.symm _

end LocalBij

section Glue

variable {Y B : Type} [TopologicalSpace Y] [TopologicalSpace B]

/-- Glue a map on an open piece `Y₀` with a constant on the complementary open piece `Y₁`. -/
noncomputable def glueConst (Y₀ Y₁ : Set Y) (h₀ : IsOpen Y₀) (h₁ : IsOpen Y₁)
    (hcov : Y₀ ∪ Y₁ = univ) (hd : Disjoint Y₀ Y₁) (g : C(Y₀, B)) (b : B) : C(Y, B) :=
  ContinuousMap.liftCover (fun i : Bool => cond i Y₀ Y₁)
    (fun i => Bool.rec (motive := fun i => C((cond i Y₀ Y₁ : Set Y), B))
      (ContinuousMap.const _ b) g i)
    (by
      intro i j x hxi hxj
      cases i <;> cases j
      · rfl
      · exact absurd (hd.ne_of_mem hxj hxi rfl) (by simp)
      · exact absurd (hd.ne_of_mem hxi hxj rfl) (by simp)
      · rfl)
    (by
      intro x
      have hx : x ∈ Y₀ ∪ Y₁ := hcov ▸ mem_univ x
      rcases hx with hx | hx
      · exact ⟨true, h₀.mem_nhds hx⟩
      · exact ⟨false, h₁.mem_nhds hx⟩)

theorem glueConst_of_mem₀ (Y₀ Y₁ : Set Y) (h₀ : IsOpen Y₀) (h₁ : IsOpen Y₁)
    (hcov : Y₀ ∪ Y₁ = univ) (hd : Disjoint Y₀ Y₁) (g : C(Y₀, B)) (b : B) (y : Y)
    (hy : y ∈ Y₀) : glueConst Y₀ Y₁ h₀ h₁ hcov hd g b y = g ⟨y, hy⟩ :=
  ContinuousMap.liftCover_coe (i := true) ⟨y, hy⟩

theorem glueConst_of_mem₁ (Y₀ Y₁ : Set Y) (h₀ : IsOpen Y₀) (h₁ : IsOpen Y₁)
    (hcov : Y₀ ∪ Y₁ = univ) (hd : Disjoint Y₀ Y₁) (g : C(Y₀, B)) (b : B) (y : Y)
    (hy : y ∈ Y₁) : glueConst Y₀ Y₁ h₀ h₁ hcov hd g b y = b :=
  ContinuousMap.liftCover_coe (i := false) ⟨y, hy⟩

end Glue

section ModelBridge

variable {k : Type} [Ring k] (R : ModuleCat.{0} k) {X Y : TopCat.{0}} {A : Set X} {B : Set Y}

/-- Bijectivity on relative homology transfers from the simplicial-pair model to the chain
model. -/
theorem bijective_relativeHomologyMap_of_pair (f : X ⟶ Y) (hf : Set.MapsTo f A B) (m : ℕ)
    (h : Function.Bijective (SSetPair.homologyMap
      (DifferentialGeometry.Topology.SingularPair.pairMap f hf) R m)) :
    Function.Bijective (DifferentialGeometry.Homology.relativeHomologyMap R f hf m) := by
  have h1 := DifferentialGeometry.Homology.relativeHomologySingularPairIso_hom_natural R f hf m
  have h2 : DifferentialGeometry.Homology.relativeHomologyMap R f hf m =
      (DifferentialGeometry.Homology.relativeHomologySingularPairIso X A R m).hom ≫
        SSetPair.homologyMap (DifferentialGeometry.Topology.SingularPair.pairMap f hf) R m ≫
        (DifferentialGeometry.Homology.relativeHomologySingularPairIso Y B R m).inv := by
    rw [← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h2]
  exact (ConcreteCategory.bijective_of_isIso
    (DifferentialGeometry.Homology.relativeHomologySingularPairIso Y B R m).inv).comp
    (h.comp (ConcreteCategory.bijective_of_isIso
      (DifferentialGeometry.Homology.relativeHomologySingularPairIso X A R m).hom))

end ModelBridge

section Slab

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]

/-- The two ends `{t = 0}` and `{a/2 ≤ t}` of the slab `∂M × [0, a]`. -/
def slabEnds (a : ℝ) : Set (BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a) :=
  {q | q.2.val = 0 ∨ a / 2 ≤ q.2.val}

/-- The boundary together with the superlevel set `{a/2 ≤ r}`. -/
def boundaryUnionSuperlevel (r : C(M, ℝ)) (a : ℝ) : Set M :=
  {x | x ∈ (𝓡∂ (n + 1)).boundary M ∨ a / 2 ≤ r x}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
theorem isClosed_slabEnds (a : ℝ) : IsClosed (slabEnds (n := n) (M := M) a) :=
  (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).union
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
/-- Excision of a set `Z` with `closure Z ⊆ interior B`, in the donor integral model. -/
theorem excision_bijective_donor (r : C(M, ℝ)) (a : ℝ) (Z : Set M)
    (hZ : closure Z ⊆ interior (boundaryUnionSuperlevel (n := n) r a)) (N : ℕ) :
    Function.Bijective (integralRelativeHomologyMap N
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Zᶜ : Set M), M))
      (show MapsTo Subtype.val (Subtype.val ⁻¹' boundaryUnionSuperlevel (n := n) r a :
        Set (Zᶜ : Set M)) (boundaryUnionSuperlevel (n := n) r a) from fun _ hx => hx)) := by
  have hexc := DifferentialGeometry.Topology.SingularPair.excision_closed (X := TopCat.of M)
    integralSingularCoefficients Z (boundaryUnionSuperlevel (n := n) r a) (by exact hZ) N
  exact bijective_relativeHomologyMap_of_pair integralSingularCoefficients _ _ N
    ((ConcreteCategory.isIso_iff_bijective _).mp hexc)

variable (r : C(M, ℝ)) {a : ℝ} (ha : 0 < a)
  (c : C(BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a, M)) (hc : IsClosedEmbedding c)
  (hcr : ∀ q, r (c q) = q.2.val) (hrange : range c = {x | r x ≤ a})
  (hrzero : ∀ x, r x = 0 ↔ x ∈ (𝓡∂ (n + 1)).boundary M)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
include hcr hrzero in
theorem mapsTo_slabEnds :
    MapsTo c (slabEnds a) (boundaryUnionSuperlevel (n := n) r a) := by
  rintro q (hq | hq)
  · left
    rw [← hrzero, hcr, hq]
  · right
    change a / 2 ≤ r (c q)
    rw [hcr]
    exact hq

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
include hcr hrzero in
theorem mem_slabEnds_iff (q : BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a) :
    c q ∈ boundaryUnionSuperlevel (n := n) r a ↔ q ∈ slabEnds a := by
  constructor
  · rintro (hq | hq)
    · left
      rw [← hcr, (hrzero _).mpr hq]
    · right
      rw [← hcr]
      exact hq
  · exact fun hq => mapsTo_slabEnds r c hcr hrzero hq

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
include hrange in
theorem range_collar_eq_compl : range c = ({x | a < r x}ᶜ : Set M) := by
  rw [hrange]
  ext x
  simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
include ha hc hcr hrange hrzero in
/-- **The slab computes the relative homology of `(M, ∂M ∪ {a/2 ≤ r})`.** The collar map
induces isomorphisms `H_N(∂M × [0, a], ends) ≅ H_N(M, ∂M ∪ {a/2 ≤ r})`. -/
theorem bijective_slab_relativeHomologyMap (N : ℕ) :
    Function.Bijective (integralRelativeHomologyMap N c
      (mapsTo_slabEnds r c hcr hrzero)) := by
  let Z : Set M := {x | a < r x}
  have hZ : closure Z ⊆ interior (boundaryUnionSuperlevel (n := n) r a) := by
    refine (closure_lt_subset_le continuous_const r.continuous).trans ?_
    have hopen : IsOpen {x : M | a / 2 < r x} := isOpen_lt continuous_const r.continuous
    have hsub : {x : M | a / 2 < r x} ⊆ boundaryUnionSuperlevel (n := n) r a :=
      fun x hx => Or.inr (le_of_lt hx)
    intro x hx
    exact interior_maximal hsub hopen (by
      change a / 2 < r x
      have : a ≤ r x := hx
      linarith)
  have hexcB := excision_bijective_donor (n := n) r a Z hZ N
  have hrc := range_collar_eq_compl r c hrange
  let f : (BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a) → (Zᶜ : Set M) := fun q =>
    ⟨c q, by rw [← hrc]; exact ⟨q, rfl⟩⟩
  have hf : IsEmbedding f := hc.isEmbedding.codRestrict _ _
  have hfs : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [← hrc] at hy
    obtain ⟨q, rfl⟩ := hy
    exact ⟨q, rfl⟩
  let e := hf.toHomeomorphOfSurjective hfs
  have heA : MapsTo e (slabEnds a)
      (Subtype.val ⁻¹' boundaryUnionSuperlevel (n := n) r a : Set (Zᶜ : Set M)) :=
    fun q hq => mapsTo_slabEnds r c hcr hrzero hq
  have heA' : MapsTo e.symm
      (Subtype.val ⁻¹' boundaryUnionSuperlevel (n := n) r a : Set (Zᶜ : Set M)) (slabEnds a) := by
    intro y hy
    have hy' : c (e.symm y) ∈ boundaryUnionSuperlevel (n := n) r a := by
      have h1 : (e (e.symm y) : M) = c (e.symm y) := rfl
      rw [← h1, e.apply_symm_apply]
      exact hy
    exact (mem_slabEnds_iff r c hcr hrzero _).mp hy'
  have hhomeo : Function.Bijective (integralRelativeHomologyMap N ⟨e, e.continuous⟩ heA) := by
    rw [← integralRelativeHomologyHomeomorphIso_hom N e _ _ heA heA']
    exact ConcreteCategory.bijective_of_isIso _
  have hfun := integralRelativeHomologyMap_comp N ⟨e, e.continuous⟩
    (⟨Subtype.val, continuous_subtype_val⟩ : C((Zᶜ : Set M), M)) heA
    (show MapsTo Subtype.val (Subtype.val ⁻¹' boundaryUnionSuperlevel (n := n) r a :
        Set (Zᶜ : Set M)) (boundaryUnionSuperlevel (n := n) r a) from fun _ hx => hx)
  have hfun' : integralRelativeHomologyMap N c (mapsTo_slabEnds r c hcr hrzero) =
      (integralRelativeHomologyMap N
          (⟨Subtype.val, continuous_subtype_val⟩ : C((Zᶜ : Set M), M))
          (show MapsTo Subtype.val (Subtype.val ⁻¹' boundaryUnionSuperlevel (n := n) r a :
            Set (Zᶜ : Set M)) (boundaryUnionSuperlevel (n := n) r a) from fun _ hx => hx)).comp
        (integralRelativeHomologyMap N ⟨e, e.continuous⟩ heA) := hfun
  rw [hfun', LinearMap.coe_comp]
  exact hexcB.comp hhomeo

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
include ha in
/-- Every homology class of the slab comes from its open middle part. -/
theorem surjective_slab_interior_homologyMap (m : ℕ) :
    Function.Surjective (integralSingularHomologyMap m
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(((slabEnds a)ᶜ : Set (BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a)),
          BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a))) := by
  have hmem : ∀ (s : unitInterval) (t : Icc (0 : ℝ) a),
      (1 - (s : ℝ)) * t.val + (s : ℝ) * (a / 4) ∈ Icc (0 : ℝ) a := by
    intro s t
    have hs0 := s.property.1
    have hs1 := s.property.2
    have ht0 := t.property.1
    have ht1 := t.property.2
    constructor <;> nlinarith
  let H : unitInterval × (BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a) →
      BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a :=
    fun p => (p.2.1, ⟨(1 - (p.1 : ℝ)) * p.2.2.val + (p.1 : ℝ) * (a / 4), hmem p.1 p.2.2⟩)
  have hH : Continuous H := by
    refine (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk ?_ _)
    fun_prop
  let f : C(BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a,
      BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a) :=
    ⟨fun q => H (1, q), hH.comp (continuous_const.prodMk continuous_id)⟩
  have hf : (ContinuousMap.id _).Homotopic f :=
    ⟨{ toFun := H
       continuous_toFun := hH
       map_zero_left := fun q => by
         refine Prod.ext rfl (Subtype.ext ?_)
         change (1 - (0 : ℝ)) * q.2.val + (0 : ℝ) * (a / 4) = q.2.val
         ring
       map_one_left := fun _ => rfl }⟩
  apply surjective_integralSingularHomologyMap_of_homotopic _ f hf
  intro q hq
  rcases hq with hq | hq
  · change (1 - (1 : ℝ)) * q.2.val + (1 : ℝ) * (a / 4) = 0 at hq
    linarith
  · change a / 2 ≤ (1 - (1 : ℝ)) * q.2.val + (1 : ℝ) * (a / 4) at hq
    linarith

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
include ha in
/-- Restriction from the slab to its two ends is injective on cohomology (the far end is a
deformation retract of the slab). -/
theorem injective_slab_restrictCohomology (k : ℕ) :
    Function.Injective (integralSingularCohomologyMap k
      (singularSubspaceInclusion (slabEnds (n := n) (M := M) a))) := by
  let F : Set (BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a) := {q | a / 2 ≤ q.2.val}
  have hFA : F ⊆ slabEnds a := fun q hq => Or.inr hq
  have hmem : ∀ (s : unitInterval) (t : Icc (0 : ℝ) a),
      max t.val ((s : ℝ) * (a / 2)) ∈ Icc (0 : ℝ) a := by
    intro s t
    have hs0 := s.property.1
    have hs1 := s.property.2
    exact ⟨le_max_of_le_left t.property.1, max_le t.property.2 (by nlinarith)⟩
  let H : unitInterval × (BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a) →
      BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a :=
    fun p => (p.2.1, ⟨max p.2.2.val ((p.1 : ℝ) * (a / 2)), hmem p.1 p.2.2⟩)
  have hH : Continuous H := by
    refine (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk ?_ _)
    fun_prop
  obtain ⟨e, he⟩ := exists_homotopyEquiv_inclusion_of_deformation (subset_univ F) H
    hH.continuousOn
    (fun q _ => by
      refine Prod.ext rfl (Subtype.ext ?_)
      change max q.2.val ((0 : ℝ) * (a / 2)) = q.2.val
      rw [zero_mul]
      exact max_eq_left q.2.property.1)
    (fun q _ => by
      change a / 2 ≤ max q.2.val ((1 : ℝ) * (a / 2))
      rw [one_mul]
      exact le_max_right _ _)
    (fun _ _ _ => mem_univ _)
    (fun s q hq => by
      refine Prod.ext rfl (Subtype.ext ?_)
      change max q.2.val ((s : ℝ) * (a / 2)) = q.2.val
      have hq' : a / 2 ≤ q.2.val := hq
      have hs1 := s.property.2
      have : (s : ℝ) * (a / 2) ≤ a / 2 := by nlinarith
      exact max_eq_left (this.trans hq'))
  let e' := e.trans (Homeomorph.Set.univ _).toHomotopyEquiv
  have hbij := integralSingularCohomologyMap_bijective_of_homotopyEquiv e' k
  have hincl : (⟨e', e'.continuous⟩ : C(F, _)) =
      (singularSubspaceInclusion (slabEnds (n := n) (M := M) a)).comp
        ⟨Set.inclusion hFA, continuous_inclusion hFA⟩ := by
    exact ContinuousMap.ext fun q => he q
  rw [hincl, integralSingularCohomologyMap_comp, LinearMap.coe_comp] at hbij
  exact hbij.1.of_comp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
include hcr hrzero in
theorem collar_mem_open_slab (q : BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a)
    (hq : q ∉ slabEnds a) : c q ∉ (𝓡∂ (n + 1)).boundary M ∧ r (c q) < a / 2 := by
  simp only [slabEnds, mem_ofPred_eq, not_or, not_le] at hq
  refine ⟨fun hb => hq.1 ?_, ?_⟩
  · rw [← hcr]
    exact (hrzero _).mpr hb
  · rw [hcr]
    exact hq.2

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
include hcr hrange hrzero in
theorem range_collar_open_slab :
    range (c ∘ (Subtype.val : ((slabEnds a)ᶜ : Set _) → _)) = {x | 0 < r x ∧ r x < a / 2} := by
  have hrn : ∀ q : BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a, 0 ≤ r (c q) :=
    fun q => (hcr q).symm ▸ q.2.property.1
  ext x
  constructor
  · rintro ⟨⟨q, hq⟩, rfl⟩
    obtain ⟨hb, hlt⟩ := collar_mem_open_slab r c hcr hrzero q hq
    refine ⟨lt_of_le_of_ne (hrn q) (fun h => hb ((hrzero _).mp h.symm)), hlt⟩
  · rintro ⟨h0, h1⟩
    have hx : x ∈ range c := by
      rw [hrange]
      change r x ≤ a
      linarith
    obtain ⟨q, rfl⟩ := hx
    refine ⟨⟨q, ?_⟩, rfl⟩
    rintro (h | h)
    · rw [hcr] at h0
      linarith
    · rw [hcr] at h1
      linarith

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
include hc hcr hrange hrzero in
/-- The collar map restricted to the open middle part of the slab is an open embedding. -/
theorem isOpenEmbedding_collar_open_slab :
    IsOpenEmbedding (c ∘ (Subtype.val : ((slabEnds a)ᶜ : Set _) → _)) := by
  refine ⟨hc.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  rw [range_collar_open_slab r c hcr hrange hrzero]
  exact (isOpen_lt continuous_const r.continuous).inter (isOpen_lt r.continuous continuous_const)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [CompactSpace M] in
include hc hcr hrange hrzero in
/-- **Local generators of the slab class.** If `c_* μ_X` is the image of a class `μ` of
`(M, ∂M)` whose local images generate at interior points, then the local images of `μ_X`
generate at every point of the open middle of the slab. -/
theorem slab_localGenerator (N : ℕ) (μ : integralRelativeHomology N ((𝓡∂ (n + 1)).boundary M))
    (hgen : ∀ (p : M) (hp : p ∉ (𝓡∂ (n + 1)).boundary M), Function.Bijective (fun z : ℤ => z •
      integralRelativeHomologyMap N (ContinuousMap.id M)
        (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) ({p}ᶜ : Set M) from
          fun _x hx hxp => hp ((mem_singleton_iff.mp hxp) ▸ hx)) μ))
    (μX : integralRelativeHomology N (slabEnds (n := n) (M := M) a))
    (hμX : integralRelativeHomologyMap N c (mapsTo_slabEnds r c hcr hrzero) μX =
      integralRelativeHomologyMap N (ContinuousMap.id M)
        (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M)
          (boundaryUnionSuperlevel (n := n) r a) from fun _ hx => Or.inl hx) μ)
    (q : BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a) (hq : q ∉ slabEnds a) :
    Function.Bijective (fun z : ℤ => z •
      integralRelativeHomologyMap N (ContinuousMap.id _)
        (show MapsTo (ContinuousMap.id _) (slabEnds a) ({q}ᶜ : Set _) from
          fun _x hx hxq => hq ((mem_singleton_iff.mp hxq) ▸ hx)) μX) := by
  let U : Set (BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a) := (slabEnds a)ᶜ
  let u : U := ⟨q, hq⟩
  let ι : C(U, BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := (isClosed_slabEnds a).isOpen_compl.isOpenEmbedding_subtypeVal
  let κ : C(U, M) := c.comp ι
  have hκ : IsOpenEmbedding κ := isOpenEmbedding_collar_open_slab r c hc hcr hrange hrzero
  obtain ⟨aU, haU⟩ := (bijective_localHomologyMap_of_isOpenEmbedding N ι hι u).2
    (integralRelativeHomologyMap N (ContinuousMap.id _)
        (show MapsTo (ContinuousMap.id _) (slabEnds a) ({q}ᶜ : Set _) from
          fun _x hx hxq => hq ((mem_singleton_iff.mp hxq) ▸ hx)) μX)
  refine (integralRelativeHomology_generator_bijective_iff_of_isOpenEmbedding N ι hι u aU _
    haU).mp ?_
  refine (integralRelativeHomology_generator_bijective_iff_of_isOpenEmbedding N κ hκ u aU _
    rfl).mpr ?_
  obtain ⟨hb, -⟩ := collar_mem_open_slab r c hcr hrzero q hq
  have hcq : MapsTo c ({q}ᶜ : Set _) ({c q}ᶜ : Set M) :=
    fun _ hx h => hx (hc.injective h)
  have h1 : integralRelativeHomologyMap N κ
      (show MapsTo κ ({u}ᶜ : Set U) ({κ u}ᶜ : Set M) from
        fun _ hx h => hx (hκ.injective h)) aU =
      integralRelativeHomologyMap N c hcq (integralRelativeHomologyMap N ι
        (show MapsTo ι ({u}ᶜ : Set U) ({ι u}ᶜ : Set _) from
          fun _ hx h => hx (hι.injective h)) aU) := by
    rw [← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp]
  rw [h1, haU]
  have h2 := integralRelativeHomologyMap_comp_apply_eq N (ContinuousMap.id _) c c
    (ContinuousMap.id M)
    (show MapsTo (ContinuousMap.id _) (slabEnds a) ({q}ᶜ : Set _) from
      fun _x hx hxq => hq ((mem_singleton_iff.mp hxq) ▸ hx)) hcq
    (mapsTo_slabEnds r c hcr hrzero)
    (show MapsTo (ContinuousMap.id M) (boundaryUnionSuperlevel (n := n) r a) ({c q}ᶜ : Set M) from by
      rintro x (hx | hx) hxq
      · exact hb ((mem_singleton_iff.mp hxq) ▸ hx)
      · have := collar_mem_open_slab r c hcr hrzero q hq
        have hxe : x = c q := mem_singleton_iff.mp hxq
        rw [hxe] at hx
        exact absurd hx (not_le.mpr this.2))
    rfl μX
  rw [h2, hμX, ← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp]
  exact hgen (c q) hb

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
include ha hc hcr hrange hrzero in
/-- The open middle of the slab is homeomorphic, through the collar, to an open subset of the
interior of `M`. -/
theorem exists_slab_homeomorph_interior :
    ∃ (O : Opens ((((𝓡∂ (n + 1)).boundary M)ᶜ : Set M))),
      Nonempty (((slabEnds a)ᶜ : Set (BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a)) ≃ₜ O) := by
  let O : Opens ((((𝓡∂ (n + 1)).boundary M)ᶜ : Set M)) :=
    ⟨{u | r u.val < a / 2}, isOpen_lt (r.continuous.comp continuous_subtype_val) continuous_const⟩
  refine ⟨O, ?_⟩
  let φ : ((slabEnds a)ᶜ : Set (BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a)) → O :=
    fun q => ⟨⟨c q.val, (collar_mem_open_slab r c hcr hrzero q.val q.property).1⟩,
      (collar_mem_open_slab r c hcr hrzero q.val q.property).2⟩
  have hφc : Continuous φ :=
    ((c.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have hφ : IsEmbedding φ := by
    refine IsEmbedding.of_comp hφc
      (continuous_subtype_val.comp continuous_subtype_val) ?_
    exact hc.isEmbedding.comp IsEmbedding.subtypeVal
  have hsurj : Function.Surjective φ := by
    rintro ⟨⟨x, hxb⟩, hxO⟩
    have hxlt : r x < a / 2 := hxO
    have hx0 : 0 < r x := by
      have hne : r x ≠ 0 := fun h => hxb ((hrzero x).mp h)
      have hge : 0 ≤ r x := by
        have hxr : x ∈ range c := by
          rw [hrange]
          change r x ≤ a
          linarith [ha]
        obtain ⟨q, rfl⟩ := hxr
        rw [hcr]
        exact q.2.property.1
      exact lt_of_le_of_ne hge (Ne.symm hne)
    have hx : x ∈ range (c ∘ (Subtype.val : ((slabEnds a)ᶜ : Set _) → _)) := by
      rw [range_collar_open_slab r c hcr hrange hrzero]
      exact ⟨hx0, hxlt⟩
    obtain ⟨q, hq⟩ := hx
    exact ⟨q, Subtype.ext (Subtype.ext hq)⟩
  exact ⟨hφ.toHomeomorphOfSurjective hsurj⟩

end Slab

end IndexTheory.Topology

end

noncomputable section

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry.Topology

namespace IndexTheory.Topology

section CapSplit

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- **Cap products against a class split over two pieces.** Let `x₀, x₁` be classes of two
subspaces `Y₀, Y₁ ⊆ Y` whose images under `P : Y → Z` cancel. If the restrictions of a class
`ẑ ∈ Hʲ(Y)` to the pieces come from `z₀, z₁ ∈ Hʲ(Z)` along `P`, then
`P_*(ẑ ⌢ (x₀ + x₁)) = (z₀ - z₁) ⌢ P_* x₀`. -/
theorem cap_split_formula (Y₀ Y₁ : Set Y) (P : C(Y, Z)) (j m : ℕ)
    (x₀ : integralSingularHomology (j + m) (Y₀ : Set Y))
    (x₁ : integralSingularHomology (j + m) (Y₁ : Set Y))
    (hP : integralSingularHomologyMap (j + m) P
      (integralSingularHomologyMap (j + m) (singularSubspaceInclusion Y₀) x₀ +
        integralSingularHomologyMap (j + m) (singularSubspaceInclusion Y₁) x₁) = 0)
    (zh : integralSingularCohomology j Y) (z₀ z₁ : integralSingularCohomology j Z)
    (hz₀ : integralSingularCohomologyMap j (P.comp (singularSubspaceInclusion Y₀)) z₀ =
      integralSingularCohomologyMap j (singularSubspaceInclusion Y₀) zh)
    (hz₁ : integralSingularCohomologyMap j (P.comp (singularSubspaceInclusion Y₁)) z₁ =
      integralSingularCohomologyMap j (singularSubspaceInclusion Y₁) zh) :
    integralSingularHomologyMap m P (integralSingularCohomologyCapProduct j m zh
      (integralSingularHomologyMap (j + m) (singularSubspaceInclusion Y₀) x₀ +
        integralSingularHomologyMap (j + m) (singularSubspaceInclusion Y₁) x₁)) =
      integralSingularCohomologyCapProduct j m (z₀ - z₁)
        (integralSingularHomologyMap (j + m) (P.comp (singularSubspaceInclusion Y₀)) x₀) := by
  have piece : ∀ (S : Set Y) (x : integralSingularHomology (j + m) (S : Set Y))
      (zS : integralSingularCohomology j Z)
      (hzS : integralSingularCohomologyMap j (P.comp (singularSubspaceInclusion S)) zS =
        integralSingularCohomologyMap j (singularSubspaceInclusion S) zh),
      integralSingularHomologyMap m P (integralSingularCohomologyCapProduct j m zh
        (integralSingularHomologyMap (j + m) (singularSubspaceInclusion S) x)) =
        integralSingularCohomologyCapProduct j m zS
          (integralSingularHomologyMap (j + m) (P.comp (singularSubspaceInclusion S)) x) := by
    intro S x zS hzS
    rw [← integralSingularCohomologyCapProduct_natural, ← LinearMap.comp_apply,
      ← integralSingularHomologyMap_comp, ← hzS, integralSingularCohomologyCapProduct_natural]
  rw [map_add, map_add, piece Y₀ x₀ z₀ hz₀, piece Y₁ x₁ z₁ hz₁]
  have hsum : integralSingularHomologyMap (j + m) (P.comp (singularSubspaceInclusion Y₁)) x₁ =
      -integralSingularHomologyMap (j + m) (P.comp (singularSubspaceInclusion Y₀)) x₀ := by
    rw [map_add, ← LinearMap.comp_apply, ← integralSingularHomologyMap_comp,
      ← LinearMap.comp_apply (integralSingularHomologyMap (j + m) P),
      ← integralSingularHomologyMap_comp] at hP
    exact eq_neg_of_add_eq_zero_right hP
  rw [hsum, map_neg, map_sub, LinearMap.sub_apply, sub_eq_add_neg]

end CapSplit

end IndexTheory.Topology

end

noncomputable section

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open _root_.Topology

namespace IndexTheory.Topology

section BoundaryDuality

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]

/-- The boundary manifold as the boundary subset. -/
def bmToBoundary : C(BoundaryManifold (𝓡∂ (n + 1)) M, ((𝓡∂ (n + 1)).boundary M : Set M)) :=
  ⟨fun p => ⟨p.val, p.property⟩, continuous_subtype_val.subtype_mk _⟩

/-- The boundary subset as the boundary manifold. -/
def boundaryToBM : C(((𝓡∂ (n + 1)).boundary M : Set M), BoundaryManifold (𝓡∂ (n + 1)) M) :=
  ⟨fun p => (Subtype.mk p.val p.property : {x : M // x ∈ (𝓡∂ (n + 1)).boundary M}),
    continuous_subtype_val.subtype_mk _⟩

/-- Projection of the slab to the boundary. -/
def slabProj (a : ℝ) :
    C(BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a, ((𝓡∂ (n + 1)).boundary M : Set M)) :=
  (bmToBoundary (n := n) (M := M)).comp ContinuousMap.fst

/-- The near end `{t = 0}` of the slab ends. -/
def nearEnd (a : ℝ) : Set (slabEnds (n := n) (M := M) a) := {y | y.val.2.val = 0}

/-- The far end `{a/2 ≤ t}` of the slab ends. -/
def farEnd (a : ℝ) : Set (slabEnds (n := n) (M := M) a) := {y | a / 2 ≤ y.val.2.val}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
theorem isClosed_nearEnd (a : ℝ) : IsClosed (nearEnd (n := n) (M := M) a) :=
  isClosed_eq (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    continuous_const

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
theorem isClosed_farEnd (a : ℝ) : IsClosed (farEnd (n := n) (M := M) a) :=
  isClosed_le continuous_const
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
theorem disjoint_nearEnd_farEnd {a : ℝ} (ha : 0 < a) :
    Disjoint (nearEnd (n := n) (M := M) a) (farEnd a) := by
  rw [Set.disjoint_left]
  intro y h0 h1
  have h0' : y.val.2.val = 0 := h0
  have h1' : a / 2 ≤ y.val.2.val := h1
  linarith

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
theorem nearEnd_union_farEnd (a : ℝ) :
    nearEnd (n := n) (M := M) a ∪ farEnd a = univ := by
  apply eq_univ_of_forall
  intro y
  rcases y.property with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- The projection of the slab ends to the boundary. -/
def endsProj (a : ℝ) : C(slabEnds (n := n) (M := M) a, ((𝓡∂ (n + 1)).boundary M : Set M)) :=
  (slabProj (n := n) (M := M) a).comp (singularSubspaceInclusion (slabEnds a))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
/-- The projection from the near end is a homotopy equivalence (indeed a homeomorphism). -/
theorem bijective_nearEnd_cohomology {a : ℝ} (ha : 0 < a) (j : ℕ) :
    Function.Bijective (integralSingularCohomologyMap j
      ((endsProj (n := n) (M := M) a).comp (singularSubspaceInclusion (nearEnd a)))) := by
  let f := (endsProj (n := n) (M := M) a).comp (singularSubspaceInclusion (nearEnd a))
  let s : C(((𝓡∂ (n + 1)).boundary M : Set M), nearEnd (n := n) (M := M) a) :=
    ⟨fun p => ⟨⟨(boundaryToBM p, ⟨0, le_rfl, ha.le⟩), Or.inl rfl⟩, rfl⟩, by fun_prop⟩
  have hfs : f.comp s = ContinuousMap.id _ := by
    ext p
    rfl
  have hsf : s.comp f = ContinuousMap.id _ := by
    ext y
    · rfl
    · exact y.property.symm
  let e : ContinuousMap.HomotopyEquiv (nearEnd (n := n) (M := M) a)
      ((𝓡∂ (n + 1)).boundary M : Set M) :=
    { toFun := f
      invFun := s
      left_inv := hsf ▸ ContinuousMap.Homotopic.refl _
      right_inv := hfs ▸ ContinuousMap.Homotopic.refl _ }
  exact integralSingularCohomologyMap_bijective_of_homotopyEquiv e j

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
/-- The projection from the far end is a homotopy equivalence. -/
theorem bijective_farEnd_cohomology {a : ℝ} (ha : 0 < a) (j : ℕ) :
    Function.Bijective (integralSingularCohomologyMap j
      ((endsProj (n := n) (M := M) a).comp (singularSubspaceInclusion (farEnd a)))) := by
  let f := (endsProj (n := n) (M := M) a).comp (singularSubspaceInclusion (farEnd a))
  have hhalf : a / 2 ≤ a := by linarith
  let s : C(((𝓡∂ (n + 1)).boundary M : Set M), farEnd (n := n) (M := M) a) :=
    ⟨fun p => ⟨⟨(boundaryToBM p, ⟨a, ha.le, le_rfl⟩), Or.inr hhalf⟩, hhalf⟩, by fun_prop⟩
  have hfs : f.comp s = ContinuousMap.id _ := by
    ext p
    rfl
  have hmem : ∀ (t : unitInterval) (y : farEnd (n := n) (M := M) a),
      (t : ℝ) * y.val.val.2.val + (1 - (t : ℝ)) * a ∈ Icc (0 : ℝ) a ∧
        a / 2 ≤ (t : ℝ) * y.val.val.2.val + (1 - (t : ℝ)) * a := by
    intro t y
    have ht0 := t.property.1
    have ht1 := t.property.2
    have hy0 : a / 2 ≤ y.val.val.2.val := y.property
    have hy1 := y.val.val.2.property.2
    refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩
  let H : unitInterval × farEnd (n := n) (M := M) a → farEnd (n := n) (M := M) a := fun p =>
    ⟨⟨(p.2.val.val.1, ⟨_, (hmem p.1 p.2).1⟩), Or.inr (hmem p.1 p.2).2⟩, (hmem p.1 p.2).2⟩
  have hH : Continuous H := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (continuous_fst.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd))).prodMk (Continuous.subtype_mk ?_ _)
    fun_prop
  have hsf : (s.comp f).Homotopic (ContinuousMap.id _) :=
    ⟨{ toFun := H
       continuous_toFun := hH
       map_zero_left := fun y => by
         apply Subtype.ext
         apply Subtype.ext
         refine Prod.ext rfl (Subtype.ext ?_)
         change (0 : ℝ) * y.val.val.2.val + (1 - (0 : ℝ)) * a = a
         ring
       map_one_left := fun y => by
         apply Subtype.ext
         apply Subtype.ext
         refine Prod.ext rfl (Subtype.ext ?_)
         change (1 : ℝ) * y.val.val.2.val + (1 - (1 : ℝ)) * a = y.val.val.2.val
         ring }⟩
  let e : ContinuousMap.HomotopyEquiv (farEnd (n := n) (M := M) a)
      ((𝓡∂ (n + 1)).boundary M : Set M) :=
    { toFun := f
      invFun := s
      left_inv := hsf
      right_inv := hfs ▸ ContinuousMap.Homotopic.refl _ }
  exact integralSingularCohomologyMap_bijective_of_homotopyEquiv e j

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
/-- **The near-end component of the boundary of the slab class is `∂μ`.** -/
theorem nearEnd_connecting_eq (r : C(M, ℝ)) {a : ℝ} (ha : 0 < a)
    (c : C(BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a, M))
    (hc0 : ∀ p, c (p, ⟨0, ⟨le_rfl, ha.le⟩⟩) = p.val)
    (hcr : ∀ q, r (c q) = q.2.val)
    (hrzero : ∀ x, r x = 0 ↔ x ∈ (𝓡∂ (n + 1)).boundary M)
    (N : ℕ) (hN : N ≠ 0) (p₀ : ((𝓡∂ (n + 1)).boundary M : Set M))
    (μ : integralRelativeHomology (N + 1) ((𝓡∂ (n + 1)).boundary M))
    (μX : integralRelativeHomology (N + 1) (slabEnds (n := n) (M := M) a))
    (hμX : integralRelativeHomologyMap (N + 1) c (mapsTo_slabEnds r c hcr hrzero) μX =
      integralRelativeHomologyMap (N + 1) (ContinuousMap.id M)
        (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M)
          (boundaryUnionSuperlevel (n := n) r a) from fun _ hx => Or.inl hx) μ)
    (x₀ : integralSingularHomology N (nearEnd (n := n) (M := M) a))
    (x₁ : integralSingularHomology N (farEnd (n := n) (M := M) a))
    (hsplit : integralRelativeConnecting N (slabEnds a) μX =
      integralSingularHomologyMap N (singularSubspaceInclusion (nearEnd a)) x₀ +
        integralSingularHomologyMap N (singularSubspaceInclusion (farEnd a)) x₁) :
    integralSingularHomologyMap N
        ((endsProj (n := n) (M := M) a).comp (singularSubspaceInclusion (nearEnd a))) x₀ =
      integralRelativeConnecting N ((𝓡∂ (n + 1)).boundary M) μ := by
  let B := boundaryUnionSuperlevel (n := n) r a
  have hmc := mapsTo_slabEnds r c hcr hrzero
  have hmid : MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) B := fun _ hx => Or.inl hx
  have hnc := LinearMap.congr_fun (integralRelativeConnecting_natural N c hmc) μX
  have hnid := LinearMap.congr_fun (integralRelativeConnecting_natural N (ContinuousMap.id M) hmid) μ
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hnc hnid
  rw [hμX, ← hnid] at hnc
  -- the retraction of `B` onto the boundary
  let W₀ : Set B := {y | r y.val < a / 2}
  let W₁ : Set B := {y | 0 < r y.val}
  have hW₀ : IsOpen W₀ := isOpen_lt (r.continuous.comp continuous_subtype_val) continuous_const
  have hW₁ : IsOpen W₁ := isOpen_lt continuous_const (r.continuous.comp continuous_subtype_val)
  have hr0 : ∀ x ∈ (𝓡∂ (n + 1)).boundary M, r x = 0 := fun x hx => (hrzero x).mpr hx
  have hcov : W₀ ∪ W₁ = univ := by
    apply eq_univ_of_forall
    intro y
    rcases y.property with h | h
    · left
      change r y.val < a / 2
      rw [hr0 _ h]
      linarith
    · right
      change 0 < r y.val
      linarith
  have hdisj : Disjoint W₀ W₁ := by
    rw [Set.disjoint_left]
    intro y h0 h1
    have h0' : r y.val < a / 2 := h0
    have h1' : 0 < r y.val := h1
    rcases y.property with h | h
    · rw [hr0 _ h] at h1'
      exact lt_irrefl _ h1'
    · exact absurd h (not_le.mpr h0')
  have hW₀A : ∀ y : B, y ∈ W₀ → y.val ∈ (𝓡∂ (n + 1)).boundary M := by
    intro y hy
    rcases y.property with h | h
    · exact h
    · exact absurd h (not_le.mpr hy)
  let g : C(W₀, ((𝓡∂ (n + 1)).boundary M : Set M)) :=
    ⟨fun y => ⟨y.val.val, hW₀A y.val y.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let ρ := glueConst W₀ W₁ hW₀ hW₁ hcov hdisj g p₀
  have hρid : ρ.comp (singularPairRestriction (ContinuousMap.id M) hmid) = ContinuousMap.id _ := by
    ext p
    have hp : (singularPairRestriction (ContinuousMap.id M) hmid p) ∈ W₀ := by
      change r p.val < a / 2
      rw [hr0 _ p.property]
      linarith
    change (ρ (singularPairRestriction (ContinuousMap.id M) hmid p) : M) = p.val
    rw [glueConst_of_mem₀ W₀ W₁ hW₀ hW₁ hcov hdisj g p₀ _ hp]
    rfl
  have hρ₀ : (ρ.comp (singularPairRestriction c hmc)).comp
      (singularSubspaceInclusion (nearEnd (n := n) (M := M) a)) =
      (endsProj (n := n) (M := M) a).comp (singularSubspaceInclusion (nearEnd a)) := by
    ext y
    have hy0 : y.val.val.2 = ⟨0, ⟨le_rfl, ha.le⟩⟩ := Subtype.ext y.property
    have hcy : c y.val.val = y.val.val.1.val := by
      rw [show y.val.val = (y.val.val.1, y.val.val.2) from rfl, hy0, hc0]
    have hmem : (singularPairRestriction c hmc y.val) ∈ W₀ := by
      change r (c y.val.val) < a / 2
      rw [hcy, hr0 _ y.val.val.1.property]
      linarith
    change (ρ (singularPairRestriction c hmc y.val) : M) = y.val.val.1.val
    rw [glueConst_of_mem₀ W₀ W₁ hW₀ hW₁ hcov hdisj g p₀ _ hmem]
    exact hcy
  have hρ₁ : (ρ.comp (singularPairRestriction c hmc)).comp
      (singularSubspaceInclusion (farEnd (n := n) (M := M) a)) = ContinuousMap.const _ p₀ := by
    ext y
    have hmem : (singularPairRestriction c hmc y.val) ∈ W₁ := by
      change 0 < r (c y.val.val)
      rw [hcr]
      have : a / 2 ≤ y.val.val.2.val := y.property
      linarith
    change (ρ (singularPairRestriction c hmc y.val) : M) = p₀.val
    rw [glueConst_of_mem₁ W₀ W₁ hW₀ hW₁ hcov hdisj g p₀ _ hmem]
  have key := congrArg (integralSingularHomologyMap N ρ) hnc
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (integralSingularHomologyMap N ρ),
    ← integralSingularHomologyMap_comp, ← integralSingularHomologyMap_comp, hρid,
    integralSingularHomologyMap_id, LinearMap.id_apply, hsplit, map_add,
    ← LinearMap.comp_apply, ← LinearMap.comp_apply (integralSingularHomologyMap N _) (integralSingularHomologyMap N (singularSubspaceInclusion (farEnd a))),
    ← integralSingularHomologyMap_comp, ← integralSingularHomologyMap_comp, hρ₀, hρ₁,
    integralSingularHomologyMap_const N hN, LinearMap.zero_apply, add_zero] at key
  exact key

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
theorem exists_eq_add_of_closed_cover' {Y : Type} [TopologicalSpace Y] (Y₀ Y₁ : Set Y)
    (h₀ : IsClosed Y₀) (h₁ : IsClosed Y₁) (hd : Disjoint Y₀ Y₁) (hcov : Y₀ ∪ Y₁ = univ) (N : ℕ)
    (hN : N ≠ 0) (x : integralSingularHomology N Y) :
    ∃ (x₀ : integralSingularHomology N (Y₀ : Set Y))
      (x₁ : integralSingularHomology N (Y₁ : Set Y)),
      x = integralSingularHomologyMap N (singularSubspaceInclusion Y₀) x₀ +
        integralSingularHomologyMap N (singularSubspaceInclusion Y₁) x₁ := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  exact exists_eq_add_of_closed_cover Y₀ Y₁ h₀ h₁ hd hcov q x

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
theorem generator_eqToHom {X : Type} [TopologicalSpace X] {A : Set X} {N N' : ℕ} (h : N = N')
    (x : integralRelativeHomology N A) (p : X) (hp : p ∉ A)
    (hx : Function.Bijective (fun z : ℤ => z • integralRelativeHomologyMap N (ContinuousMap.id X)
      (show MapsTo (ContinuousMap.id X) A ({p}ᶜ : Set X) from
        fun _x hx hxp => hp ((mem_singleton_iff.mp hxp) ▸ hx)) x)) :
    Function.Bijective (fun z : ℤ => z • integralRelativeHomologyMap N' (ContinuousMap.id X)
      (show MapsTo (ContinuousMap.id X) A ({p}ᶜ : Set X) from
        fun _x hx hxp => hp ((mem_singleton_iff.mp hxp) ▸ hx))
      ((eqToHom (congrArg (fun k => integralRelativeHomology k A) h)) x)) := by
  subst h
  exact hx

/-- **Poincaré duality of the boundary (surjective half).** Let `μ ∈ H_{j+m+1}(M, ∂M; ℤ)` be a
class whose local images generate the local homology at every interior point of a compact
manifold with boundary of dimension `n + 1 = j + m + 1`, with `m ≠ 0`. Then capping with
`∂μ ∈ H_{j+m}(∂M; ℤ)` maps `Hʲ(∂M; ℤ)` onto `H_m(∂M; ℤ)`. -/
theorem surjective_cap_connecting_boundary (j m : ℕ) (hjm : j + m = n) (hm : m ≠ 0)
    (μ : integralRelativeHomology (j + m + 1) ((𝓡∂ (n + 1)).boundary M))
    (hgen : ∀ (p : M) (hp : p ∉ (𝓡∂ (n + 1)).boundary M), Function.Bijective (fun z : ℤ => z •
      integralRelativeHomologyMap (j + m + 1) (ContinuousMap.id M)
        (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) ({p}ᶜ : Set M) from
          fun _x hx hxp => hp ((mem_singleton_iff.mp hxp) ▸ hx)) μ)) :
    Function.Surjective (fun z : integralSingularCohomology j ((𝓡∂ (n + 1)).boundary M) =>
      integralSingularCohomologyCapProduct j m z
        (integralRelativeConnecting (j + m) ((𝓡∂ (n + 1)).boundary M) μ)) := by
  intro w
  have hN : j + m ≠ 0 := by omega
  rcases ((𝓡∂ (n + 1)).boundary M).eq_empty_or_nonempty with hA | ⟨p₀, hp₀⟩
  · have : IsEmpty ((𝓡∂ (n + 1)).boundary M : Set M) := Set.isEmpty_coe_sort.mpr hA
    have : TotallyDisconnectedSpace ((𝓡∂ (n + 1)).boundary M : Set M) :=
      ⟨fun _ _ _ => Set.subsingleton_of_subsingleton⟩
    have := integralSingularHomology_subsingleton_of_totallyDisconnected m hm
      ((𝓡∂ (n + 1)).boundary M : Set M)
    exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨r, -, hrzero, a, ha, c, hc, hc0, hcr, hrange⟩ :=
    exists_definingFunction_boundary_collar (n := n) (M := M)
  have hrz : ∀ x, r x = 0 ↔ x ∈ (𝓡∂ (n + 1)).boundary M := hrzero
  obtain ⟨μX, hμX⟩ := (bijective_slab_relativeHomologyMap r ha c hc hcr hrange hrz
    (j + m + 1)).2 (integralRelativeHomologyMap (j + m + 1) (ContinuousMap.id M)
      (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M)
        (boundaryUnionSuperlevel (n := n) r a) from fun _ hx => Or.inl hx) μ)
  obtain ⟨O, ⟨φ⟩⟩ := exists_slab_homeomorph_interior r ha c hc hcr hrange hrz
  let _ := IndexTheory.DeRham.boundaryComplChartedSpace (n := n) (M := M)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1)))
      ((slabEnds (n := n) (M := M) a)ᶜ : Set (BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a)) :=
    φ.symm.chartedSpace
  have hgenX := slab_localGenerator r c hc hcr hrange hrz (j + m + 1) μ hgen μX hμX
  have hΦ := surjective_integralRelativeCohomologyCapToAbsolute_of_interior
    (E := EuclideanSpace ℝ (Fin (n + 1))) (isClosed_slabEnds a) (j + 1) m
    (by rw [finrank_euclideanSpace_fin]; omega)
    ((eqToHom (congrArg (fun k => integralRelativeHomology k (slabEnds (n := n) (M := M) a))
      (show j + m + 1 = (j + 1) + m by omega))) μX)
    (fun q hq => generator_eqToHom (show j + m + 1 = (j + 1) + m by omega) μX q hq (hgenX q hq))
    (surjective_slab_interior_homologyMap ha m)
  let e₀ : C(((𝓡∂ (n + 1)).boundary M : Set M), slabEnds (n := n) (M := M) a) :=
    ⟨fun p => ⟨(boundaryToBM p, ⟨0, le_rfl, ha.le⟩), Or.inl rfl⟩, by fun_prop⟩
  obtain ⟨ξ, hξ⟩ := hΦ (integralSingularHomologyMap m
    ((singularSubspaceInclusion (slabEnds (n := n) (M := M) a)).comp e₀) w)
  have hξ0 : integralRelativeToAbsoluteCohomology (j + 1) (slabEnds (n := n) (M := M) a) ξ = 0 := by
    apply injective_slab_restrictCohomology ha (j + 1)
    rw [map_zero]
    exact (integralRelativeCohomology_exact_absolute (j + 1) (slabEnds a)).apply_apply_eq_zero ξ
  obtain ⟨zh, rfl⟩ := (integralRelativeCohomology_exact_relative j (slabEnds a) ξ).mp hξ0
  have h3 := integralRelativeCohomologyCapToAbsolute_connecting (slabEnds (n := n) (M := M) a)
    j m zh μX
  have hξ' : integralRelativeCohomologyCapToAbsolute (slabEnds (n := n) (M := M) a) (j + 1) m
      (integralRelativeCohomologyConnecting j (slabEnds a) zh)
      ((eqToHom (congrArg (fun k => integralRelativeHomology k (slabEnds (n := n) (M := M) a))
        (show j + m + 1 = (j + 1) + m by omega))) μX) =
      integralSingularHomologyMap m
        ((singularSubspaceInclusion (slabEnds (n := n) (M := M) a)).comp e₀) w := hξ
  rw [h3] at hξ'
  obtain ⟨x₀, x₁, hsplit⟩ := exists_eq_add_of_closed_cover' (nearEnd (n := n) (M := M) a)
    (farEnd a) (isClosed_nearEnd a) (isClosed_farEnd a) (disjoint_nearEnd_farEnd ha)
    (nearEnd_union_farEnd a) (j + m) hN
    (integralRelativeConnecting (j + m) (slabEnds (n := n) (M := M) a) μX)
  have hnear := nearEnd_connecting_eq r ha c hc0 hcr hrz (j + m) hN ⟨p₀, hp₀⟩ μ μX hμX x₀ x₁
    hsplit
  obtain ⟨z₀, hz₀⟩ := (bijective_nearEnd_cohomology (n := n) (M := M) ha j).2
    (integralSingularCohomologyMap j (singularSubspaceInclusion (nearEnd a)) zh)
  obtain ⟨z₁, hz₁⟩ := (bijective_farEnd_cohomology (n := n) (M := M) ha j).2
    (integralSingularCohomologyMap j (singularSubspaceInclusion (farEnd a)) zh)
  have hP : integralSingularHomologyMap (j + m) (endsProj (n := n) (M := M) a)
      (integralSingularHomologyMap (j + m) (singularSubspaceInclusion (nearEnd a)) x₀ +
        integralSingularHomologyMap (j + m) (singularSubspaceInclusion (farEnd a)) x₁) = 0 := by
    rw [← hsplit, show endsProj (n := n) (M := M) a =
      (slabProj a).comp (singularSubspaceInclusion (slabEnds a)) from rfl,
      integralSingularHomologyMap_comp, LinearMap.comp_apply,
      (integralRelative_exact_subspace (j + m) (slabEnds a)).apply_apply_eq_zero, map_zero]
  have hsf := cap_split_formula (nearEnd (n := n) (M := M) a) (farEnd a) (endsProj a) j m x₀ x₁
    hP zh z₀ z₁ hz₀ hz₁
  refine ⟨z₀ - z₁, ?_⟩
  change integralSingularCohomologyCapProduct j m (z₀ - z₁)
    (integralRelativeConnecting (j + m) ((𝓡∂ (n + 1)).boundary M) μ) = w
  rw [← hnear, ← hsf, ← hsplit, show endsProj (n := n) (M := M) a =
    (slabProj a).comp (singularSubspaceInclusion (slabEnds a)) from rfl,
    integralSingularHomologyMap_comp, LinearMap.comp_apply, hξ', ← LinearMap.comp_apply,
    ← integralSingularHomologyMap_comp]
  have hid : (slabProj (n := n) (M := M) a).comp
      ((singularSubspaceInclusion (slabEnds (n := n) (M := M) a)).comp e₀) =
      ContinuousMap.id _ := by
    ext p
    rfl
  rw [hid, integralSingularHomologyMap_id, LinearMap.id_apply]

end BoundaryDuality

end IndexTheory.Topology

end

noncomputable section

namespace IndexTheory.DeRham

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.SingularPair
open scoped Manifold ContDiff

section LefschetzPerfect

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [CompactSpace M]

/-- **Left radical of the real Lefschetz pairing (dimension four, degree two).** For a compact
oriented smooth four-manifold `M` with boundary, a real class `x ∈ H²(M, ∂M; ℝ)` with
`⟨x ⌣ y, [M, ∂M]_ℝ⟩ = 0` for all `y ∈ H²(M; ℝ)` is zero. -/
theorem ker_ssetLefschetzPairing_realRelativeFundamentalClass
    (o : ManifoldOrientation (𝓡∂ 4) M 4) :
    LinearMap.ker (ssetLefschetzPairing (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2 2 4 rfl
      (realRelativeFundamentalClass (n := 3) o)) = ⊥ :=
  ker_ssetLefschetzPairing_realRelativeFundamentalClass_of_boundary o
    (IndexTheory.Topology.surjective_cap_connecting_boundary (n := 3) 2 1 rfl one_ne_zero _
      (IndexTheory.Topology.integralRelativeFundamentalClass_localGenerator (n := 3) o))

/-- **Right radical of the real Lefschetz pairing for the canonical class.** A real class
`y ∈ H²(M; ℝ)` with `⟨x ⌣ y, [M, ∂M]_ℝ⟩ = 0` for all `x ∈ H²(M, ∂M; ℝ)` is zero. -/
theorem ker_flip_ssetLefschetzPairing_realRelativeFundamentalClass
    (o : ManifoldOrientation (𝓡∂ 4) M 4) :
    LinearMap.ker (ssetLefschetzPairing (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2 2 4 rfl
      (realRelativeFundamentalClass (n := 3) o)).flip = ⊥ := by
  obtain ⟨c, hc, hclass, hcℝ⟩ := exists_integralRelativeCycle_rep ((𝓡∂ 4).boundary M) 3
    (IndexTheory.Topology.integralRelativeFundamentalClass (n := 3) o)
  have hreal : realRelativeFundamentalClass (n := 3) o = complexCycleClass _ (3 + 1) ⟨_, hcℝ⟩ :=
    realRelativeClass_eq _ 3 _ c hc hcℝ hclass
  rw [hreal]
  refine ker_flip_ssetLefschetzPairing_boundary_eq_bot (n := 3) 2 2 rfl c hc hcℝ ?_
  intro p hp
  have h := IndexTheory.Topology.integralRelativeFundamentalClass_localGenerator (n := 3) o p hp
  rw [← hclass] at h
  exact h

/-- **The real Lefschetz pairing `H²(M, ∂M; ℝ) × H²(M; ℝ) → ℝ` is perfect** for a compact
oriented smooth four-manifold with boundary: both radicals of `(x, y) ↦ ⟨x ⌣ y, [M, ∂M]_ℝ⟩`
vanish. -/
theorem ssetLefschetzPairing_realRelativeFundamentalClass_radicals_eq_bot
    (o : ManifoldOrientation (𝓡∂ 4) M 4) :
    LinearMap.ker (ssetLefschetzPairing (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2 2 4 rfl
        (realRelativeFundamentalClass (n := 3) o)) = ⊥ ∧
      LinearMap.ker (ssetLefschetzPairing (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2 2 4 rfl
        (realRelativeFundamentalClass (n := 3) o)).flip = ⊥ :=
  ⟨ker_ssetLefschetzPairing_realRelativeFundamentalClass o,
    ker_flip_ssetLefschetzPairing_realRelativeFundamentalClass o⟩

end LefschetzPerfect

end IndexTheory.DeRham

end
