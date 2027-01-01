import IndexTheory.Topology.LefschetzBoundarySignature
import IndexTheory.DeRham.SSetCohomologyMap

/-!
# Cohomology of the interior of a compact manifold with boundary

Homotopy equivalences induce bijections on real singular cohomology. A collar lift shows that the
superlevel sets of a boundary defining function are deformation retracts, and restriction
`H^k(K; ℝ) → H^k(int K; ℝ)` is bijective for a compact manifold with boundary.
-/
noncomputable section

open Set CategoryTheory Topology
open scoped Manifold ContDiff Topology

namespace IndexTheory.DeRham

open AlgebraicTopology in
private theorem isIso_singularHomologyMap_of_homotopyEquiv'
    {X Y : TopCat.{0}} (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj (ModuleCat.of ℝ (ULift.{0} ℝ))).map
      (TopCat.ofHom e.toFun)) := by
  let H := (singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj (ModuleCat.of ℝ (ULift.{0} ℝ))
  refine ⟨⟨H.map (TopCat.ofHom e.invFun), ?_, ?_⟩⟩
  · rw [← Functor.map_comp]
    have h : TopCat.Homotopy (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) (𝟙 X) :=
      e.left_inv.some
    exact (h.congr_homologyMap_singularChainComplexFunctor _ n).trans (H.map_id X)
  · rw [← Functor.map_comp]
    have h : TopCat.Homotopy (TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun) (𝟙 Y) :=
      e.right_inv.some
    exact (h.congr_homologyMap_singularChainComplexFunctor _ n).trans (H.map_id Y)

/-- **Homotopy invariance of real singular cohomology.** -/
theorem bijective_ssetCohomologyPullback_of_homotopyEquiv {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (k : ℕ) :
    Function.Bijective (ssetCohomologyPullback
      (TopCat.toSSet.map (TopCat.ofHom (X := TopCat.of X) (Y := TopCat.of Y) e.toFun)) k) := by
  have hiso := isIso_singularHomologyMap_of_homotopyEquiv' (X := TopCat.of X) (Y := TopCat.of Y) e k
  have hb : Function.Bijective (SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom (X := TopCat.of X) (Y := TopCat.of Y) e.toFun))
      (ModuleCat.of ℝ (ULift.{0} ℝ)) k) := by
    have : IsIso (SSet.homologyMap
        (TopCat.toSSet.map (TopCat.ofHom (X := TopCat.of X) (Y := TopCat.of Y) e.toFun))
        (ModuleCat.of ℝ (ULift.{0} ℝ)) k) := hiso
    exact ConcreteCategory.bijective_of_isIso _
  let L := LinearEquiv.ofBijective (SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom (X := TopCat.of X) (Y := TopCat.of Y) e.toFun))
      (ModuleCat.of ℝ (ULift.{0} ℝ)) k).hom hb
  have hcomp : ⇑(ssetKroneckerPairing (TopCat.toSSet.obj (TopCat.of X)) k) ∘
      ⇑(ssetCohomologyPullback
        (TopCat.toSSet.map (TopCat.ofHom (X := TopCat.of X) (Y := TopCat.of Y) e.toFun)) k) =
      ⇑L.dualMap ∘ ⇑(ssetKroneckerPairing (TopCat.toSSet.obj (TopCat.of Y)) k) := by
    funext α
    apply LinearMap.ext
    intro z
    exact ssetKroneckerPairing_ssetCohomologyPullback _ k α z
  have hP : Function.Bijective (ssetKroneckerPairing (TopCat.toSSet.obj (TopCat.of X)) k) :=
    ⟨ssetKroneckerPairing_injective k, ssetKroneckerPairing_surjective k⟩
  have hQ : Function.Bijective (ssetKroneckerPairing (TopCat.toSSet.obj (TopCat.of Y)) k) :=
    ⟨ssetKroneckerPairing_injective k, ssetKroneckerPairing_surjective k⟩
  apply (hP.of_comp_iff' _).mp
  rw [hcomp]
  exact L.dualMap.bijective.comp hQ

end IndexTheory.DeRham

namespace IndexTheory.Topology

section CollarLift

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (r : C(X, ℝ)) {a b : ℝ}
  (c : C(Y × Icc (0 : ℝ) a, X)) (hc : IsEmbedding c)

theorem collarLift_mem (hb0 : 0 ≤ b) (hba : b ≤ a) (t : unitInterval) (q : Icc (0 : ℝ) a) :
    max q.val (t.val * b) ∈ Icc (0 : ℝ) a :=
  ⟨le_max_of_le_left q.2.1, max_le q.2.2 (by nlinarith [t.2.1, t.2.2])⟩

open Classical in
/-- Push the collar coordinate up to at least `t b`; points outside the collar are fixed. -/
def collarLift (hb0 : 0 ≤ b) (hba : b ≤ a) (p : unitInterval × X) : X :=
  if hx : p.2 ∈ range c then
    c ((hc.toHomeomorph.symm ⟨p.2, hx⟩).1,
      ⟨max (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val (p.1.val * b),
        collarLift_mem hb0 hba p.1 (hc.toHomeomorph.symm ⟨p.2, hx⟩).2⟩)
  else p.2

theorem collarLift_apply_symm (x : X) (hx : x ∈ range c) :
    c (hc.toHomeomorph.symm ⟨x, hx⟩) = x :=
  congrArg Subtype.val (hc.toHomeomorph.apply_symm_apply ⟨x, hx⟩)

variable {r c hc}

theorem collarLift_symm_height (hr : ∀ q, r (c q) = q.2.val) (x : X) (hx : x ∈ range c) :
    (hc.toHomeomorph.symm ⟨x, hx⟩).2.val = r x := by
  rw [← hr, collarLift_apply_symm c hc x hx]

theorem collarLift_height (hr : ∀ q, r (c q) = q.2.val) (hb0 : 0 ≤ b) (hba : b ≤ a)
    (p : unitInterval × X) (hx : p.2 ∈ range c) :
    r (collarLift c hc hb0 hba p) = max (r p.2) (p.1.val * b) := by
  simp only [collarLift, dite_eq_left hx]
  rw [hr]
  change max (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val (p.1.val * b) = _
  rw [collarLift_symm_height hr p.2 hx]

theorem collarLift_eq_self (hr : ∀ q, r (c q) = q.2.val) (hb0 : 0 ≤ b) (hba : b ≤ a)
    (p : unitInterval × X) (hp : p.1.val * b ≤ r p.2) : collarLift c hc hb0 hba p = p.2 := by
  by_cases hx : p.2 ∈ range c
  · simp only [collarLift, dite_eq_left hx]
    have hq : ((hc.toHomeomorph.symm ⟨p.2, hx⟩).1,
        (⟨max (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val (p.1.val * b),
          collarLift_mem hb0 hba p.1 (hc.toHomeomorph.symm ⟨p.2, hx⟩).2⟩ : Icc (0 : ℝ) a)) =
        hc.toHomeomorph.symm ⟨p.2, hx⟩ := by
      refine Prod.ext rfl (Subtype.ext ?_)
      change max (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val (p.1.val * b) =
        (hc.toHomeomorph.symm ⟨p.2, hx⟩).2.val
      rw [collarLift_symm_height hr p.2 hx]
      exact max_eq_left hp
    rw [hq, collarLift_apply_symm c hc p.2 hx]
  · simp only [collarLift, hx, ↓reduceDIte]

theorem continuousOn_collarLift (hb0 : 0 ≤ b) (hba : b ≤ a) :
    ContinuousOn (collarLift c hc hb0 hba) (univ ×ˢ range c) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (univ ×ˢ range c).domRestrict (collarLift c hc hb0 hba) =
      fun p => c ((hc.toHomeomorph.symm ⟨p.val.2, p.property.2⟩).1,
        ⟨max (hc.toHomeomorph.symm ⟨p.val.2, p.property.2⟩).2.val (p.val.1.val * b),
          collarLift_mem hb0 hba p.val.1 (hc.toHomeomorph.symm ⟨p.val.2, p.property.2⟩).2⟩) := by
    funext p
    simp only [domRestrict_apply, collarLift, dite_eq_left p.property.2]
  rw [heq]
  have hw : Continuous fun p : (univ ×ˢ range c : Set (unitInterval × X)) =>
      hc.toHomeomorph.symm ⟨p.val.2, p.property.2⟩ :=
    hc.toHomeomorph.symm.continuous.comp
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  refine c.continuous.comp ((continuous_fst.comp hw).prodMk (Continuous.subtype_mk ?_ _))
  exact (continuous_subtype_val.comp (continuous_snd.comp hw)).max
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).mul
      continuous_const)

theorem continuous_collarLift (hr : ∀ q, r (c q) = q.2.val) (hcl : IsClosed (range c))
    (hb0 : 0 ≤ b) (hba : b ≤ a) (hrange : range c = {x | r x ≤ a}) :
    Continuous (collarLift c hc hb0 hba) := by
  have h2 : ContinuousOn (collarLift c hc hb0 hba) (univ ×ˢ {x | b ≤ r x}) := by
    refine continuous_snd.continuousOn.congr fun p hp => ?_
    refine collarLift_eq_self hr hb0 hba p ?_
    have h1 : p.1.val * b ≤ b := by nlinarith [p.1.2.1, p.1.2.2]
    exact h1.trans hp.2
  have hu : (univ ×ˢ range c) ∪ (univ ×ˢ {x | b ≤ r x}) = (univ : Set (unitInterval × X)) := by
    refine eq_univ_of_forall fun p => ?_
    by_cases h : r p.2 ≤ a
    · exact Or.inl ⟨mem_univ _, by rw [hrange]; exact h⟩
    · exact Or.inr ⟨mem_univ _, le_trans hba (le_of_lt (not_le.mp h))⟩
  have h := (continuousOn_collarLift hb0 hba).union_of_isClosed h2 (isClosed_univ.prod hcl)
    (isClosed_univ.prod (isClosed_le continuous_const r.continuous))
  rw [hu, continuousOn_univ] at h
  exact h

include hc in
/-- **The superlevel set `{r ≥ b}` is a deformation retract** of every `r`-upward-closed set
containing it. -/
theorem exists_homotopyEquiv_superlevel (hr : ∀ q, r (c q) = q.2.val) (hcl : IsClosed (range c))
    (hrange : range c = {x | r x ≤ a}) (hb : 0 < b) (hba : b ≤ a) {B : Set X}
    (hB : ∀ x y, x ∈ B → r x ≤ r y → y ∈ B) (hAB : {x | b ≤ r x} ⊆ B) :
    ∃ e : ContinuousMap.HomotopyEquiv {x | b ≤ r x} B, ∀ x, (e x : X) = x := by
  have hcont := continuous_collarLift hr hcl hb.le hba hrange (hc := hc)
  have hup : ∀ p : unitInterval × X, r p.2 ≤ r (collarLift c hc hb.le hba p) := by
    intro p
    by_cases hx : p.2 ∈ range c
    · rw [collarLift_height hr hb.le hba p hx]
      exact le_max_left _ _
    · rw [show collarLift c hc hb.le hba p = p.2 by simp only [collarLift, hx, ↓reduceDIte]]
  refine exists_homotopyEquiv_inclusion_of_deformation hAB (collarLift c hc hb.le hba)
    hcont.continuousOn ?_ ?_ ?_ ?_
  · intro x _
    apply collarLift_eq_self hr hb.le hba (0, x)
    change (0 : ℝ) * b ≤ r x
    rw [zero_mul]
    by_cases hx : x ∈ range c
    · rw [← collarLift_symm_height hr x hx]
      exact (hc.toHomeomorph.symm ⟨x, hx⟩).2.2.1
    · have : ¬ r x ≤ a := by rw [hrange] at hx; exact hx
      linarith
  · intro x _
    change b ≤ r (collarLift c hc hb.le hba (1, x))
    by_cases hx : x ∈ range c
    · rw [collarLift_height hr hb.le hba (1, x) hx]
      exact le_max_of_le_right (by simp)
    · rw [show collarLift c hc hb.le hba (1, x) = x by simp only [collarLift, hx, ↓reduceDIte]]
      have : ¬ r x ≤ a := by rw [hrange] at hx; exact hx
      linarith
  · intro t x hx
    exact hB x _ hx (hup (t, x))
  · intro t x hx
    apply collarLift_eq_self hr hb.le hba (t, x)
    have hx' : b ≤ r x := hx
    have : t.val * b ≤ b := by nlinarith [t.2.1, t.2.2]
    exact this.trans hx'

end CollarLift

end IndexTheory.Topology

namespace IndexTheory.DeRham

section InteriorCohomology

variable {n : ℕ} {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace (n + 1)) K]
  [IsManifold (𝓡∂ (n + 1)) ∞ K] [T2Space K] [CompactSpace K]

/-- **The interior carries the cohomology of a compact manifold with boundary**: pulling back
along the inclusion `int K → K` is bijective on real singular cohomology. -/
theorem bijective_ssetCohomologyPullback_interior (k : ℕ) :
    Function.Bijective (ssetCohomologyPullback (TopCat.toSSet.map (TopCat.ofHom
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(Topology.interiorOpens (n := n) (M := K), K)))) k) := by
  obtain ⟨r, hrn, hrzero, a, ha, c, hc, -, hcr, hrange⟩ :=
    Topology.exists_definingFunction_boundary_collar (n := n) (M := K)
  have hbd : ∀ x : K, x ∈ (Topology.interiorOpens (n := n) (M := K) : Set K) ↔ 0 < r x := by
    intro x
    change ¬ (𝓡∂ (n + 1)).IsBoundaryPoint x ↔ 0 < r x
    rw [← hrzero]
    exact ⟨fun h => lt_of_le_of_ne (hrn x) (Ne.symm h), fun h => h.ne'⟩
  obtain ⟨eU, heU⟩ := Topology.exists_homotopyEquiv_superlevel (hc := hc.isEmbedding) hcr
    hc.isClosed_range hrange ha le_rfl (B := (Topology.interiorOpens (n := n) (M := K) : Set K))
    (fun x y hx hxy => (hbd y).mpr (lt_of_lt_of_le ((hbd x).mp hx) hxy))
    (fun x hx => (hbd x).mpr (lt_of_lt_of_le ha hx))
  obtain ⟨eK, heK⟩ := Topology.exists_homotopyEquiv_superlevel (hc := hc.isEmbedding) hcr
    hc.isClosed_range hrange ha le_rfl (B := (univ : Set K)) (fun _ _ _ _ => trivial)
    (subset_univ _)
  let eK' := eK.trans (Homeomorph.Set.univ K).toHomotopyEquiv
  have hcomp : TopCat.toSSet.map (TopCat.ofHom (X := TopCat.of {x | a ≤ r x}) (Y := TopCat.of K)
      eK'.toFun) =
      TopCat.toSSet.map (TopCat.ofHom (X := TopCat.of {x | a ≤ r x})
        (Y := TopCat.of (Topology.interiorOpens (n := n) (M := K))) eU.toFun) ≫
      TopCat.toSSet.map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(Topology.interiorOpens (n := n) (M := K), K))) := by
    rw [← Functor.map_comp]
    congr 1
    ext x
    change ((eK x : univ) : K) = ((eU x : Topology.interiorOpens (n := n) (M := K)) : K)
    rw [heK, heU]
  have hU := bijective_ssetCohomologyPullback_of_homotopyEquiv eU k
  have hK := bijective_ssetCohomologyPullback_of_homotopyEquiv eK' k
  rw [hcomp] at hK
  refine (hU.of_comp_iff' _).mp ?_
  have hf : ⇑(ssetCohomologyPullback (TopCat.toSSet.map (TopCat.ofHom
      (X := TopCat.of {x | a ≤ r x})
      (Y := TopCat.of (Topology.interiorOpens (n := n) (M := K))) eU.toFun)) k) ∘
      ⇑(ssetCohomologyPullback (TopCat.toSSet.map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(Topology.interiorOpens (n := n) (M := K), K)))) k) =
      ⇑(ssetCohomologyPullback (TopCat.toSSet.map (TopCat.ofHom
        (X := TopCat.of {x | a ≤ r x})
        (Y := TopCat.of (Topology.interiorOpens (n := n) (M := K))) eU.toFun) ≫
        TopCat.toSSet.map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(Topology.interiorOpens (n := n) (M := K), K)))) k) := by
    funext x
    exact (ssetCohomologyPullback_comp _ _ k x).symm
  rw [hf]
  exact hK

end InteriorCohomology

end IndexTheory.DeRham
