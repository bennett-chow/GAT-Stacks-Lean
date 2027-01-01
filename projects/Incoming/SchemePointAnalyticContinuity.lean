/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import SchemePointLocalizationFactor

/-!
# Finite affine-point topology: derived openness and actual morphism continuity

Unelaborated SOURCE. Inputs are actual algebraic open-cover maps and finite
presentations. No analytic chart openness, transition or continuity is input.
-/

noncomputable section
open CategoryTheory Topology MvPolynomial
namespace AlgebraicGeometry.AffineComplexCoordinates

local notation "S" => Spec (CommRingCat.of ℂ)

section Family

variable {X : Scheme} (fX : X ⟶ S) {N : ℕ} (A : Fin N → Type)
  [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)]
  (j : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (j i)]
  (hj : ∀ i, j i ≫ fX = Spec.algebraMap ℂ (A i))
  (n r : Fin N → ℕ)
  (P : ∀ i, Algebra.Presentation ℂ (A i) (Fin (n i)) (Fin (r i)))

/-- Cross-chart preimages of open images are derived from actual principal localization factors. -/
theorem chart_cross_image_open (i k : Fin N) (V : Set (Point (A i)))
    (hV : IsOpen[affineTopology (P i)] V) :
    IsOpen[affineTopology (P k)]
      (coverPointMap fX (j k) (hj k) ⁻¹' (coverPointMap fX (j i) (hj i) '' V)) := by
  let _ : ∀ i, TopologicalSpace (Point (A i)) := fun i => affineTopology (P i)
  apply isOpen_iff_forall_mem_open.mpr
  intro b hb
  obtain ⟨a, ha, heq⟩ := hb
  have hbimage : j k (b.1 (IsLocalRing.closedPoint ℂ)) ∈ Set.range (j i) :=
    ⟨a.1 (IsLocalRing.closedPoint ℂ),
      congrArg (fun t : OverPoint fX => t.1 (IsLocalRing.closedPoint ℂ)) heq⟩
  obtain ⟨f, hf, hsub, φ, hφ⟩ :=
    exists_localized_factor fX (j k) (hj k) (j i) (hj i) b hbimage
  let t : principalDomain f → Point (A i) := fun u =>
    localizedTargetPoint f φ u.1 ((mem_principalDomain_iff f u.1).mp u.2)
  have ht : Continuous t := localized_morphism_continuous f (P k) (P i) φ
  let W : Set (Point (A k)) := Subtype.val '' (t ⁻¹' V)
  have hWo : IsOpen W := (principalDomain_isOpen (P k) f).isOpenMap_subtype_val _
    (hV.preimage ht)
  have hWs : W ⊆ coverPointMap fX (j k) (hj k) ⁻¹'
      (coverPointMap fX (j i) (hj i) '' V) := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨t u, hu, localized_factor_point_eq fX (j k) (hj k) (j i) (hj i)
      f φ hφ u.1 ((mem_principalDomain_iff f u.1).mp u.2)⟩
  have hbf : b ∈ principalDomain f := (mem_principalDomain_iff f b).mpr hf
  have hta : t ⟨b, hbf⟩ = a := by
    apply coverPointMap_injective fX (j i) (hj i)
    exact (localized_factor_point_eq fX (j k) (hj k) (j i) (hj i)
      f φ hφ b hf).trans heq.symm
  have hbW : b ∈ W := by
    refine ⟨⟨b, hbf⟩, ?_, rfl⟩
    change t ⟨b, hbf⟩ ∈ V
    rw [hta]
    exact ha
  exact ⟨W, hWs, hWo, hbW⟩

/-- Thus every actual chart-point map is an open map for the constructed final topology. -/
theorem family_chart_isOpenMap (i : Fin N) :
    @IsOpenMap (Point (A i)) (OverPoint fX) (affineTopology (P i))
      (familyFinalTopology fX A j hj n r P) (coverPointMap fX (j i) (hj i)) := by
  intro V hV
  apply (family_isOpen_iff fX A j hj n r P _).mpr
  intro k
  exact chart_cross_image_open fX A j hj n r P i k V hV

/-- Actual affine chart inclusions are open embeddings; this was not a caller field. -/
theorem family_chart_isOpenEmbedding (i : Fin N) :
    @IsOpenEmbedding (Point (A i)) (OverPoint fX) (affineTopology (P i))
      (familyFinalTopology fX A j hj n r P) (coverPointMap fX (j i) (hj i)) := by
  let _ : ∀ k, TopologicalSpace (Point (A k)) := fun k => affineTopology (P k)
  let _ := familyFinalTopology fX A j hj n r P
  exact .of_continuous_injective_isOpenMap (family_chart_continuous fX A j hj n r P i)
    (coverPointMap_injective fX (j i) (hj i)) (family_chart_isOpenMap fX A j hj n r P i)

/-- Genuine chart image domains are open subsets of the literal original carrier. -/
theorem family_chart_range_open (i : Fin N) :
    IsOpen[familyFinalTopology fX A j hj n r P]
      (Set.range (coverPointMap fX (j i) (hj i))) := by
  let _ : ∀ k, TopologicalSpace (Point (A k)) := fun k => affineTopology (P k)
  let _ := familyFinalTopology fX A j hj n r P
  exact (family_chart_isOpenEmbedding fX A j hj n r P i).isOpen_range

end Family

section TargetFamily

variable {Y : Scheme} (fY : Y ⟶ S) {N : ℕ} (B : Fin N → Type)
  [∀ i, CommRing (B i)] [∀ i, Algebra ℂ (B i)]
  (j : ∀ i, Spec (CommRingCat.of (B i)) ⟶ Y) [∀ i, IsOpenImmersion (j i)]
  (hj : ∀ i, j i ≫ fY = Spec.algebraMap ℂ (B i))
  (n r : Fin N → ℕ)
  (P : ∀ i, Algebra.Presentation ℂ (B i) (Fin (n i)) (Fin (r i)))
  (hc : ∀ y : Y, ∃ i, y ∈ Set.range (j i))

include hc in
/-- Localized principal factors prove continuity of any actual affine-to-original scheme map. -/
theorem affine_to_family_continuous {A : Type} [CommRing A] [Algebra ℂ A] {nA rA : ℕ}
    (PA : Algebra.Presentation ℂ A (Fin nA) (Fin rA))
    (g : Spec (CommRingCat.of A) ⟶ Y) (hg : g ≫ fY = Spec.algebraMap ℂ A) :
    @Continuous (Point A) (OverPoint fY) (affineTopology PA)
      (familyFinalTopology fY B j hj n r P)
      (complexPointMap (Spec.algebraMap ℂ A) fY g hg) := by
  let _ := affineTopology PA
  let _ : ∀ i, TopologicalSpace (Point (B i)) := fun i => affineTopology (P i)
  let _ := familyFinalTopology fY B j hj n r P
  rw [continuous_def]
  intro V hV
  apply isOpen_iff_forall_mem_open.mpr
  intro a ha
  obtain ⟨i, hi⟩ := hc (g (a.1 (IsLocalRing.closedPoint ℂ)))
  obtain ⟨f, hf, hsub, φ, hφ⟩ := exists_localized_factor fY g hg (j i) (hj i) a hi
  let t : principalDomain f → OverPoint fY := fun u =>
    coverPointMap fY (j i) (hj i)
      (localizedTargetPoint f φ u.1 ((mem_principalDomain_iff f u.1).mp u.2))
  have ht : Continuous t := (family_chart_continuous fY B j hj n r P i).comp
    (localized_morphism_continuous f PA (P i) φ)
  let W : Set (Point A) := Subtype.val '' (t ⁻¹' V)
  have hWo : IsOpen W := (principalDomain_isOpen PA f).isOpenMap_subtype_val _
    (hV.preimage ht)
  have hWs : W ⊆ complexPointMap (Spec.algebraMap ℂ A) fY g hg ⁻¹' V := by
    rintro _ ⟨u, hu, rfl⟩
    have he := localized_factor_point_eq fY g hg (j i) (hj i) f φ hφ u.1
      ((mem_principalDomain_iff f u.1).mp u.2)
    exact (congrArg (fun z : OverPoint fY => z ∈ V) he).mp hu
  have haf : a ∈ principalDomain f := (mem_principalDomain_iff f a).mpr hf
  have haW : a ∈ W := by
    refine ⟨⟨a, haf⟩, ?_, rfl⟩
    change t ⟨a, haf⟩ ∈ V
    have he := localized_factor_point_eq fY g hg (j i) (hj i) f φ hφ a hf
    exact (congrArg (fun z : OverPoint fY => z ∈ V) he).mpr ha
  exact ⟨W, hWs, hWo, haW⟩

include hc in
/-- The actual original scheme map is continuous between the two constructed topologies. -/
theorem scheme_morphism_continuous {X : Scheme} (fX : X ⟶ S)
    (p : X ⟶ Y) (hp : p ≫ fY = fX) {NX : ℕ} (A : Fin NX → Type)
    [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)]
    (jX : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X)
    (hjX : ∀ i, jX i ≫ fX = Spec.algebraMap ℂ (A i))
    (nX rX : Fin NX → ℕ)
    (PX : ∀ i, Algebra.Presentation ℂ (A i) (Fin (nX i)) (Fin (rX i))) :
    @Continuous (OverPoint fX) (OverPoint fY)
      (familyFinalTopology fX A jX hjX nX rX PX)
      (familyFinalTopology fY B j hj n r P) (complexPointMap fX fY p hp) := by
  let _ : ∀ i, TopologicalSpace (Point (A i)) := fun i => affineTopology (PX i)
  let _ : ∀ i, TopologicalSpace (Point (B i)) := fun i => affineTopology (P i)
  let _ := familyFinalTopology fY B j hj n r P
  change Continuous[TopologicalSpace.coinduced (familyPointMap fX A jX hjX) inferInstance,
    familyFinalTopology fY B j hj n r P] _
  apply continuous_coinduced_dom.mpr
  apply continuous_sigma
  intro i
  have hgi : (jX i ≫ p) ≫ fY = Spec.algebraMap ℂ (A i) := by
    rw [Category.assoc, hp, hjX]
  have h := affine_to_family_continuous fY B j hj n r P hc (PX i) (jX i ≫ p) hgi
  convert h using 1
  funext a
  apply Subtype.ext
  exact Category.assoc a.1 (jX i) p

/-- A target chart's preimage is the genuine domain defined by the actual original map. -/
theorem original_target_chart_preimage {X : Scheme} (fX : X ⟶ S)
    (p : X ⟶ Y) (hp : p ≫ fY = fX) (i : Fin N) :
    complexPointMap fX fY p hp ⁻¹' Set.range (coverPointMap fY (j i) (hj i)) =
      {a | p (a.1 (IsLocalRing.closedPoint ℂ)) ∈ Set.range (j i)} := by
  simp only [coverPointMap_range]
  rfl

include n r P hc in
/-- Those exact target-chart preimages are open for the actual constructed source topology. -/
theorem original_target_chart_preimage_isOpen {X : Scheme} (fX : X ⟶ S)
    (p : X ⟶ Y) (hp : p ≫ fY = fX) {NX : ℕ} (A : Fin NX → Type)
    [∀ k, CommRing (A k)] [∀ k, Algebra ℂ (A k)]
    (jX : ∀ k, Spec (CommRingCat.of (A k)) ⟶ X)
    (hjX : ∀ k, jX k ≫ fX = Spec.algebraMap ℂ (A k))
    (nX rX : Fin NX → ℕ)
    (PX : ∀ k, Algebra.Presentation ℂ (A k) (Fin (nX k)) (Fin (rX k))) (i : Fin N) :
    IsOpen[familyFinalTopology fX A jX hjX nX rX PX]
      (complexPointMap fX fY p hp ⁻¹' Set.range (coverPointMap fY (j i) (hj i))) := by
  let _ : ∀ k, TopologicalSpace (Point (A k)) := fun k => affineTopology (PX k)
  let _ : ∀ k, TopologicalSpace (Point (B k)) := fun k => affineTopology (P k)
  let _ := familyFinalTopology fX A jX hjX nX rX PX
  let _ := familyFinalTopology fY B j hj n r P
  exact (family_chart_range_open fY B j hj n r P i).preimage
    (scheme_morphism_continuous fY B j hj n r P hc fX p hp A jX hjX nX rX PX)

include hc in
/-- Two actual finite covers construct the same topology on the same original point subtype. -/
theorem familyTopology_eq {NA : ℕ} (A : Fin NA → Type)
    [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)]
    (jA : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (jA i)]
    (hjA : ∀ i, jA i ≫ fY = Spec.algebraMap ℂ (A i))
    (nA rA : Fin NA → ℕ)
    (PA : ∀ i, Algebra.Presentation ℂ (A i) (Fin (nA i)) (Fin (rA i)))
    (hcA : ∀ y : Y, ∃ i, y ∈ Set.range (jA i)) :
    familyFinalTopology fY A jA hjA nA rA PA = familyFinalTopology fY B j hj n r P := by
  have hAB := scheme_morphism_continuous fY B j hj n r P hc fY
    (𝟙 Y) (Category.id_comp fY) A jA hjA nA rA PA
  have hBA := scheme_morphism_continuous fY A jA hjA nA rA PA hcA fY
    (𝟙 Y) (Category.id_comp fY) B j hj n r P
  have hid : complexPointMap fY fY (𝟙 Y) (Category.id_comp fY) = id := by
    funext a
    apply Subtype.ext
    exact Category.comp_id a.1
  rw [hid] at hAB hBA
  exact le_antisymm (continuous_id_iff_le.mp hAB) (continuous_id_iff_le.mp hBA)

end TargetFamily
end AlgebraicGeometry.AffineComplexCoordinates
end
