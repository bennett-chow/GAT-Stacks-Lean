import IndexTheory.Geometry.ClosedAPSInteriorKernel
import IndexTheory.Geometry.ClosedAPSPositiveKernel
import IndexTheory.Geometry.APSMinusAmbientKernel
import IndexTheory.Geometry.APSPlusAmbientKernel
import IndexTheory.Geometry.SignatureLiftRepresentative
import IndexTheory.Geometry.WhitneyInteriorRestrictionKernel
import IndexTheory.Geometry.APSZeroModeCondition
import Mathlib.LinearAlgebra.Isomorphisms

/-! # The actual closed APS zero graphs and geometric interior kernels -/
noncomputable section
open Classical Set Bundle Manifold DifferentialGeometry TopologicalSpace Filter
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace IndexTheory
open Collar
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  (W : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M)
  (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
  (hside : ∀ y t, t ∈ Ioo (-ε) ε → (c (y,t) ∈ K ↔ t ≤ 0))
  (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
  (χ : C^∞⟮((𝓡 3).prod 𝓘(ℝ)), Y × ℝ; 𝓘(ℝ), ℝ⟯)
  (hχ : tsupport χ ⊆ c.source)
  {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
  {B : Set (Y × ℝ)} (hB : IsOpen B) (hboundary : ∀ y, (y,0) ∈ B)
  (hχB : ∀ p ∈ B, χ p = 1)
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
  [IsManifold (𝓡 4) ∞ N]
local notation "FormsN" => DifferentialForm (𝓡 4) N 0 × DifferentialForm (𝓡 4) N 1 ×
  DifferentialForm (𝓡 4) N 2 × DifferentialForm (𝓡 4) N 3 × DifferentialForm (𝓡 4) N 4
variable (gN : SmoothRiemannianMetric (𝓡 4) N) (oN : ManifoldOrientation (𝓡 4) N 4)
  (F : N ≃ₘ⟮𝓡 4,𝓡 4⟯ (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M))
  (hFi : ∀ x v w, (g.restrictOpen (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M)).inner (F x)
    (mfderiv (𝓡 4) (𝓡 4) F x v) (mfderiv (𝓡 4) (𝓡 4) F x w) = gN.inner x v w)
  (hFo : ∀ x, Orientation.map (Fin 4)
    ((F.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
    (oN.orientation x) = (o.restrictOpen (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M)).orientation (F x))
  {ĝ : SmoothRiemannianMetric (𝓡 4) N}
  {E : CylindricalEnd N Y ĝ oN h oY} (S : IdElongation E gN)
  (hSε : S.ε = ε) (hSc : ∀ q ∈ univ ×ˢ Ioo (-ε) 0, (F (S.c q) : M) = c q)

local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4


private theorem exists_equiv_of_compatible_restrictions
    {A B C : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C]
    (f : A →ₗ[ℝ] B) (g : A →ₗ[ℝ] C) (P : Submodule ℝ B) (Q : Submodule ℝ C)
    (hker : ∀ a, f a = 0 ↔ g a = 0)
    (hP : ∀ b : P, ∃ a, f a = b ∧ g a ∈ Q)
    (hQ : ∀ c : Q, ∃ a, g a = c ∧ f a ∈ P) :
    ∃ e : P ≃ₗ[ℝ] Q, ∀ a (ha : f a ∈ P) (hb : g a ∈ Q),
      e ⟨f a,ha⟩ = ⟨g a,hb⟩ := by
  let R := LinearMap.range (f.prod g) ⊓ P.prod Q
  let p : R →ₗ[ℝ] P :=
    { toFun := fun r => ⟨r.val.1,r.property.2.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let q : R →ₗ[ℝ] Q :=
    { toFun := fun r => ⟨r.val.2,r.property.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hp : Function.Injective p := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro r hr
    have hpz : r.val.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hr)
    obtain ⟨a,ha⟩ := r.property.1
    have hfa : f a = 0 := (congrArg Prod.fst ha).trans hpz
    have hga : r.val.2 = 0 := (congrArg Prod.snd ha).symm.trans ((hker a).mp hfa)
    change r = 0
    exact Subtype.ext (Prod.ext hpz hga)
  have hq : Function.Injective q := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro r hr
    have hqz : r.val.2 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hr)
    obtain ⟨a,ha⟩ := r.property.1
    have hga : g a = 0 := (congrArg Prod.snd ha).trans hqz
    have hfa : r.val.1 = 0 := (congrArg Prod.fst ha).symm.trans ((hker a).mpr hga)
    change r = 0
    exact Subtype.ext (Prod.ext hfa hqz)
  have hpS : Function.Surjective p := by
    intro b
    obtain ⟨a,ha,hga⟩ := hP b
    refine ⟨⟨(f a,g a),⟨⟨a,rfl⟩,?_,hga⟩⟩,Subtype.ext ha⟩
    exact ha.symm ▸ b.property
  have hqS : Function.Surjective q := by
    intro c
    obtain ⟨a,ha,hfa⟩ := hQ c
    refine ⟨⟨(f a,g a),⟨⟨a,rfl⟩,hfa,?_⟩⟩,Subtype.ext ha⟩
    exact ha.symm ▸ c.property
  let ep := LinearEquiv.ofBijective p ⟨hp,hpS⟩
  let eq := LinearEquiv.ofBijective q ⟨hq,hqS⟩
  refine ⟨ep.symm.trans eq,fun a ha hb => ?_⟩
  let r : R := ⟨(f a,g a),⟨⟨a,rfl⟩,ha,hb⟩⟩
  change eq (ep.symm (ep r)) = q r
  rw [ep.symm_apply_apply]
  rfl


omit [T2Space M] [SigmaCompactSpace M] [CompactSpace K] in
private def interiorPullLinear : FormsM →ₗ[ℝ] FormsN :=
  let φ : N → M := fun x => F x
  let hφ : ContMDiff (𝓡 4) (𝓡 4) ∞ φ := contMDiff_subtype_val.comp F.contMDiff
  (DifferentialForm.pullbackLinearMap φ hφ 0).prodMap
    ((DifferentialForm.pullbackLinearMap φ hφ 1).prodMap
      ((DifferentialForm.pullbackLinearMap φ hφ 2).prodMap
        ((DifferentialForm.pullbackLinearMap φ hφ 3).prodMap
          (DifferentialForm.pullbackLinearMap φ hφ 4))))

include WY hε hsrc hside hfr hc hχV hB hboundary hχB hFi hFo hSε hSc in
/-- The zero part of the actual negative closed APS graph is linearly equivalent to the
negative geometric APS kernel of the tied interior elongation. The equivalence is restriction
of the same ambient smooth representative. -/
theorem IdElongation.exists_closedAPSMinusGraphEquiv :
    ∃ e : ((apsMinusCore W K g o h oY c χ hχ).topologicalClosure.comap
      (LinearMap.inl ℝ (K →ᵇ Whitney.FormFibre4 W.n) (K →ᵇ Whitney.FormFibre4 W.n))) ≃ₗ[ℝ]
        S.kerAPSMinus,
      ∀ u : ((apsMinusCore W K g o h oY c χ hχ).topologicalClosure.comap
        (LinearMap.inl ℝ (K →ᵇ Whitney.FormFibre4 W.n) (K →ᵇ Whitney.FormFibre4 W.n))),
        ∃ γ : FormsM, W.formRestriction4 K γ = (u : K →ᵇ Whitney.FormFibre4 W.n) ∧
        pullbackT (fun x : N => (F x : M)) (contMDiff_subtype_val.comp F.contMDiff) γ =
          (e u : FormsN) := by
  let G := (apsMinusCore W K g o h oY c χ hχ).topologicalClosure.comap
    (LinearMap.inl ℝ (K →ᵇ Whitney.FormFibre4 W.n) (K →ᵇ Whitney.FormFibre4 W.n))
  let L := interiorPullLinear K F
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hdense : K ⊆ closure (_root_.interior K) := by
    rw [closure_interior_productNeckDomain c hε hsrc hK.isClosed hside hfr]
  have hP (u : G) : ∃ γ : FormsM, W.formRestriction4 K γ = u ∧ L γ ∈ S.kerAPSMinus := by
    obtain ⟨f,hfm,hfD,hfAPS,hfval⟩ := exists_apsMinusSolution_of_mem_closedGraph
      WY W K g o h oY c hε hsrc hside hfr χ hχ hc hχV hB hboundary hχB
      gN oN F hFi hFo S.toIso hSε hSc u u.property
    obtain ⟨γ,_,_,_,_,hγf⟩ := S.toIso.exists_ambientAPSMinus_of_solution
      WY W K g o h oY c hε hsrc hside hfr χ hχ hc hχV hB hboundary hχB
      gN oN F hFi hFo hSε hSc f hfm hfD hfAPS
    have hγu := formRestriction4_eq_of_lifted_reconstruction W K g o
      ((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0))
      u.property hdense F f hfval γ hγf
    refine ⟨γ,hγu,?_⟩
    change pullbackT (fun x : N => (F x : M)) (contMDiff_subtype_val.comp F.contMDiff) γ ∈ _
    rw [hγf]
    exact ⟨hfm,hfD,hfAPS⟩
  have hQ (f : S.kerAPSMinus) : ∃ γ : FormsM, L γ = f ∧ W.formRestriction4 K γ ∈ G := by
    obtain ⟨γ,hγm,hγAPS,_,hγD2,hγf⟩ := S.toIso.exists_ambientAPSMinus_of_solution
      WY W K g o h oY c hε hsrc hside hfr χ hχ hc hχV hB hboundary hχB
      gN oN F hFi hFo hSε hSc f f.property.1 f.property.2.1 f.property.2.2
    refine ⟨γ,hγf,?_⟩
    change (W.formRestriction4 K γ,0) ∈ (apsMinusCore W K g o h oY c χ hχ).topologicalClosure
    apply (apsMinusCore W K g o h oY c χ hχ).le_topologicalClosure
    exact ⟨γ,⟨hγm,hγAPS⟩,Prod.ext rfl ((W.formRestriction4_eq_zero_iff K _).mpr hγD2)⟩
  obtain ⟨e,he⟩ := exists_equiv_of_compatible_restrictions
    (W.formRestriction4 K) L G S.kerAPSMinus
    (fun γ => formRestriction4_eq_zero_iff_interiorPullback_eq_zero W K hdense F γ) hP hQ
  refine ⟨e,fun u => ?_⟩
  obtain ⟨γ,hγu,hγL⟩ := hP u
  have hγG : W.formRestriction4 K γ ∈ G := hγu.symm ▸ u.property
  refine ⟨γ,hγu,?_⟩
  have hh := congrArg Subtype.val (he γ hγG hγL)
  have hu : (⟨W.formRestriction4 K γ,hγG⟩ : G) = u := Subtype.ext hγu
  rw [hu] at hh
  exact hh.symm

include WY hε hsrc hside hfr hc hχV hB hboundary hχB hFi hFo hSε hSc in
private theorem IdElongation.plusGraph_ambient_left (u : ((apsPlusCore W K g o h oY c χ hχ).topologicalClosure.comap
      (LinearMap.inl ℝ (K →ᵇ Whitney.FormFibre4 W.n) (K →ᵇ Whitney.FormFibre4 W.n)))) :
    ∃ γ : FormsM, W.formRestriction4 K γ = u ∧ interiorPullLinear K F γ ∈ (S.kerAPSPlus.map S.reverse.kerAPSMinus.subtype) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hdense : K ⊆ closure (_root_.interior K) := by
    rw [closure_interior_productNeckDomain c hε hsrc hK.isClosed hside hfr]
  obtain ⟨f,hfp,hfD,hfModes,hfval⟩ := exists_apsPlusSolution_of_mem_closedGraph
    WY W K g o h oY c hε hsrc hside hfr χ hχ hc hχV hB hboundary hχB
    gN oN F hFi hFo S.reverse.toIso hSε hSc u u.property
  obtain ⟨γ,_,_,_,_,hγf⟩ := S.reverse.toIso.exists_ambientAPSPlus_of_solution
    WY W K g o h oY c hε hsrc hside hfr χ hχ hc hχV hB hboundary hχB
    gN oN F hFi hFo hSε hSc f hfp hfD hfModes
  have hγu := formRestriction4_eq_of_lifted_reconstruction W K g o
    ((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0))
    u.property hdense F f hfval γ hγf
  have hfm : f ∈ S.reverse.kerAPSMinus := by
    refine ⟨?_,?_,fun i hi => hfModes i hi.le⟩
    · rw [signatureComplex4_minus_opposite]
      exact hfp
    · rw [signatureComplex4_dirac_opposite]
      exact hfD
  let f0 : S.reverse.kerAPSMinus := ⟨f,hfm⟩
  have hf0 : f0 ∈ S.kerAPSPlus :=
    (S.reverse.mem_kerAPSMinusL2_iff_nonpositiveModes f0).mpr hfModes
  exact ⟨γ,hγu,⟨f0,hf0,hγf.symm⟩⟩

omit [SigmaCompactSpace M] in
include WY hε hsrc hside hfr hc hχV hB hboundary hχB hFi hFo hSε hSc in
private theorem IdElongation.plusGraph_ambient_right (f : (S.kerAPSPlus.map S.reverse.kerAPSMinus.subtype)) :
    ∃ γ : FormsM, interiorPullLinear K F γ = f ∧ W.formRestriction4 K γ ∈ ((apsPlusCore W K g o h oY c χ hχ).topologicalClosure.comap
      (LinearMap.inl ℝ (K →ᵇ Whitney.FormFibre4 W.n) (K →ᵇ Whitney.FormFibre4 W.n))) := by
  obtain ⟨f0,hf0,hf0e⟩ := f.property
  have hfp : (f0 : FormsN) ∈ (signatureComplex4 gN oN).plus := by
    have hh := f0.property.1
    rw [signatureComplex4_minus_opposite] at hh
    exact hh
  have hfD : (signatureComplex4 gN oN).dirac (f0 : FormsN) = 0 := by
    have hh := f0.property.2.1
    rw [signatureComplex4_dirac_opposite] at hh
    exact hh
  have hfModes := (S.reverse.mem_kerAPSMinusL2_iff_nonpositiveModes f0).mp hf0
  obtain ⟨γ,hγp,hγAPS,_,hγD2,hγf⟩ := S.reverse.toIso.exists_ambientAPSPlus_of_solution
    WY W K g o h oY c hε hsrc hside hfr χ hχ hc hχV hB hboundary hχB
    gN oN F hFi hFo hSε hSc f0 hfp hfD hfModes
  refine ⟨γ,hγf.trans hf0e,?_⟩
  change (W.formRestriction4 K γ,0) ∈ (apsPlusCore W K g o h oY c χ hχ).topologicalClosure
  apply (apsPlusCore W K g o h oY c χ hχ).le_topologicalClosure
  exact ⟨γ,⟨hγp,hγAPS⟩,Prod.ext rfl ((W.formRestriction4_eq_zero_iff K _).mpr hγD2)⟩

include WY hε hsrc hside hfr hc hχV hB hboundary hχB hFi hFo hSε hSc in
/-- The zero part of the actual positive closed APS graph is linearly equivalent to the
positive geometric APS kernel, retaining the exclusion of the boundary zero modes. -/
theorem IdElongation.exists_closedAPSPlusGraphEquiv :
    ∃ e : ((apsPlusCore W K g o h oY c χ hχ).topologicalClosure.comap
      (LinearMap.inl ℝ (K →ᵇ Whitney.FormFibre4 W.n) (K →ᵇ Whitney.FormFibre4 W.n))) ≃ₗ[ℝ]
        S.kerAPSPlus,
      ∀ u : ((apsPlusCore W K g o h oY c χ hχ).topologicalClosure.comap
        (LinearMap.inl ℝ (K →ᵇ Whitney.FormFibre4 W.n) (K →ᵇ Whitney.FormFibre4 W.n))),
        ∃ γ : FormsM, W.formRestriction4 K γ = (u : K →ᵇ Whitney.FormFibre4 W.n) ∧
        pullbackT (fun x : N => (F x : M)) (contMDiff_subtype_val.comp F.contMDiff) γ =
          ((e u : S.reverse.kerAPSMinus) : FormsN) := by
  let G := (apsPlusCore W K g o h oY c χ hχ).topologicalClosure.comap
    (LinearMap.inl ℝ (K →ᵇ Whitney.FormFibre4 W.n) (K →ᵇ Whitney.FormFibre4 W.n))
  let Q := S.kerAPSPlus.map S.reverse.kerAPSMinus.subtype
  let L := interiorPullLinear K F
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hdense : K ⊆ closure (_root_.interior K) := by
    rw [closure_interior_productNeckDomain c hε hsrc hK.isClosed hside hfr]
  have hP (u : G) : ∃ γ : FormsM, W.formRestriction4 K γ = u ∧ L γ ∈ Q :=
    S.plusGraph_ambient_left WY W K g o h oY c hε hsrc hside hfr χ hχ hc hχV hB hboundary hχB
      gN oN F hFi hFo hSε hSc u
  have hQ (f : Q) : ∃ γ : FormsM, L γ = f ∧ W.formRestriction4 K γ ∈ G :=
    S.plusGraph_ambient_right WY W K g o h oY c hε hsrc hside hfr χ hχ hc hχV hB hboundary hχB
      gN oN F hFi hFo hSε hSc f
  obtain ⟨e0,he⟩ := exists_equiv_of_compatible_restrictions
    (W.formRestriction4 K) L G Q
    (fun γ => formRestriction4_eq_zero_iff_interiorPullback_eq_zero W K hdense F γ) hP hQ
  let eQ := Submodule.equivMapOfInjective S.reverse.kerAPSMinus.subtype
    Subtype.val_injective S.kerAPSPlus
  let e := e0.trans eQ.symm
  refine ⟨e,fun u => ?_⟩
  obtain ⟨γ,hγu,hγL⟩ := hP u
  have hγG : W.formRestriction4 K γ ∈ G := hγu.symm ▸ u.property
  refine ⟨γ,hγu,?_⟩
  have hh := congrArg Subtype.val (he γ hγG hγL)
  have hu : (⟨W.formRestriction4 K γ,hγG⟩ : G) = u := Subtype.ext hγu
  rw [hu] at hh
  have hq : ((e u : S.reverse.kerAPSMinus) : FormsN) = (e0 u : FormsN) :=
    congrArg Subtype.val (eQ.apply_symm_apply (e0 u))
  exact hh.symm.trans hq.symm

end IndexTheory
end
