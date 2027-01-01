/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SpinFrameEvaluation
public import Smoothability.Topology.TrivialThomSquare

/-! # Fibre normalization of original Spin-frame evaluation

The actual frame induces an actual homeomorphism of the original fibre pairs.
The resulting fibre square shows that every original mod-two Thom class pulls
back to a genuine Thom class on the trivial bundle over the Spin total space.
No compactness of either base or Spin total space is needed here.
-/

public section
noncomputable section
open Bundle CategoryTheory Set TauCeti TopologicalSpace
open scoped Bundle

namespace Smoothability.OrientedMetricBundleChart

variable {B : Type} [TopologicalSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  {P : ∀ x, QuadraticForm ℝ (E x)} {oE : ∀ x, Orientation ℝ (E x) (Fin 4)}
  {ι : Type} (U : ι → Opens B) (hU : ⋃ i, (U i : Set B) = univ)
  (e : ι → OrientedMetricBundleChart F E P oE)
  (he : ∀ i, (U i : Set B) ⊆ (e i).chart.baseSet)
  (l : CechContinuousCochain (fun i => (U i : Set B)) (spinGroup (realCliffordForm 4 0)) 1)
  (hl : IsCechOneCocycle (fun i => (U i : Set B)) l)
  (hp : ∀ (a : Fin 2 → ι) (x : cechOverlap (fun i => (U i : Set B)) a),
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero 4).rightHom (l a x) =
      transitionCochain U e he a x)

local notation "V₄" => Fin 4 → ℝ
local notation "SO₄" => TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)
local notation "L" => cechCocycleBundleCore U l hl hU
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "T" => thomPair F E
local notation "T₀" => thomPair V₄ (Bundle.Trivial (FiberBundleCore.TotalSpace L) V₄)
local notation "t" => spinTrivialThomMap U hU e he l hl hp

/-- The actual frame is a continuous linear equivalence for the original fibre
topology, as computed in a covering original chart. -/
@[expose] def spinFrameContinuousLinearEquiv (p : (L).TotalSpace) : V₄ ≃L[ℝ] E p.proj :=
  let i := cechCoverIndex U hU p.proj
  (((CliffordAlgebra.realCliffordSpinProjectionZero 4 ((L).localTriv i p).2 : SO₄) :
    V₄ ≃ₗ[ℝ] V₄).toContinuousLinearEquiv).trans
      ((e i).coordinates p.proj (he i (cechCoverIndex_mem U hU p.proj))).symm

/-- The topological fibre equivalence evaluates exactly the intrinsic original frame. -/
theorem spinFrameContinuousLinearEquiv_apply (p : (L).TotalSpace) (v : V₄) :
    spinFrameContinuousLinearEquiv U hU e he l hl p v =
      spinFrame U hU e he l hl hp p v := by
  let i := cechCoverIndex U hU p.proj
  have hi : p.proj ∈ U i := cechCoverIndex_mem U hU p.proj
  let c := (e i).coordinates p.proj (he i hi)
  have ha : ((CliffordAlgebra.realCliffordSpinProjectionZero 4
      ((L).localTriv i p).2 : SO₄) : V₄ ≃ₗ[ℝ] V₄) v = ((L).localTriv i p).2 • v := by
    rw [CliffordAlgebra.realCliffordSpinProjectionZero_apply,
      CliffordAlgebra.realCliffordSpinDoubleCoverZero_rightHom,
      CliffordAlgebra.coe_spinToSpecialOrthogonal_apply, CliffordAlgebra.spinGroup_smul_apply]
  apply c.injective
  exact (c.apply_symm_apply _).trans
    (ha.trans (spinFrame_coordinates U hU e he l hl hp i p hi v).symm)

/-- The actual frame identifies the original nonzero-vector fibre pairs. -/
@[expose] def spinFrameFiberIso (p : (L).TotalSpace) :
    TopPair.ofSubset (X := TopCat.of V₄) ({0}ᶜ : Set V₄) ≅
      TopPair.ofSubset (X := TopCat.of (E p.proj)) ({0}ᶜ : Set (E p.proj)) :=
  TopPair.ofSubsetIso (spinFrameContinuousLinearEquiv U hU e he l hl p).toHomeomorph
    (fun _ => (spinFrameContinuousLinearEquiv U hU e he l hl p).map_ne_zero_iff.symm)

/-- The original fibre-pair map is exactly frame evaluation. -/
theorem spinFrameFiberIso_hom_fst_apply (p : (L).TotalSpace) (v : V₄) :
    TopPair.Hom.fst (spinFrameFiberIso U hU e he l hl p).hom v =
      spinFrame U hU e he l hl hp p v := by
  unfold spinFrameFiberIso
  erw [TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply]
  exact spinFrameContinuousLinearEquiv_apply U hU e he l hl hp p v

/-- The actual fibre inclusion square commutes before any cohomology is taken. -/
theorem fiberThomPairMap_comp_spinTrivialThomMap (p : (L).TotalSpace) :
    fiberThomPairMap V₄ (Bundle.Trivial (L).TotalSpace V₄) p ≫ t =
      (spinFrameFiberIso U hU e he l hl p).hom ≫ fiberThomPairMap F E p.proj := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro v
  change TopPair.Hom.fst t
      (TopPair.Hom.fst (fiberThomPairMap V₄ (Bundle.Trivial (L).TotalSpace V₄) p) v) =
    TopPair.Hom.fst (fiberThomPairMap F E p.proj)
      (TopPair.Hom.fst (spinFrameFiberIso U hU e he l hl p).hom v)
  erw [fiberThomPairMap_fst_apply, spinFrameFiberIso_hom_fst_apply U hU e he l hl hp,
    fiberThomPairMap_fst_apply]
  unfold spinTrivialThomMap spinTrivialThomProductIso spinThomMap
  erw [TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply,
    TopPair.ofSubsetMap_fst_apply]
  rfl

/-- Pullback through actual Spin-frame evaluation retains the original generator
on every fibre; the input is any original mod-two Thom class. -/
theorem spinTrivialThomMap_fiber_span (hF : Module.finrank ℝ F = 4)
    (u : (T).singularCohomology R₂ (ZMod 2) R₂ (Module.finrank ℝ F))
    (hu : IsThomClass F E u) (p : (L).TotalSpace) :
    Submodule.span (ZMod 2) (Set.singleton (TopPair.singularCohomologyMap
      (fiberThomPairMap V₄ (Bundle.Trivial (L).TotalSpace V₄) p) 4
      (TopPair.singularCohomologyMap t 4 (hF ▸ u)))) = ⊤ := by
  have hcast (n m : ℕ) (h : n = m)
      (a : (T).singularCohomology R₂ (ZMod 2) R₂ n) :
      Submodule.span (ZMod 2) (Set.singleton
        (TopPair.singularCohomologyMap (fiberThomPairMap F E p.proj) m (h ▸ a))) = ⊤ ↔
      Submodule.span (ZMod 2) (Set.singleton
        (TopPair.singularCohomologyMap (fiberThomPairMap F E p.proj) n a)) = ⊤ := by
    subst m
    rfl
  have htarget := (hcast _ _ hF u).mpr ((isThomClass_iff.mp hu).2 p.proj)
  erw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
    fiberThomPairMap_comp_spinTrivialThomMap, TopPair.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply]
  let C := TopPair.singularCohomologyFunctor R₂ (ZMod 2) R₂ 4
  let c := (C.mapIso (spinFrameFiberIso U hU e he l hl p).op).toLinearEquiv
  let a : C.obj (Opposite.op (TopPair.ofSubset
      (X := TopCat.of (E p.proj)) ({0}ᶜ : Set (E p.proj)))) :=
    TopPair.singularCohomologyMap (fiberThomPairMap F E p.proj) 4 (hF ▸ u)
  change Submodule.span (ZMod 2) {c a} = ⊤
  have hs := Submodule.span_image_linearEquiv c (s := {a})
  simp only [Set.image_singleton] at hs
  rw [hs, Submodule.map_eq_top_iff]
  exact htarget

/-- Pullback is a genuine Thom class of the original trivial bundle over the
possibly noncompact Spin total space. -/
theorem spinTrivialThomMap_isThomClass (hF : Module.finrank ℝ F = 4)
    (u : (T).singularCohomology R₂ (ZMod 2) R₂ (Module.finrank ℝ F))
    (hu : IsThomClass F E u) :
    IsThomClass V₄ (Bundle.Trivial (L).TotalSpace V₄)
      (cast (congrArg (fun n => ↥((T₀).singularCohomology R₂ (ZMod 2) R₂ n))
        (show 4 = Module.finrank ℝ V₄ by simp))
        (TopPair.singularCohomologyMap t 4 (hF ▸ u))) := by
  refine isThomClass_iff.mpr ⟨inferInstance, fun p => ?_⟩
  have hcast (n m : ℕ) (h : n = m)
      (a : (T₀).singularCohomology R₂ (ZMod 2) R₂ m) :
      Submodule.span (ZMod 2) (Set.singleton (TopPair.singularCohomologyMap
        (fiberThomPairMap V₄ (Bundle.Trivial (L).TotalSpace V₄) p) n
        (cast (congrArg (fun j => ↥((T₀).singularCohomology R₂ (ZMod 2) R₂ j)) h.symm) a))) = ⊤ ↔
      Submodule.span (ZMod 2) (Set.singleton (TopPair.singularCohomologyMap
        (fiberThomPairMap V₄ (Bundle.Trivial (L).TotalSpace V₄) p) m a)) = ⊤ := by
    subst m
    rfl
  exact (hcast _ _ (by simp) _).mpr
    (spinTrivialThomMap_fiber_span U hU e he l hl hp hF u hu p)

/-- The square of every original Thom class vanishes after pullback through the
actual Spin-frame map, by normalization on its original trivial bundle. -/
theorem spinTrivialThomMap_square_zero (hF : Module.finrank ℝ F = 4)
    (u : (T).singularCohomology R₂ (ZMod 2) R₂ (Module.finrank ℝ F))
    (hu : IsThomClass F E u) :
    TopPair.singularCohomologyMap t 6 (relativeSqTwoFour T (hF ▸ u)) = 0 := by
  have h := relativeSqTwoFour_eq_zero_of_isThomClass_trivial (L).TotalSpace V₄ (by simp)
    _ (spinTrivialThomMap_isThomClass U hU e he l hl hp hF u hu)
  have hcast (n m : ℕ) (hnm : n = m)
      (a : (T₀).singularCohomology R₂ (ZMod 2) R₂ m) :
      (hnm ▸ cast (congrArg (fun j => ↥((T₀).singularCohomology R₂ (ZMod 2) R₂ j))
        hnm.symm) a) = a := by
    subst m
    rfl
  rw [hcast] at h
  exact (relativeSqTwoFour_natural T₀ t (hF ▸ u)).symm.trans h

end Smoothability.OrientedMetricBundleChart
