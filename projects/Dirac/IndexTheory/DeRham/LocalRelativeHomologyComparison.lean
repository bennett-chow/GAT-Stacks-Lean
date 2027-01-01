import IndexTheory.DeRham.SmoothLocalHomology
import IndexTheory.DeRham.SmoothRelativeHomology

/-! # Comparing the two presentations of relative smooth singular homology

The local orientation construction uses relative cycles of ordinary chains modulo boundaries
and chains carried by a subset. The relative long exact sequence uses the homology of the
quotient chain complex. `locRelHomologyEquiv` identifies these presentations, with compatibility
on cycle classes in both directions, in every degree and for every subset.
-/

noncomputable section

open Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]

/-- A chain is a relative cycle exactly when its image in the quotient chain complex is a cycle. -/
theorem mk_mem_relCycles_iff {A : Set M} {k : ℕ} (c : SmoothChain I M k) :
    (Submodule.Quotient.mk c : RelChain I M A k) ∈ relCycles I M A k ↔
      c ∈ locRelCycles I A k := by
  cases k with
  | zero =>
    change _ ∈ complexCycles (relChainComplex I M A) 0 ↔ c ∈ (⊤ : Submodule ℝ _)
    rw [complexCycles_zero]
    change True ↔ True
    rfl
  | succ k => exact mk_mem_relCycles_succ c

/-- The quotient projection from ordinary relative cycles to cycles of the quotient complex. -/
def locRelCyclesToRelCycles (A : Set M) (k : ℕ) :
    locRelCycles I A k →ₗ[ℝ] relCycles I M A k :=
  (((chainsIn I A k).mkQ).comp (locRelCycles I A k).subtype).codRestrict _
    (fun z => (mk_mem_relCycles_iff z.1).2 z.2)

theorem locRelCyclesToRelCycles_surjective (A : Set M) (k : ℕ) :
    Function.Surjective (locRelCyclesToRelCycles (I := I) A k) := by
  intro z
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective (chainsIn I A k) z.1
  have hcz : c ∈ locRelCycles I A k := (mk_mem_relCycles_iff c).1 (hc ▸ z.2)
  refine ⟨⟨c, hcz⟩, ?_⟩
  exact Subtype.ext hc

private def locRelCycleClass (A : Set M) (k : ℕ) :
    locRelCycles I A k →ₗ[ℝ] relHomology I M A k :=
  (relCycleClass A k).comp (locRelCyclesToRelCycles A k)

private theorem locRelCycleClass_surjective (A : Set M) (k : ℕ) :
    Function.Surjective (locRelCycleClass (I := I) A k) :=
  (relCycleClass_surjective A k).comp (locRelCyclesToRelCycles_surjective A k)

private theorem locRelClass_ker_eq (A : Set M) (k : ℕ) :
    (locRelClass I A k).ker = (locRelCycleClass (I := I) A k).ker := by
  ext z
  rw [LinearMap.mem_ker, LinearMap.mem_ker, locRelClass_eq_zero_iff]
  change _ ↔ relCycleClass A k
    (locRelCyclesToRelCycles A k z) = 0
  rw [relCycleClass_eq_zero_iff, mem_locRelBoundaries_iff]
  constructor
  · rintro ⟨b, a, ha, hza⟩
    refine ⟨Submodule.Quotient.mk b, ?_⟩
    change relBoundary A k (Submodule.Quotient.mk b) = Submodule.Quotient.mk z.1
    rw [relBoundary_mk, Submodule.Quotient.eq, hza]
    simpa only [sub_add_cancel_left, locChainsIn, chainsIn] using (Submodule.neg_mem _ ha)
  · rintro ⟨b, hb⟩
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective (chainsIn I A (k + 1)) b
    change relBoundary A k (Submodule.Quotient.mk b) = Submodule.Quotient.mk z.1 at hb
    rw [relBoundary_mk, Submodule.Quotient.eq] at hb
    refine ⟨b, z - smoothBoundary k b, ?_, ?_⟩
    · simpa only [neg_sub, locChainsIn, chainsIn] using (Submodule.neg_mem _ hb)
    · abel

variable (I) in
/-- Relative cycles modulo boundaries and carried chains are the homology of the quotient
chain complex. The equivalence uses the quotient projection on representatives. -/
def locRelHomologyEquiv (A : Set M) (k : ℕ) :
    locRelHomology I A k ≃ₗ[ℝ] relHomology I M A k := by
  letI : AddCommGroup (locRelCycles I A k) := inferInstance
  letI : Module ℝ (locRelCycles I A k) := inferInstance
  letI : AddCommGroup (locRelHomology I A k) := inferInstance
  letI : Module ℝ (locRelHomology I A k) := inferInstance
  let e₁ := (locRelClass I A k).quotKerEquivOfSurjective
    (locRelClass_surjective (I := I) A k)
  let e₂ := (locRelCycleClass (I := I) A k).quotKerEquivOfSurjective
    (locRelCycleClass_surjective (I := I) A k)
  exact e₁.symm.trans ((Submodule.quotEquivOfEq _ _ (locRelClass_ker_eq A k)).trans e₂)

/-- The comparison sends the class of an ordinary relative cycle to the class of its quotient. -/
@[simp] theorem locRelHomologyEquiv_locRelClass (A : Set M) (k : ℕ)
    (z : locRelCycles I A k) :
    locRelHomologyEquiv I A k (locRelClass I A k z) =
      relCycleClass A k (locRelCyclesToRelCycles A k z) := by
  simp only [locRelHomologyEquiv, LinearEquiv.trans_apply,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-- The inverse comparison recovers the ordinary relative cycle class from its quotient. -/
@[simp] theorem locRelHomologyEquiv_symm_relCycleClass (A : Set M) (k : ℕ)
    (z : locRelCycles I A k) :
    (locRelHomologyEquiv I A k).symm
        (relCycleClass A k (locRelCyclesToRelCycles A k z)) = locRelClass I A k z := by
  rw [← locRelHomologyEquiv_locRelClass, LinearEquiv.symm_apply_apply]

section Maps

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- Pushforward preserves chains carried by a subset, independently of the universes. -/
theorem smoothChainMap_mem_locChainsIn (f : M → N) (hf : ContMDiff I J ∞ f)
    {A : Set M} {B : Set N} (hAB : Set.MapsTo f A B) {k : ℕ}
    {z : SmoothChain I M k} (hz : z ∈ locChainsIn I A k) :
    smoothChainMap f hf k z ∈ locChainsIn J B k := by
  refine finsupp_map_mem_of_mem_supported (smoothChainMap f hf k) (fun σ hσ => ?_) hz
  rw [smoothChainMap_single]
  exact single_mem_locChainsIn (fun x => by
    rw [SmoothSimplex.pushforward_apply]
    exact hAB (hσ x)) 1

private theorem smoothChainMap_mem_locRelCycles (f : M → N) (hf : ContMDiff I J ∞ f)
    {A : Set M} {B : Set N} (hAB : Set.MapsTo f A B) {k : ℕ}
    {z : SmoothChain I M k} (hz : z ∈ locRelCycles I A k) :
    smoothChainMap f hf k z ∈ locRelCycles J B k := by
  cases k with
  | zero => trivial
  | succ k =>
    rw [mem_locRelCycles_succ, smoothBoundary_smoothChainMap]
    exact smoothChainMap_mem_locChainsIn f hf hAB hz

/-- Pushforward of ordinary relative cycles along a smooth map of pairs. -/
def locRelCyclesMap (f : M → N) (hf : ContMDiff I J ∞ f)
    {A : Set M} {B : Set N} (hAB : Set.MapsTo f A B) (k : ℕ) :
    locRelCycles I A k →ₗ[ℝ] locRelCycles J B k :=
  (smoothChainMap f hf k).restrict fun _ hz => smoothChainMap_mem_locRelCycles f hf hAB hz

private theorem locRelClass_map_eq_zero (f : M → N) (hf : ContMDiff I J ∞ f)
    {A : Set M} {B : Set N} (hAB : Set.MapsTo f A B) (k : ℕ) (z : locRelCycles I A k)
    (hz : locRelClass I A k z = 0) :
    locRelClass J B k (locRelCyclesMap f hf hAB k z) = 0 := by
  rw [locRelClass_eq_zero_iff, mem_locRelBoundaries_iff] at hz ⊢
  obtain ⟨b, a, ha, hz⟩ := hz
  refine ⟨smoothChainMap f hf (k + 1) b, smoothChainMap f hf k a,
    smoothChainMap_mem_locChainsIn f hf hAB ha, ?_⟩
  change smoothChainMap f hf k z.1 = _
  rw [hz, map_add, smoothBoundary_smoothChainMap]

/-- The induced map on relative homology in the ordinary-cycle presentation. Its domain and
codomain may lie in different universes. -/
def locRelHomologyMap (f : M → N) (hf : ContMDiff I J ∞ f)
    {A : Set M} {B : Set N} (hAB : Set.MapsTo f A B) (k : ℕ) :
    locRelHomology I A k →ₗ[ℝ] locRelHomology J B k :=
  descSurjective (A := locRelCycles I A k) (B := locRelHomology I A k)
    (C := locRelHomology J B k) (locRelClass I A k) (locRelClass_surjective A k)
    ((locRelClass J B k).comp (locRelCyclesMap f hf hAB k))
    (locRelClass_map_eq_zero f hf hAB k)

/-- The induced map sends a relative cycle class to the class of its pushforward. -/
@[simp] theorem locRelHomologyMap_locRelClass (f : M → N) (hf : ContMDiff I J ∞ f)
    {A : Set M} {B : Set N} (hAB : Set.MapsTo f A B) (k : ℕ) (z : locRelCycles I A k) :
    locRelHomologyMap f hf hAB k (locRelClass I A k z) =
      locRelClass J B k (locRelCyclesMap f hf hAB k z) := by
  rw [locRelHomologyMap, descSurjective_apply, LinearMap.comp_apply]

/-- Pointwise equal smooth maps of pairs induce the same relative homology map. -/
theorem locRelHomologyMap_congr (f g : M → N) (hf : ContMDiff I J ∞ f)
    (hg : ContMDiff I J ∞ g) {A : Set M} {B : Set N}
    (hAB : Set.MapsTo f A B) (hAB' : Set.MapsTo g A B) (hfg : ∀ x, f x = g x)
    (k : ℕ) (z : locRelHomology I A k) :
    locRelHomologyMap f hf hAB k z = locRelHomologyMap g hg hAB' k z := by
  have h : f = g := funext hfg
  subst g
  rfl

/-- The identity map of pairs acts identically on ordinary relative cycles. -/
@[simp] theorem locRelCyclesMap_id (A : Set M) (k : ℕ) (z : locRelCycles I A k) :
    locRelCyclesMap (id : M → M) contMDiff_id (fun _ hx => hx : Set.MapsTo id A A) k z = z :=
  Subtype.ext (smoothChainMap_id k z.1)

/-- The identity map of pairs induces the identity on relative homology. -/
@[simp] theorem locRelHomologyMap_id (A : Set M) (k : ℕ) (z : locRelHomology I A k) :
    locRelHomologyMap (id : M → M) contMDiff_id (fun _ hx => hx : Set.MapsTo id A A) k z = z := by
  obtain ⟨z, rfl⟩ := locRelClass_surjective A k z
  exact (locRelHomologyMap_locRelClass (id : M → M) contMDiff_id
    (fun _ hx => hx : Set.MapsTo id A A) k z).trans
      (congrArg (locRelClass I A k) (locRelCyclesMap_id A k z))

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

/-- Pushforward of relative cycles respects composition of maps of pairs. -/
theorem locRelCyclesMap_comp (f : M → N) (hf : ContMDiff I J ∞ f)
    (g : N → P) (hg : ContMDiff J K ∞ g) {A : Set M} {B : Set N} {C : Set P}
    (hAB : Set.MapsTo f A B) (hBC : Set.MapsTo g B C) (k : ℕ) (z : locRelCycles I A k) :
    locRelCyclesMap g hg hBC k (locRelCyclesMap f hf hAB k z) =
      locRelCyclesMap (g ∘ f) (hg.comp hf) (hBC.comp hAB) k z :=
  Subtype.ext (smoothChainMap_comp f hf g hg k z.1)

/-- The map induced on relative homology respects composition of maps of pairs. -/
theorem locRelHomologyMap_comp (f : M → N) (hf : ContMDiff I J ∞ f)
    (g : N → P) (hg : ContMDiff J K ∞ g) {A : Set M} {B : Set N} {C : Set P}
    (hAB : Set.MapsTo f A B) (hBC : Set.MapsTo g B C) (k : ℕ) (z : locRelHomology I A k) :
    locRelHomologyMap g hg hBC k (locRelHomologyMap f hf hAB k z) =
      locRelHomologyMap (g ∘ f) (hg.comp hf) (hBC.comp hAB) k z := by
  obtain ⟨z, rfl⟩ := locRelClass_surjective A k z
  rw [locRelHomologyMap_locRelClass, locRelHomologyMap_locRelClass,
    locRelHomologyMap_locRelClass, locRelCyclesMap_comp]

/-- A diffeomorphism carrying both parts of a pair induces an equivalence on local relative
homology. This construction also applies between spaces in different universes. -/
def locRelHomologyEquivOfDiffeomorph (φ : M ≃ₘ⟮I, J⟯ N) {A : Set M} {B : Set N}
    (hAB : Set.MapsTo φ A B) (hBA : Set.MapsTo φ.symm B A) (k : ℕ) :
    locRelHomology I A k ≃ₗ[ℝ] locRelHomology J B k where
  toFun := locRelHomologyMap φ φ.contMDiff hAB k
  invFun := locRelHomologyMap φ.symm φ.symm.contMDiff hBA k
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv z := by
    rw [locRelHomologyMap_comp]
    exact (locRelHomologyMap_congr _ id _ contMDiff_id _
      (fun _ hx => hx : Set.MapsTo id A A) φ.symm_apply_apply k z).trans
        (locRelHomologyMap_id A k z)
  right_inv z := by
    rw [locRelHomologyMap_comp]
    exact (locRelHomologyMap_congr _ id _ contMDiff_id _
      (fun _ hx => hx : Set.MapsTo id B B) φ.apply_symm_apply k z).trans
        (locRelHomologyMap_id B k z)

@[simp] theorem locRelHomologyEquivOfDiffeomorph_apply (φ : M ≃ₘ⟮I, J⟯ N)
    {A : Set M} {B : Set N} (hAB : Set.MapsTo φ A B) (hBA : Set.MapsTo φ.symm B A)
    (k : ℕ) (z : locRelHomology I A k) :
    locRelHomologyEquivOfDiffeomorph φ hAB hBA k z = locRelHomologyMap φ φ.contMDiff hAB k z := rfl

@[simp] theorem locRelHomologyEquivOfDiffeomorph_symm_apply (φ : M ≃ₘ⟮I, J⟯ N)
    {A : Set M} {B : Set N} (hAB : Set.MapsTo φ A B) (hBA : Set.MapsTo φ.symm B A)
    (k : ℕ) (z : locRelHomology J B k) :
    (locRelHomologyEquivOfDiffeomorph φ hAB hBA k).symm z =
      locRelHomologyMap φ.symm φ.symm.contMDiff hBA k z := rfl

end Maps

section ComparisonNaturality

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type w} [TopologicalSpace N] [ChartedSpace H' N]

/-- The comparison commutes with the map induced by a smooth map of pairs. -/
@[simp] theorem locRelHomologyEquiv_locRelHomologyMap (f : M → N) (hf : ContMDiff I J ∞ f)
    {A : Set M} {B : Set N} (hAB : Set.MapsTo f A B) (k : ℕ)
    (z : locRelHomology I A k) :
    locRelHomologyEquiv J B k (locRelHomologyMap f hf hAB k z) =
      relHomologyMap f hf hAB k (locRelHomologyEquiv I A k z) := by
  obtain ⟨z, rfl⟩ := locRelClass_surjective A k z
  rw [locRelHomologyMap_locRelClass, locRelHomologyEquiv_locRelClass,
    locRelHomologyEquiv_locRelClass, relHomologyMap_relCycleClass]
  rfl

/-- The inverse comparison also commutes with maps of pairs. -/
@[simp] theorem locRelHomologyMap_locRelHomologyEquiv_symm (f : M → N)
    (hf : ContMDiff I J ∞ f) {A : Set M} {B : Set N} (hAB : Set.MapsTo f A B) (k : ℕ)
    (z : relHomology I M A k) :
    locRelHomologyMap f hf hAB k ((locRelHomologyEquiv I A k).symm z) =
      (locRelHomologyEquiv J B k).symm (relHomologyMap f hf hAB k z) := by
  apply (locRelHomologyEquiv J B k).injective
  rw [locRelHomologyEquiv_locRelHomologyMap, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- Excision in the ordinary-cycle presentation of relative homology. -/
def locRelHomologyExcisionEquiv (U V : TopologicalSpace.Opens M)
    (hUV : U ⊔ V = ⊤) (k : ℕ) :
    locRelHomology I {x : V | (x : M) ∈ U} k ≃ₗ[ℝ] locRelHomology I (U : Set M) k :=
  (locRelHomologyEquiv I _ k).trans
    ((LinearEquiv.ofBijective
      (relHomologyMap (I := I) (J := I) (Subtype.val : V → M) contMDiff_subtype_val
        (A := {x : V | (x : M) ∈ U}) (B := (U : Set M)) (fun _ hx => hx) k).hom
      (relHomologyMap_excision_bijective U V hUV k)).trans
      (locRelHomologyEquiv I (U : Set M) k).symm)

@[simp] theorem locRelHomologyExcisionEquiv_apply (U V : TopologicalSpace.Opens M)
    (hUV : U ⊔ V = ⊤) (k : ℕ) (z : locRelHomology I {x : V | (x : M) ∈ U} k) :
    locRelHomologyExcisionEquiv U V hUV k z =
      locRelHomologyMap (I := I) (J := I) (Subtype.val : V → M) contMDiff_subtype_val
        (A := {x : V | (x : M) ∈ U}) (B := (U : Set M)) (fun _ hx => hx) k z := by
  apply (locRelHomologyEquiv I (U : Set M) k).injective
  exact ((locRelHomologyEquiv I (U : Set M) k).apply_symm_apply _).trans
    (locRelHomologyEquiv_locRelHomologyMap (Subtype.val : V → M) contMDiff_subtype_val
      (A := {x : V | (x : M) ∈ U}) (B := (U : Set M)) (fun _ hx => hx) k z).symm

end ComparisonNaturality

end IndexTheory.DeRham
