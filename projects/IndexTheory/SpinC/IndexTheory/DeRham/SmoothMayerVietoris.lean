import IndexTheory.DeRham.SmoothSubdivision
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Mayer–Vietoris for smooth singular cochains

* the complex `smallCochainComplex` of cochains on `U`-small smooth simplices, and the
  restriction `smallRestrictHom : C(M) ⟶ C_U(M)`; the kernel (cochains vanishing on small
  simplices) is acyclic, so restriction is a quasi-isomorphism (`smallRestrictCohomologyIso`);
* for two open sets `U V`, the Mayer–Vietoris short exact sequence
  `0 → C_{U,V}(M) → C(U) × C(V) → C(U ⊓ V) → 0` and the long exact sequence in smooth
  singular cohomology, with `H(M)` in place of the small-cochain cohomology when `U ⊔ V = ⊤`.
-/

noncomputable section
open scoped Manifold ContDiff
open CategoryTheory

namespace IndexTheory.DeRham

/-! ### The complex of `U`-small cochains -/

section SmallComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (U : ι → Set M)

variable {U} in
theorem SmoothSimplex.IsSmall.face {k : ℕ} {σ : SmoothSimplex I M (k + 1)} (h : σ.IsSmall U)
    (i : Fin (k + 2)) : (σ.face i).IsSmall U := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l, fun x => by
    rw [SmoothSimplex.face_apply]
    exact hl _⟩

variable (I M) in
/-- `U`-small smooth simplices. -/
abbrev SmallSimplex (k : ℕ) :=
  {σ : SmoothSimplex I M k // σ.IsSmall U}

variable {U} in
/-- Faces of small simplices. -/
def SmallSimplex.face {k : ℕ} (σ : SmallSimplex I M U (k + 1)) (i : Fin (k + 2)) :
    SmallSimplex I M U k :=
  ⟨σ.1.face i, σ.2.face i⟩

variable {U} in
theorem SmallSimplex.face_face {k : ℕ} (σ : SmallSimplex I M U (k + 2)) {i j : Fin (k + 2)}
    (h : i ≤ j) : (σ.face j.succ).face i = (σ.face i.castSucc).face j :=
  Subtype.ext (σ.1.face_face h)

variable (I M) in
/-- Real cochains on `U`-small smooth simplices. -/
abbrev SmallCochain (k : ℕ) :=
  SmallSimplex I M U k → ℝ

/-- The coboundary of small cochains. -/
def smallCoboundary (k : ℕ) : SmallCochain I M U k →ₗ[ℝ] SmallCochain I M U (k + 1) where
  toFun g σ := ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * g (σ.face i)
  map_add' f g := by
    funext σ
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext σ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

theorem smallCoboundary_apply (k : ℕ) (g : SmallCochain I M U k) (σ : SmallSimplex I M U (k + 1)) :
    smallCoboundary U k g σ = ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * g (σ.face i) :=
  rfl

theorem smallCoboundary_smallCoboundary (k : ℕ) (g : SmallCochain I M U k) :
    smallCoboundary U (k + 1) (smallCoboundary U k g) = 0 := by
  funext σ
  change ∑ a : Fin (k + 3), (-1 : ℝ) ^ (a : ℕ) *
      ∑ b : Fin (k + 2), (-1 : ℝ) ^ (b : ℕ) * g ((σ.face a).face b) = 0
  have h := alternating_double_sum_smul (N := ℝ) (fun a b => g ((σ.face a).face b))
    (fun i j hij => by rw [SmallSimplex.face_face σ hij])
  simpa only [smul_eq_mul] using h

theorem smallCoboundary_comp_smallCoboundary (k : ℕ) :
    smallCoboundary (I := I) (M := M) U (k + 1) ∘ₗ smallCoboundary U k = 0 :=
  LinearMap.ext fun g => smallCoboundary_smallCoboundary U k g

variable (I M) in
/-- The complex of `U`-small smooth singular cochains. -/
def smallCochainComplex : CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of (fun k => ModuleCat.of ℝ (SmallCochain I M U k))
    (fun k => ModuleCat.ofHom (smallCoboundary U k))
    (fun k => by
      show ModuleCat.ofHom (smallCoboundary U k) ≫ ModuleCat.ofHom (smallCoboundary U (k + 1)) = 0
      rw [← ModuleCat.ofHom_comp, smallCoboundary_comp_smallCoboundary, ModuleCat.ofHom_zero])

theorem smallCochainComplex_d (k : ℕ) :
    (smallCochainComplex I M U).d k (k + 1) = ModuleCat.ofHom (smallCoboundary U k) :=
  CochainComplex.of_d (X := fun k => ModuleCat.of ℝ (SmallCochain I M U k))
    (d := fun k => ModuleCat.ofHom (smallCoboundary U k)) k

/-- Restriction of cochains to `U`-small simplices. -/
def smallRestrict (k : ℕ) : SmoothCochain I M k →ₗ[ℝ] SmallCochain I M U k where
  toFun f σ := f σ.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem smallRestrict_apply (k : ℕ) (f : SmoothCochain I M k) (σ : SmallSimplex I M U k) :
    smallRestrict U k f σ = f σ.1 :=
  rfl

theorem smallCoboundary_smallRestrict (k : ℕ) (f : SmoothCochain I M k) :
    smallCoboundary U k (smallRestrict U k f) = smallRestrict U (k + 1) (smoothCoboundary k f) :=
  rfl

/-- Restriction to small simplices as a map of complexes. -/
def smallRestrictHom : smoothCochainComplex I M ⟶ smallCochainComplex I M U where
  f k := ModuleCat.ofHom (smallRestrict U k)
  comm' := by
    intro i j hij
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [smallCochainComplex_d, smoothCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact (smallCoboundary_smallRestrict U i f).symm

/-- Restriction to small simplices is surjective (extend by zero). -/
theorem smallRestrict_surjective (k : ℕ) :
    Function.Surjective (smallRestrict (I := I) (M := M) U k) := by
  classical
  intro g
  refine ⟨fun σ => if h : σ.IsSmall U then g ⟨σ, h⟩ else 0, ?_⟩
  funext σ
  rw [smallRestrict_apply, dite_eq_left σ.2]

/-! ### Cochains vanishing on small simplices form an acyclic complex -/

theorem smoothCoboundary_mem_ker_smallRestrict (k : ℕ) (f : SmoothCochain I M k)
    (hf : f ∈ LinearMap.ker (smallRestrict (I := I) (M := M) U k)) :
    smoothCoboundary k f ∈ LinearMap.ker (smallRestrict (I := I) (M := M) U (k + 1)) := by
  rw [LinearMap.mem_ker] at hf ⊢
  rw [← smallCoboundary_smallRestrict, hf, map_zero]

variable (I M) in
/-- The complex of cochains vanishing on `U`-small simplices. -/
def vanishCochainComplex : CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of
    (fun k => ModuleCat.of ℝ (LinearMap.ker (smallRestrict (I := I) (M := M) U k)))
    (fun k => ModuleCat.ofHom ((smoothCoboundary k).restrict
      (smoothCoboundary_mem_ker_smallRestrict U k)))
    (fun k => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      exact smoothCoboundary_smoothCoboundary k f.1)

theorem vanishCochainComplex_d (k : ℕ) :
    (vanishCochainComplex I M U).d k (k + 1) = ModuleCat.ofHom ((smoothCoboundary k).restrict
      (smoothCoboundary_mem_ker_smallRestrict (I := I) (M := M) U k)) :=
  CochainComplex.of_d
    (X := fun k => ModuleCat.of ℝ (LinearMap.ker (smallRestrict (I := I) (M := M) U k)))
    (d := fun k => ModuleCat.ofHom ((smoothCoboundary k).restrict
      (smoothCoboundary_mem_ker_smallRestrict U k))) k

/-- The inclusion of the vanishing complex. -/
def vanishInclusion : vanishCochainComplex I M U ⟶ smoothCochainComplex I M where
  f k := ModuleCat.ofHom (LinearMap.ker (smallRestrict (I := I) (M := M) U k)).subtype
  comm' := by
    intro i j hij
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [vanishCochainComplex_d, smoothCochainComplex_d]
    rfl

theorem vanishInclusion_comp_smallRestrictHom :
    vanishInclusion (I := I) (M := M) U ≫ smallRestrictHom U = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  exact f.2

/-- The short complex `0 → K → C → C_U → 0`. -/
def vanishShortComplex : ShortComplex (CochainComplex (ModuleCat ℝ) ℕ) :=
  ShortComplex.mk (vanishInclusion (I := I) (M := M) U) (smallRestrictHom U)
    (vanishInclusion_comp_smallRestrictHom U)

theorem vanishShortComplex_shortExact :
    (vanishShortComplex (I := I) (M := M) U).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    exact ⟨⟨x, hx⟩, rfl⟩
  · exact (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  · exact (ModuleCat.epi_iff_surjective _).mpr (smallRestrict_surjective U n)

variable {U}

theorem vanishCochainComplex_exactAt (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (n : ℕ) : (vanishCochainComplex I M U).ExactAt n := by
  cases n with
  | zero =>
    rw [HomologicalComplex.exactAt_iff' _ 0 0 1 (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x _
    change LinearMap.ker (smallRestrict (I := I) (M := M) U 0) at x
    refine ⟨0, ?_⟩
    have hx : (x : SmoothCochain I M 0) = 0 := eq_zero_of_vanish_zero hcov x.1 (fun τ hτ => by
      have h := congrFun x.2 ⟨τ, hτ⟩
      exact h)
    rw [map_zero]
    exact (Subtype.ext hx).symm
  | succ k =>
    rw [HomologicalComplex.exactAt_iff' _ k (k + 1) (k + 2) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x hx
    change LinearMap.ker (smallRestrict (I := I) (M := M) U (k + 1)) at x
    have h : (vanishCochainComplex I M U).d (k + 1) (k + 2) x = 0 := hx
    rw [vanishCochainComplex_d] at h
    have hx' : smoothCoboundary (k + 1) (x : SmoothCochain I M (k + 1)) = 0 :=
      congrArg Subtype.val h
    obtain ⟨e, he0, he⟩ := exists_vanish_coboundary_eq hU hcov k x.1
      (fun τ hτ => congrFun x.2 ⟨τ, hτ⟩) hx'
    have he0' : e ∈ LinearMap.ker (smallRestrict (I := I) (M := M) U k) :=
      funext fun σ => he0 σ.1 σ.2
    refine ⟨⟨e, he0'⟩, ?_⟩
    have h3 : (vanishCochainComplex I M U).d k (k + 1) ⟨e, he0'⟩ = x := by
      rw [vanishCochainComplex_d]
      exact Subtype.ext he
    exact h3

/-- Stage (c): restriction to `U`-small cochains induces an isomorphism on cohomology. -/
theorem isIso_homologyMap_smallRestrictHom (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (n : ℕ) : IsIso (HomologicalComplex.homologyMap (smallRestrictHom (I := I) (M := M) U) n) := by
  have hS := vanishShortComplex_shortExact (I := I) (M := M) U
  have hZ : ∀ m, Limits.IsZero ((vanishCochainComplex I M U).homology m) := fun m =>
    ((vanishCochainComplex I M U).exactAt_iff_isZero_homology m).1
      (vanishCochainComplex_exactAt hU hcov m)
  have hmono : Mono (HomologicalComplex.homologyMap (smallRestrictHom (I := I) (M := M) U) n) :=
    (hS.homology_exact₂ n).mono_g ((hZ n).eq_of_src _ _)
  have hepi : Epi (HomologicalComplex.homologyMap (smallRestrictHom (I := I) (M := M) U) n) :=
    (hS.homology_exact₃ n (n + 1) rfl).epi_f ((hZ (n + 1)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Stage (c): the cohomology isomorphism `H^n(M) ≅ H^n_U(M)` given by restriction to `U`-small
simplices. -/
def smallRestrictCohomologyIso (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) (n : ℕ) :
    smoothSingularCohomology I M n ≅ (smallCochainComplex I M U).homology n :=
  @asIso _ _ _ _ (HomologicalComplex.homologyMap (smallRestrictHom (I := I) (M := M) U) n)
    (isIso_homologyMap_smallRestrictHom hU hcov n)

end SmallComplex

/-! ### Exactness is invariant under isomorphisms of the terms -/

section ExactIso

variable {C : Type*} [Category C] [Abelian C]

theorem exact_mk_of_iso₁ {X₁ X₁' X₂ X₃ : C} (e : X₁' ≅ X₁) {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) {f' : X₁' ⟶ X₂} (hf : f' = e.hom ≫ f)
    {w' : f' ≫ g = 0} : (ShortComplex.mk f' g w').Exact := by
  subst hf
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono (S₁ := ShortComplex.mk (e.hom ≫ f) g w')
    (S₂ := ShortComplex.mk f g w)
    { τ₁ := e.hom, τ₂ := 𝟙 _, τ₃ := 𝟙 _,
      comm₁₂ := by simp,
      comm₂₃ := by simp }).2 h

theorem exact_mk_of_iso₃ {X₁ X₂ X₃ X₃' : C} (e : X₃ ≅ X₃') {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) {g' : X₂ ⟶ X₃'} (hg : g' = g ≫ e.hom)
    {w' : f ≫ g' = 0} : (ShortComplex.mk f g' w').Exact := by
  subst hg
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono (S₁ := ShortComplex.mk f g w)
    (S₂ := ShortComplex.mk f (g ≫ e.hom) w')
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := e.hom,
      comm₁₂ := by simp,
      comm₂₃ := by simp }).1 h

theorem exact_mk_of_iso₂ {X₁ X₂ X₂' X₃ : C} (e : X₂ ≅ X₂') {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) {f' : X₁ ⟶ X₂'} {g' : X₂' ⟶ X₃}
    (hf : f' = f ≫ e.hom) (hg : g' = e.inv ≫ g) {w' : f' ≫ g' = 0} :
    (ShortComplex.mk f' g' w').Exact := by
  subst hf hg
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono (S₁ := ShortComplex.mk f g w)
    (S₂ := ShortComplex.mk (f ≫ e.hom) (e.inv ≫ g) w')
    { τ₁ := 𝟙 _, τ₂ := e.hom, τ₃ := 𝟙 _,
      comm₁₂ := by simp,
      comm₂₃ := by simp }).1 h

end ExactIso

/-! ### Simplices of open subsets -/

section OpenSubsets

open TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth simplex of an open subset `W`, viewed in `M`. -/
def SmoothSimplex.toAmbient {W : Opens M} {k : ℕ} (τ : SmoothSimplex I W k) :
    SmoothSimplex I M k :=
  τ.pushforward Subtype.val contMDiff_subtype_val

theorem SmoothSimplex.toAmbient_apply {W : Opens M} {k : ℕ} (τ : SmoothSimplex I W k)
    (x : stdSimplexAff k) : τ.toAmbient.1 x = (τ.1 x : M) :=
  rfl

theorem SmoothSimplex.toAmbient_face {W : Opens M} {k : ℕ} (τ : SmoothSimplex I W (k + 1))
    (i : Fin (k + 2)) : (τ.face i).toAmbient = τ.toAmbient.face i :=
  rfl

theorem SmoothSimplex.toAmbient_mem {W : Opens M} {k : ℕ} (τ : SmoothSimplex I W k)
    (x : stdSimplexAff k) : τ.toAmbient.1 x ∈ W :=
  (τ.1 x).2

theorem SmoothSimplex.toAmbient_injective {W : Opens M} {k : ℕ} :
    Function.Injective (SmoothSimplex.toAmbient : SmoothSimplex I W k → SmoothSimplex I M k) := by
  intro τ τ' h
  apply SmoothSimplex.ext
  intro x
  apply Subtype.ext
  have h' := congrArg (fun σ : SmoothSimplex I M k => σ.1 x) h
  exact h'

theorem SmoothSimplex.toAmbient_restrict {W : Opens M} {k : ℕ} (σ : SmoothSimplex I M k)
    (h : ∀ x, σ.1 x ∈ W) : (σ.restrict W h).toAmbient = σ :=
  SmoothSimplex.ext fun _ => rfl

theorem SmoothSimplex.restrict_toAmbient {W : Opens M} {k : ℕ} (τ : SmoothSimplex I W k) :
    τ.toAmbient.restrict W τ.toAmbient_mem = τ :=
  SmoothSimplex.toAmbient_injective (τ.toAmbient.toAmbient_restrict _)

/-- Push a smooth simplex of `W'` into a larger open set `W`. -/
def SmoothSimplex.toLarger {W W' : Opens M} (hW : W' ≤ W) {k : ℕ}
    (τ : SmoothSimplex I W' k) : SmoothSimplex I W k :=
  τ.pushforward (Opens.inclusion hW) (contMDiff_inclusion hW)

theorem SmoothSimplex.toLarger_face {W W' : Opens M} (hW : W' ≤ W) {k : ℕ}
    (τ : SmoothSimplex I W' (k + 1)) (i : Fin (k + 2)) :
    (τ.face i).toLarger hW = (τ.toLarger hW).face i :=
  rfl

theorem SmoothSimplex.toAmbient_toLarger {W W' : Opens M} (hW : W' ≤ W) {k : ℕ}
    (τ : SmoothSimplex I W' k) : (τ.toLarger hW).toAmbient = τ.toAmbient :=
  SmoothSimplex.ext fun _ => rfl

end OpenSubsets

/-! ### The Mayer–Vietoris short exact sequence -/

section MayerVietoris

open TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (U V : Opens M)

/-- The two open sets `U, V` as a family of subsets of `M`. -/
def smvFamily : Bool → Set M :=
  fun b => cond b (U : Set M) V

variable {U V} in
theorem isSmall_smvFamily_iff {k : ℕ} (σ : SmoothSimplex I M k) :
    σ.IsSmall (smvFamily U V) ↔ (∀ x, σ.1 x ∈ U) ∨ (∀ x, σ.1 x ∈ V) := by
  constructor
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inr hb
    · exact Or.inl hb
  · rintro (h | h)
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩

/-- Restriction of small cochains to the simplices of `U`. -/
def smvRestrictLeft (k : ℕ) :
    SmallCochain I M (smvFamily U V) k →ₗ[ℝ] SmoothCochain I U k where
  toFun g τ := g ⟨τ.toAmbient, ⟨true, τ.toAmbient_mem⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction of small cochains to the simplices of `V`. -/
def smvRestrictRight (k : ℕ) :
    SmallCochain I M (smvFamily U V) k →ₗ[ℝ] SmoothCochain I V k where
  toFun g τ := g ⟨τ.toAmbient, ⟨false, τ.toAmbient_mem⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem smvRestrictLeft_apply (k : ℕ) (g : SmallCochain I M (smvFamily U V) k)
    (τ : SmoothSimplex I U k) :
    smvRestrictLeft U V k g τ = g ⟨τ.toAmbient, ⟨true, τ.toAmbient_mem⟩⟩ :=
  rfl

theorem smvRestrictRight_apply (k : ℕ) (g : SmallCochain I M (smvFamily U V) k)
    (τ : SmoothSimplex I V k) :
    smvRestrictRight U V k g τ = g ⟨τ.toAmbient, ⟨false, τ.toAmbient_mem⟩⟩ :=
  rfl

/-- The first Mayer–Vietoris map `g ↦ (g|_U, g|_V)`. -/
def smvRestrict (k : ℕ) :
    SmallCochain I M (smvFamily U V) k →ₗ[ℝ] SmoothCochain I U k × SmoothCochain I V k :=
  (smvRestrictLeft U V k).prod (smvRestrictRight U V k)

/-- The second Mayer–Vietoris map `(a, b) ↦ a|_{U ⊓ V} - b|_{U ⊓ V}`. -/
def smvDifference (k : ℕ) :
    SmoothCochain I U k × SmoothCochain I V k →ₗ[ℝ] SmoothCochain I (U ⊓ V : Opens M) k where
  toFun x ρ := x.1 (ρ.toLarger inf_le_left) - x.2 (ρ.toLarger inf_le_right)
  map_add' x y := by
    funext ρ
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' c x := by
    funext ρ
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem smvDifference_apply (k : ℕ) (x : SmoothCochain I U k × SmoothCochain I V k)
    (ρ : SmoothSimplex I (U ⊓ V : Opens M) k) :
    smvDifference U V k x ρ = x.1 (ρ.toLarger inf_le_left) - x.2 (ρ.toLarger inf_le_right) :=
  rfl

theorem smoothCoboundary_smvRestrictLeft (k : ℕ) (g : SmallCochain I M (smvFamily U V) k) :
    smoothCoboundary k (smvRestrictLeft U V k g) =
      smvRestrictLeft U V (k + 1) (smallCoboundary _ k g) := by
  funext τ
  rw [smoothCoboundary_apply, smvRestrictLeft_apply, smallCoboundary_apply]
  rfl

theorem smoothCoboundary_smvRestrictRight (k : ℕ) (g : SmallCochain I M (smvFamily U V) k) :
    smoothCoboundary k (smvRestrictRight U V k g) =
      smvRestrictRight U V (k + 1) (smallCoboundary _ k g) := by
  funext τ
  rw [smoothCoboundary_apply, smvRestrictRight_apply, smallCoboundary_apply]
  rfl

theorem smoothCoboundary_smvDifference (k : ℕ) (x : SmoothCochain I U k × SmoothCochain I V k) :
    smoothCoboundary k (smvDifference U V k x) =
      smvDifference U V (k + 1) (smoothCoboundary k x.1, smoothCoboundary k x.2) := by
  funext ρ
  rw [smoothCoboundary_apply, smvDifference_apply]
  dsimp only
  rw [smoothCoboundary_apply, smoothCoboundary_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smvDifference_apply, mul_sub]
  rfl

theorem smvDifference_smvRestrict (k : ℕ) (g : SmallCochain I M (smvFamily U V) k) :
    smvDifference U V k (smvRestrict U V k g) = 0 := by
  funext ρ
  rw [smvDifference_apply, Pi.zero_apply, sub_eq_zero]
  change g ⟨(ρ.toLarger inf_le_left).toAmbient, _⟩ = g ⟨(ρ.toLarger inf_le_right).toAmbient, _⟩
  exact congrArg g (Subtype.ext ((SmoothSimplex.toAmbient_toLarger _ ρ).trans
    (SmoothSimplex.toAmbient_toLarger _ ρ).symm))

theorem smvRestrict_injective (k : ℕ) :
    Function.Injective (smvRestrict (I := I) U V k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  funext σ
  have h1 := congrArg Prod.fst hg
  have h2 := congrArg Prod.snd hg
  rcases (isSmall_smvFamily_iff σ.1).1 σ.2 with h | h
  · have h' := congrFun h1 (σ.1.restrict U h)
    change g ⟨(σ.1.restrict U h).toAmbient, _⟩ = 0 at h'
    rw [Pi.zero_apply, ← h']
    exact congrArg g (Subtype.ext (σ.1.toAmbient_restrict h).symm)
  · have h' := congrFun h2 (σ.1.restrict V h)
    change g ⟨(σ.1.restrict V h).toAmbient, _⟩ = 0 at h'
    rw [Pi.zero_apply, ← h']
    exact congrArg g (Subtype.ext (σ.1.toAmbient_restrict h).symm)

theorem exists_smvRestrict_eq (k : ℕ) (x : SmoothCochain I U k × SmoothCochain I V k)
    (hx : smvDifference U V k x = 0) : ∃ g, smvRestrict U V k g = x := by
  classical
  have hV : ∀ σ : SmallSimplex I M (smvFamily U V) k, ¬ (∀ y, σ.1.1 y ∈ U) → ∀ y, σ.1.1 y ∈ V :=
    fun σ h => ((isSmall_smvFamily_iff σ.1).1 σ.2).resolve_left h
  refine ⟨fun σ => if h : ∀ y, σ.1.1 y ∈ U then x.1 (σ.1.restrict U h)
    else x.2 (σ.1.restrict V (hV σ h)), Prod.ext (funext fun τ => ?_) (funext fun τ => ?_)⟩
  · show (if h : ∀ y, τ.toAmbient.1 y ∈ U then x.1 (τ.toAmbient.restrict U h) else _) = x.1 τ
    rw [dite_eq_left τ.toAmbient_mem, τ.restrict_toAmbient]
  · show (if h : ∀ y, τ.toAmbient.1 y ∈ U then x.1 (τ.toAmbient.restrict U h) else
      x.2 (τ.toAmbient.restrict V _)) = x.2 τ
    by_cases h : ∀ y, τ.toAmbient.1 y ∈ U
    · rw [dite_eq_left h]
      have hUV : ∀ y, τ.toAmbient.1 y ∈ U ⊓ V :=
        fun y => Opens.mem_inf.2 ⟨h y, τ.toAmbient_mem y⟩
      have hd := congrFun hx (τ.toAmbient.restrict (U ⊓ V) hUV)
      rw [smvDifference_apply, Pi.zero_apply, sub_eq_zero] at hd
      have e1 : (τ.toAmbient.restrict (U ⊓ V) hUV).toLarger inf_le_left =
          τ.toAmbient.restrict U h :=
        SmoothSimplex.toAmbient_injective (by
          rw [SmoothSimplex.toAmbient_toLarger, SmoothSimplex.toAmbient_restrict,
            SmoothSimplex.toAmbient_restrict])
      have e2 : (τ.toAmbient.restrict (U ⊓ V) hUV).toLarger inf_le_right = τ :=
        SmoothSimplex.toAmbient_injective (by
          rw [SmoothSimplex.toAmbient_toLarger, SmoothSimplex.toAmbient_restrict])
      rw [e1, e2] at hd
      exact hd
    · rw [dite_eq_right h, τ.restrict_toAmbient]

theorem smvDifference_surjective (k : ℕ) :
    Function.Surjective (smvDifference (I := I) U V k) := by
  classical
  intro h
  refine ⟨(fun τ => if hτ : ∀ y, τ.toAmbient.1 y ∈ V then
      h (τ.toAmbient.restrict (U ⊓ V) (fun y => Opens.mem_inf.2 ⟨τ.toAmbient_mem y, hτ y⟩))
    else 0, 0), ?_⟩
  funext ρ
  have hV : ∀ y, (ρ.toLarger inf_le_left).toAmbient.1 y ∈ V :=
    fun y => (Opens.mem_inf.1 (ρ.toAmbient_mem y)).2
  rw [smvDifference_apply]
  dsimp only
  rw [dite_eq_left hV, Pi.zero_apply, sub_zero]
  exact congrArg h (SmoothSimplex.toAmbient_injective (by
    rw [SmoothSimplex.toAmbient_restrict, SmoothSimplex.toAmbient_toLarger]))

variable (I) in
/-- The product of the smooth singular cochain complexes of `U` and `V`. -/
def smvMiddleComplex : CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of ℝ (SmoothCochain I U n × SmoothCochain I V n))
    (fun n => ModuleCat.ofHom ((smoothCoboundary n).prodMap (smoothCoboundary n)))
    (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      refine Prod.ext ?_ ?_
      · exact smoothCoboundary_smoothCoboundary n x.1
      · exact smoothCoboundary_smoothCoboundary n x.2)

theorem smvMiddleComplex_d (n : ℕ) :
    (smvMiddleComplex I U V).d n (n + 1) =
      ModuleCat.ofHom ((smoothCoboundary (I := I) (M := U) n).prodMap
        (smoothCoboundary (I := I) (M := V) n)) :=
  CochainComplex.of_d
    (X := fun n => ModuleCat.of ℝ (SmoothCochain I U n × SmoothCochain I V n))
    (d := fun n => ModuleCat.ofHom ((smoothCoboundary n).prodMap (smoothCoboundary n))) n

/-- The first Mayer–Vietoris map as a map of complexes. -/
def smvRestrictHom :
    smallCochainComplex I M (smvFamily U V) ⟶ smvMiddleComplex I U V where
  f n := ModuleCat.ofHom (smvRestrict U V n)
  comm' := by
    intro i j hij
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [smvMiddleComplex_d, smallCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    refine Prod.ext ?_ ?_
    · exact smoothCoboundary_smvRestrictLeft U V i g
    · exact smoothCoboundary_smvRestrictRight U V i g

/-- The second Mayer–Vietoris map as a map of complexes. -/
def smvDifferenceHom :
    smvMiddleComplex I U V ⟶ smoothCochainComplex I (U ⊓ V : Opens M) where
  f n := ModuleCat.ofHom (smvDifference U V n)
  comm' := by
    intro i j hij
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [smvMiddleComplex_d, smoothCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact smoothCoboundary_smvDifference U V i x

theorem smvRestrictHom_comp_smvDifferenceHom :
    smvRestrictHom (I := I) U V ≫ smvDifferenceHom U V = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro g
  exact smvDifference_smvRestrict U V n g

/-- The Mayer–Vietoris short complex `0 → C_{U,V}(M) → C(U) × C(V) → C(U ⊓ V) → 0`. -/
def smvShortComplex : ShortComplex (CochainComplex (ModuleCat ℝ) ℕ) :=
  ShortComplex.mk (smvRestrictHom (I := I) U V) (smvDifferenceHom U V)
    (smvRestrictHom_comp_smvDifferenceHom U V)

/-- The Mayer–Vietoris sequence of smooth singular cochain complexes is short exact. -/
theorem smvShortComplex_shortExact : (smvShortComplex (I := I) U V).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    exact exists_smvRestrict_eq U V n x hx
  · exact (ModuleCat.mono_iff_injective _).mpr (smvRestrict_injective U V n)
  · exact (ModuleCat.epi_iff_surjective _).mpr (smvDifference_surjective U V n)

/-! ### The long exact sequence with `H(M)` -/

theorem smvFamily_isOpen : ∀ b, IsOpen (smvFamily U V b) := by
  intro b
  cases b
  · exact V.isOpen
  · exact U.isOpen

theorem smvFamily_cover (hUV : U ⊔ V = ⊤) : ∀ x, ∃ b, x ∈ smvFamily U V b := by
  intro x
  have hx : x ∈ U ⊔ V := by
    rw [hUV]
    trivial
  rcases Opens.mem_sup.1 hx with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

variable (I) in
/-- `H^n(M)` is the cohomology of `{U, V}`-small cochains when `U ⊔ V = ⊤`. -/
def smvCohomologyIso (hUV : U ⊔ V = ⊤) (n : ℕ) :
    smoothSingularCohomology I M n ≅ (smallCochainComplex I M (smvFamily U V)).homology n :=
  smallRestrictCohomologyIso (smvFamily_isOpen U V) (smvFamily_cover U V hUV) n

theorem smvCohomologyIso_hom (hUV : U ⊔ V = ⊤) (n : ℕ) :
    (smvCohomologyIso I U V hUV n).hom =
      HomologicalComplex.homologyMap (smallRestrictHom (I := I) (M := M) (smvFamily U V)) n :=
  rfl

variable (I) in
/-- Restriction `C(M) → C(U) × C(V)` as a map of complexes. -/
def smvRestrictTotal : smoothCochainComplex I M ⟶ smvMiddleComplex I U V :=
  smallRestrictHom (smvFamily U V) ≫ smvRestrictHom U V

theorem smvRel (n : ℕ) : (ComplexShape.up ℕ).Rel n (n + 1) :=
  rfl

variable (I) in
/-- The Mayer–Vietoris connecting map `H^n(U ⊓ V) → H^{n+1}(M)` in smooth singular
cohomology. -/
def smvConnecting (hUV : U ⊔ V = ⊤) (n : ℕ) :
    smoothSingularCohomology I (U ⊓ V : Opens M) n ⟶ smoothSingularCohomology I M (n + 1) :=
  (smvShortComplex_shortExact (I := I) U V).δ n (n + 1) (smvRel n) ≫
    (smvCohomologyIso I U V hUV (n + 1)).inv

theorem smvRestrictTotal_comp_smvDifferenceHom :
    smvRestrictTotal I U V ≫ smvDifferenceHom U V = 0 := by
  rw [smvRestrictTotal, Category.assoc, smvRestrictHom_comp_smvDifferenceHom,
    Limits.comp_zero]

theorem homologyMap_smvRestrictTotal (hUV : U ⊔ V = ⊤) (n : ℕ) :
    HomologicalComplex.homologyMap (smvRestrictTotal I U V) n =
      (smvCohomologyIso I U V hUV n).hom ≫
        HomologicalComplex.homologyMap (smvRestrictHom (I := I) U V) n := by
  rw [smvRestrictTotal, HomologicalComplex.homologyMap_comp]
  rfl

theorem homologyMap_smvDifferenceHom_comp_smvConnecting (hUV : U ⊔ V = ⊤) (n : ℕ) :
    HomologicalComplex.homologyMap (smvDifferenceHom (I := I) U V) n ≫
      smvConnecting I U V hUV n = 0 := by
  have h := (smvShortComplex_shortExact (I := I) U V).comp_δ n (n + 1) (smvRel n)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun φ => φ ≫ (smvCohomologyIso I U V hUV (n + 1)).inv) h).trans
      Limits.zero_comp)

theorem smvConnecting_comp_homologyMap_smvRestrictTotal (hUV : U ⊔ V = ⊤) (n : ℕ) :
    smvConnecting I U V hUV n ≫
      HomologicalComplex.homologyMap (smvRestrictTotal I U V) (n + 1) = 0 := by
  rw [homologyMap_smvRestrictTotal U V hUV]
  have h := (smvShortComplex_shortExact (I := I) U V).δ_comp n (n + 1) (smvRel n)
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun φ => (smvShortComplex_shortExact (I := I) U V).δ n (n + 1) (smvRel n) ≫ φ)
      (Iso.inv_hom_id_assoc _ _)).trans h)

/-- Exactness of `H^n(M) → H^n(C(U) × C(V)) → H^n(U ⊓ V)`. -/
theorem smv_exact_middle (hUV : U ⊔ V = ⊤) (n : ℕ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap (smvRestrictTotal I U V) n)
      (HomologicalComplex.homologyMap (smvDifferenceHom (I := I) U V) n)
      (by rw [← HomologicalComplex.homologyMap_comp, smvRestrictTotal_comp_smvDifferenceHom,
        HomologicalComplex.homologyMap_zero])).Exact :=
  exact_mk_of_iso₁ (smvCohomologyIso I U V hUV n)
    ((smvShortComplex_shortExact (I := I) U V).homology_exact₂ n)
    (homologyMap_smvRestrictTotal U V hUV n)

/-- Exactness of `H^n(C(U) × C(V)) → H^n(U ⊓ V) → H^{n+1}(M)`. -/
theorem smv_exact_connecting_right (hUV : U ⊔ V = ⊤) (n : ℕ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap (smvDifferenceHom (I := I) U V) n)
      (smvConnecting I U V hUV n)
      (homologyMap_smvDifferenceHom_comp_smvConnecting U V hUV n)).Exact :=
  exact_mk_of_iso₃ (smvCohomologyIso I U V hUV (n + 1)).symm
    ((smvShortComplex_shortExact (I := I) U V).homology_exact₃ n (n + 1) (smvRel n)) rfl

/-- Exactness of `H^n(U ⊓ V) → H^{n+1}(M) → H^{n+1}(C(U) × C(V))`. -/
theorem smv_exact_connecting_left (hUV : U ⊔ V = ⊤) (n : ℕ) :
    (ShortComplex.mk (smvConnecting I U V hUV n)
      (HomologicalComplex.homologyMap (smvRestrictTotal I U V) (n + 1))
      (smvConnecting_comp_homologyMap_smvRestrictTotal U V hUV n)).Exact :=
  exact_mk_of_iso₂ (smvCohomologyIso I U V hUV (n + 1)).symm
    ((smvShortComplex_shortExact (I := I) U V).homology_exact₁ n (n + 1) (smvRel n)) rfl
    (homologyMap_smvRestrictTotal U V hUV (n + 1))

end MayerVietoris

/-! ### Naturality of the Mayer–Vietoris sequence -/

section Naturality

universe w

open TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type w} [TopologicalSpace M'] [ChartedSpace H' M']
  {f : M' → M} (hf : ContMDiff I' I ∞ f)

/-- Pullback of smooth singular cochains along a smooth map, `c ↦ (σ ↦ c (f ∘ σ))`. -/
def smvCochainPullback (k : ℕ) : SmoothCochain I M k →ₗ[ℝ] SmoothCochain I' M' k where
  toFun c σ := c (σ.pushforward f hf)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem smvCochainPullback_apply (k : ℕ) (c : SmoothCochain I M k) (σ : SmoothSimplex I' M' k) :
    smvCochainPullback hf k c σ = c (σ.pushforward f hf) :=
  rfl

theorem smoothCoboundary_smvCochainPullback (k : ℕ) (c : SmoothCochain I M k) :
    smoothCoboundary k (smvCochainPullback hf k c) =
      smvCochainPullback hf (k + 1) (smoothCoboundary k c) :=
  rfl

/-- Pullback of smooth singular cochains, as a map of complexes. -/
def smvCochainPullbackHom : smoothCochainComplex I M ⟶ smoothCochainComplex I' M' where
  f k := ModuleCat.ofHom (smvCochainPullback hf k)
  comm' := by
    intro i j hij
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [smoothCochainComplex_d, smoothCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    exact smoothCoboundary_smvCochainPullback hf i c

/-- The restriction `W' → W` of `f`, when `f(W') ⊆ W`. -/
def smvRestrictMap {W : Opens M} {W' : Opens M'} (h : ∀ x ∈ W', f x ∈ W) : W' → W :=
  fun p => ⟨f p, h p p.2⟩

theorem contMDiff_smvRestrictMap {f : M' → M} (hf : ContMDiff I' I ∞ f) {W : Opens M}
    {W' : Opens M'} (h : ∀ x ∈ W', f x ∈ W) : ContMDiff I' I ∞ (smvRestrictMap (f := f) h) :=
  (ContMDiff.subtypeVal_comp_iff W (smvRestrictMap h)).mp (hf.comp contMDiff_subtype_val)

variable {U V : Opens M} {U' V' : Opens M'}
  (hU : ∀ x ∈ U', f x ∈ U) (hV : ∀ x ∈ V', f x ∈ V)

theorem smvMapsTo_inf {f : M' → M} (hU : ∀ x ∈ U', f x ∈ U) (hV : ∀ x ∈ V', f x ∈ V) :
    ∀ x ∈ U' ⊓ V', f x ∈ U ⊓ V := fun x hx =>
  Opens.mem_inf.mpr ⟨hU x (Opens.mem_inf.mp hx).1, hV x (Opens.mem_inf.mp hx).2⟩

theorem isSmall_smvFamily_pushforward {f : M' → M} (hf : ContMDiff I' I ∞ f)
    (hU : ∀ x ∈ U', f x ∈ U) (hV : ∀ x ∈ V', f x ∈ V) {k : ℕ} {σ : SmoothSimplex I' M' k}
    (h : σ.IsSmall (smvFamily U' V')) : (σ.pushforward f hf).IsSmall (smvFamily U V) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun x => ?_⟩
  cases b
  · exact hV _ (hb x)
  · exact hU _ (hb x)

/-- Pullback of `{U, V}`-small cochains to `{U', V'}`-small cochains. -/
def smvSmallPullback (k : ℕ) :
    SmallCochain I M (smvFamily U V) k →ₗ[ℝ] SmallCochain I' M' (smvFamily U' V') k where
  toFun g σ := g ⟨σ.1.pushforward f hf, isSmall_smvFamily_pushforward hf hU hV σ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pullback of small cochains, as a map of complexes. -/
def smvSmallPullbackHom :
    smallCochainComplex I M (smvFamily U V) ⟶ smallCochainComplex I' M' (smvFamily U' V') where
  f k := ModuleCat.ofHom (smvSmallPullback hf hU hV k)
  comm' := by
    intro i j hij
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [smallCochainComplex_d, smallCochainComplex_d]
    rfl

/-- Pullback on the middle Mayer–Vietoris complexes. -/
def smvMiddlePullbackHom : smvMiddleComplex I U V ⟶ smvMiddleComplex I' U' V' where
  f n := ModuleCat.ofHom ((smvCochainPullback (contMDiff_smvRestrictMap hf hU) n).prodMap
    (smvCochainPullback (contMDiff_smvRestrictMap hf hV) n))
  comm' := by
    intro i j hij
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [smvMiddleComplex_d, smvMiddleComplex_d]
    rfl

theorem smvSmallPullbackHom_comp_smvRestrictHom :
    smvSmallPullbackHom hf hU hV ≫ smvRestrictHom U' V' =
      smvRestrictHom U V ≫ smvMiddlePullbackHom hf hU hV :=
  rfl

theorem smvMiddlePullbackHom_comp_smvDifferenceHom :
    smvMiddlePullbackHom hf hU hV ≫ smvDifferenceHom U' V' =
      smvDifferenceHom U V ≫
        smvCochainPullbackHom (contMDiff_smvRestrictMap hf (smvMapsTo_inf hU hV)) :=
  rfl

theorem smvCochainPullbackHom_comp_smallRestrictHom :
    smvCochainPullbackHom hf ≫ smallRestrictHom (smvFamily U' V') =
      smallRestrictHom (smvFamily U V) ≫ smvSmallPullbackHom hf hU hV :=
  rfl

/-- The morphism of Mayer–Vietoris short exact sequences induced by `f`. -/
def smvShortComplexMap : smvShortComplex (I := I) U V ⟶ smvShortComplex (I := I') U' V' where
  τ₁ := smvSmallPullbackHom hf hU hV
  τ₂ := smvMiddlePullbackHom hf hU hV
  τ₃ := smvCochainPullbackHom (contMDiff_smvRestrictMap hf (smvMapsTo_inf hU hV))
  comm₁₂ := smvSmallPullbackHom_comp_smvRestrictHom hf hU hV
  comm₂₃ := smvMiddlePullbackHom_comp_smvDifferenceHom hf hU hV

/-- Naturality of the Mayer–Vietoris connecting map under a smooth map `f : M' → M` sending the
cover `U', V'` of `M'` into the cover `U, V` of `M`. -/
theorem smvConnecting_naturality (hUV : U ⊔ V = ⊤) (hUV' : U' ⊔ V' = ⊤) (n : ℕ) :
    smvConnecting I U V hUV n ≫
        HomologicalComplex.homologyMap (smvCochainPullbackHom hf) (n + 1) =
      HomologicalComplex.homologyMap
          (smvCochainPullbackHom (contMDiff_smvRestrictMap hf (smvMapsTo_inf hU hV))) n ≫
        smvConnecting I' U' V' hUV' n := by
  have key1 : (smvCohomologyIso I U V hUV (n + 1)).hom ≫
      HomologicalComplex.homologyMap (smvSmallPullbackHom hf hU hV) (n + 1) =
      HomologicalComplex.homologyMap (smvCochainPullbackHom hf) (n + 1) ≫
        (smvCohomologyIso I' U' V' hUV' (n + 1)).hom := by
    have e := congrArg (fun φ => HomologicalComplex.homologyMap φ (n + 1))
      (smvCochainPullbackHom_comp_smallRestrictHom hf hU hV)
    simp only [HomologicalComplex.homologyMap_comp] at e
    exact e.symm
  have key2 : (smvCohomologyIso I U V hUV (n + 1)).inv ≫
      HomologicalComplex.homologyMap (smvCochainPullbackHom hf) (n + 1) =
      HomologicalComplex.homologyMap (smvSmallPullbackHom hf hU hV) (n + 1) ≫
        (smvCohomologyIso I' U' V' hUV' (n + 1)).inv := by
    have h2 := (Iso.eq_comp_inv (smvCohomologyIso I' U' V' hUV' (n + 1))).2 key1.symm
    exact (Iso.inv_comp_eq (smvCohomologyIso I U V hUV (n + 1))).2
      (h2.trans (Category.assoc _ _ _))
  have hδ := HomologicalComplex.HomologySequence.δ_naturality (smvShortComplexMap hf hU hV)
    (smvShortComplex_shortExact (I := I) U V) (smvShortComplex_shortExact (I := I') U' V') n
    (n + 1) (smvRel n)
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun φ => (smvShortComplex_shortExact (I := I) U V).δ n (n + 1) (smvRel n) ≫ φ)
      key2).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun φ => φ ≫ (smvCohomologyIso I' U' V' hUV' (n + 1)).inv) hδ).trans
          (Category.assoc _ _ _))))

end Naturality

/-! ### Repackaging: the middle cohomology is `H(U) × H(V)` -/

section Repackaging

open TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Middle

variable (U V : Opens M)

/-- Projection of the product complex onto the de Rham complex of `U`. -/
def smvFst : smvMiddleComplex I U V ⟶ smoothCochainComplex I U where
  f n := ModuleCat.ofHom (LinearMap.fst ℝ (SmoothCochain I U n) (SmoothCochain I V n))
  comm' := by
    intro i j hij
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [smvMiddleComplex_d, smoothCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- Projection of the product complex onto the de Rham complex of `V`. -/
def smvSnd : smvMiddleComplex I U V ⟶ smoothCochainComplex I V where
  f n := ModuleCat.ofHom (LinearMap.snd ℝ (SmoothCochain I U n) (SmoothCochain I V n))
  comm' := by
    intro i j hij
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [smvMiddleComplex_d, smoothCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- Inclusion of the de Rham complex of `U` into the product complex. -/
def smvInl : smoothCochainComplex I U ⟶ smvMiddleComplex I U V where
  f n := ModuleCat.ofHom (LinearMap.inl ℝ (SmoothCochain I U n) (SmoothCochain I V n))
  comm' := by
    intro i j hij
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [smvMiddleComplex_d, smoothCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Prod.ext rfl ?_
    exact map_zero (smoothCoboundary (I := I) (M := V) i)

/-- Inclusion of the de Rham complex of `V` into the product complex. -/
def smvInr : smoothCochainComplex I V ⟶ smvMiddleComplex I U V where
  f n := ModuleCat.ofHom (LinearMap.inr ℝ (SmoothCochain I U n) (SmoothCochain I V n))
  comm' := by
    intro i j hij
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [smvMiddleComplex_d, smoothCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Prod.ext ?_ rfl
    exact map_zero (smoothCoboundary (I := I) (M := U) i)

theorem smvInl_smvFst : smvInl I U V ≫ smvFst I U V = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem smvInr_smvSnd : smvInr I U V ≫ smvSnd I U V = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem smvInl_smvSnd : smvInl I U V ≫ smvSnd I U V = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem smvInr_smvFst : smvInr I U V ≫ smvFst I U V = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem smvFst_smvInl_add_smvSnd_smvInr :
    smvFst I U V ≫ smvInl I U V + smvSnd I U V ≫ smvInr I U V = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Prod.ext (add_zero x.1) (zero_add x.2)

theorem homologyMap_smvInl_smvFst (n : ℕ)
    (a : smoothSingularCohomology I U n) :
    (HomologicalComplex.homologyMap (smvFst I U V) n).hom
      ((HomologicalComplex.homologyMap (smvInl I U V) n).hom a) = a := by
  have h : HomologicalComplex.homologyMap (smvInl I U V) n ≫
      HomologicalComplex.homologyMap (smvFst I U V) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, smvInl_smvFst, HomologicalComplex.homologyMap_id]
  exact congrArg (fun f => f.hom a) h

theorem homologyMap_smvInr_smvSnd (n : ℕ)
    (b : smoothSingularCohomology I V n) :
    (HomologicalComplex.homologyMap (smvSnd I U V) n).hom
      ((HomologicalComplex.homologyMap (smvInr I U V) n).hom b) = b := by
  have h : HomologicalComplex.homologyMap (smvInr I U V) n ≫
      HomologicalComplex.homologyMap (smvSnd I U V) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, smvInr_smvSnd, HomologicalComplex.homologyMap_id]
  exact congrArg (fun f => f.hom b) h

theorem homologyMap_smvInl_smvSnd (n : ℕ)
    (a : smoothSingularCohomology I U n) :
    (HomologicalComplex.homologyMap (smvSnd I U V) n).hom
      ((HomologicalComplex.homologyMap (smvInl I U V) n).hom a) = 0 := by
  have h : HomologicalComplex.homologyMap (smvInl I U V) n ≫
      HomologicalComplex.homologyMap (smvSnd I U V) n = 0 := by
    rw [← HomologicalComplex.homologyMap_comp, smvInl_smvSnd, HomologicalComplex.homologyMap_zero]
  exact congrArg (fun f => f.hom a) h

theorem homologyMap_smvInr_smvFst (n : ℕ)
    (b : smoothSingularCohomology I V n) :
    (HomologicalComplex.homologyMap (smvFst I U V) n).hom
      ((HomologicalComplex.homologyMap (smvInr I U V) n).hom b) = 0 := by
  have h : HomologicalComplex.homologyMap (smvInr I U V) n ≫
      HomologicalComplex.homologyMap (smvFst I U V) n = 0 := by
    rw [← HomologicalComplex.homologyMap_comp, smvInr_smvFst, HomologicalComplex.homologyMap_zero]
  exact congrArg (fun f => f.hom b) h

theorem homologyMap_smvFst_smvInl_add (n : ℕ) (h : (smvMiddleComplex I U V).homology n) :
    (HomologicalComplex.homologyMap (smvInl I U V) n).hom
        ((HomologicalComplex.homologyMap (smvFst I U V) n).hom h) +
      (HomologicalComplex.homologyMap (smvInr I U V) n).hom
        ((HomologicalComplex.homologyMap (smvSnd I U V) n).hom h) = h := by
  have e : HomologicalComplex.homologyMap (smvFst I U V) n ≫
        HomologicalComplex.homologyMap (smvInl I U V) n +
      HomologicalComplex.homologyMap (smvSnd I U V) n ≫
        HomologicalComplex.homologyMap (smvInr I U V) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_add, smvFst_smvInl_add_smvSnd_smvInr,
      HomologicalComplex.homologyMap_id]
  exact congrArg (fun f => f.hom h) e

/-- The cohomology of the middle Mayer–Vietoris complex is `H(U) × H(V)`. -/
def smvMiddleHomologyEquiv (n : ℕ) :
    (smvMiddleComplex I U V).homology n ≃ₗ[ℝ]
      (smoothSingularCohomology I U n × smoothSingularCohomology I V n) :=
  LinearEquiv.ofLinearMap
    ((HomologicalComplex.homologyMap (smvFst I U V) n).hom.prod
      (HomologicalComplex.homologyMap (smvSnd I U V) n).hom)
    ((HomologicalComplex.homologyMap (smvInl I U V) n).hom.coprod
      (HomologicalComplex.homologyMap (smvInr I U V) n).hom)
    (by
      apply LinearMap.ext
      intro x
      refine Prod.ext ?_ ?_
      · change (HomologicalComplex.homologyMap (smvFst I U V) n).hom
            ((HomologicalComplex.homologyMap (smvInl I U V) n).hom x.1 +
              (HomologicalComplex.homologyMap (smvInr I U V) n).hom x.2) = x.1
        rw [map_add, homologyMap_smvInl_smvFst, homologyMap_smvInr_smvFst]
        exact add_zero x.1
      · change (HomologicalComplex.homologyMap (smvSnd I U V) n).hom
            ((HomologicalComplex.homologyMap (smvInl I U V) n).hom x.1 +
              (HomologicalComplex.homologyMap (smvInr I U V) n).hom x.2) = x.2
        rw [map_add, homologyMap_smvInl_smvSnd, homologyMap_smvInr_smvSnd]
        exact zero_add x.2)
    (by
      apply LinearMap.ext
      intro h
      exact homologyMap_smvFst_smvInl_add I U V n h)

theorem smvMiddleHomologyEquiv_apply (n : ℕ) (h : (smvMiddleComplex I U V).homology n) :
    smvMiddleHomologyEquiv I U V n h =
      ((HomologicalComplex.homologyMap (smvFst I U V) n).hom h,
        (HomologicalComplex.homologyMap (smvSnd I U V) n).hom h) := rfl

theorem smvMiddleHomologyEquiv_symm_apply (n : ℕ)
    (x : smoothSingularCohomology I U n × smoothSingularCohomology I V n) :
    (smvMiddleHomologyEquiv I U V n).symm x =
      (HomologicalComplex.homologyMap (smvInl I U V) n).hom x.1 +
        (HomologicalComplex.homologyMap (smvInr I U V) n).hom x.2 := rfl

end Middle

section Restated

variable (U V : Opens M)

/-- Restriction in de Rham cohomology `H(M) → H(U) × H(V)`. -/
def smvRestrictCoh (n : ℕ) :
    smoothSingularCohomology I M n →ₗ[ℝ]
      smoothSingularCohomology I U n × smoothSingularCohomology I V n :=
  (HomologicalComplex.homologyMap (smvCochainPullbackHom (contMDiff_subtype_val (I := I) (U := U) (n := ∞))) n).hom.prod
    (HomologicalComplex.homologyMap (smvCochainPullbackHom (contMDiff_subtype_val (I := I) (U := V) (n := ∞))) n).hom

/-- The difference of restrictions `H(U) × H(V) → H(U ⊓ V)`, `(a, b) ↦ a|_{U ⊓ V} - b|_{U ⊓ V}`. -/
def smvDifferenceCoh (n : ℕ) :
    smoothSingularCohomology I U n × smoothSingularCohomology I V n →ₗ[ℝ]
      smoothSingularCohomology I (U ⊓ V : Opens M) n :=
  (HomologicalComplex.homologyMap (smvCochainPullbackHom
      (contMDiff_inclusion (I := I) (n := ∞) (inf_le_left : U ⊓ V ≤ U))) n).hom.coprod
    (-(HomologicalComplex.homologyMap (smvCochainPullbackHom
      (contMDiff_inclusion (I := I) (n := ∞) (inf_le_right : U ⊓ V ≤ V))) n).hom)

theorem smvRestrictTotal_smvFst :
    smvRestrictTotal I U V ≫ smvFst I U V =
      smvCochainPullbackHom (contMDiff_subtype_val (I := I) (U := U) (n := ∞)) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro η
  rfl

theorem smvRestrictTotal_smvSnd :
    smvRestrictTotal I U V ≫ smvSnd I U V =
      smvCochainPullbackHom (contMDiff_subtype_val (I := I) (U := V) (n := ∞)) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro η
  rfl

theorem smvInl_smvDifferenceHom :
    smvInl I U V ≫ smvDifferenceHom (I := I) U V =
      smvCochainPullbackHom
        (contMDiff_inclusion (I := I) (n := ∞) (inf_le_left : U ⊓ V ≤ U)) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  funext ρ
  change α (ρ.toLarger inf_le_left) - (0 : SmoothCochain I V n) (ρ.toLarger inf_le_right) =
    α (ρ.toLarger inf_le_left)
  rw [Pi.zero_apply, sub_zero]

theorem smvInr_smvDifferenceHom :
    smvInr I U V ≫ smvDifferenceHom (I := I) U V =
      -smvCochainPullbackHom
        (contMDiff_inclusion (I := I) (n := ∞) (inf_le_right : U ⊓ V ≤ V)) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro β
  funext ρ
  change (0 : SmoothCochain I U n) (ρ.toLarger inf_le_left) - β (ρ.toLarger inf_le_right) =
    -β (ρ.toLarger inf_le_right)
  rw [Pi.zero_apply, zero_sub]

theorem smvMiddleHomologyEquiv_comp_homologyMap_smvRestrictTotal (n : ℕ) :
    (smvMiddleHomologyEquiv I U V n).toLinearMap ∘ₗ
        (HomologicalComplex.homologyMap (smvRestrictTotal I U V) n).hom =
      smvRestrictCoh I U V n := by
  apply LinearMap.ext
  intro c
  have h1 := congrArg (fun f => f.hom c)
    (HomologicalComplex.homologyMap_comp (φ := smvRestrictTotal I U V) (ψ := smvFst I U V) (i := n))
  have h2 := congrArg (fun f => f.hom c)
    (HomologicalComplex.homologyMap_comp (φ := smvRestrictTotal I U V) (ψ := smvSnd I U V) (i := n))
  rw [smvRestrictTotal_smvFst] at h1
  rw [smvRestrictTotal_smvSnd] at h2
  exact Prod.ext h1.symm h2.symm

theorem homologyMap_smvDifferenceHom_comp_symm (n : ℕ) :
    (HomologicalComplex.homologyMap (smvDifferenceHom (I := I) U V) n).hom ∘ₗ
        (smvMiddleHomologyEquiv I U V n).symm.toLinearMap =
      smvDifferenceCoh I U V n := by
  apply LinearMap.ext
  intro x
  have h1 := congrArg (fun f => f.hom x.1)
    (HomologicalComplex.homologyMap_comp (φ := smvInl I U V) (ψ := smvDifferenceHom (I := I) U V) (i := n))
  have h2 := congrArg (fun f => f.hom x.2)
    (HomologicalComplex.homologyMap_comp (φ := smvInr I U V) (ψ := smvDifferenceHom (I := I) U V) (i := n))
  rw [smvInl_smvDifferenceHom] at h1
  rw [smvInr_smvDifferenceHom, HomologicalComplex.homologyMap_neg] at h2
  change (HomologicalComplex.homologyMap (smvDifferenceHom (I := I) U V) n).hom
      ((HomologicalComplex.homologyMap (smvInl I U V) n).hom x.1 +
        (HomologicalComplex.homologyMap (smvInr I U V) n).hom x.2) = _
  rw [map_add]
  exact congrArg₂ (· + ·) h1.symm h2.symm

theorem smvRestrictCoh_apply_eq (n : ℕ) (c : smoothSingularCohomology I M n) :
    smvRestrictCoh I U V n c = smvMiddleHomologyEquiv I U V n
      ((HomologicalComplex.homologyMap (smvRestrictTotal I U V) n).hom c) :=
  (LinearMap.congr_fun (smvMiddleHomologyEquiv_comp_homologyMap_smvRestrictTotal I U V n) c).symm

theorem smvDifferenceCoh_apply_eq (n : ℕ)
    (x : smoothSingularCohomology I U n × smoothSingularCohomology I V n) :
    smvDifferenceCoh I U V n x = (HomologicalComplex.homologyMap (smvDifferenceHom (I := I) U V) n).hom
      ((smvMiddleHomologyEquiv I U V n).symm x) :=
  (LinearMap.congr_fun (homologyMap_smvDifferenceHom_comp_symm I U V n) x).symm

/-- Mayer–Vietoris, exactness at `H(U) × H(V)`. -/
theorem range_smvRestrictCoh_eq_ker (hUV : U ⊔ V = ⊤) (n : ℕ) :
    LinearMap.range (smvRestrictCoh I U V n) = LinearMap.ker (smvDifferenceCoh I U V n) := by
  have hex : LinearMap.range (HomologicalComplex.homologyMap (smvRestrictTotal I U V) n).hom =
      LinearMap.ker (HomologicalComplex.homologyMap (smvDifferenceHom (I := I) U V) n).hom :=
    (smv_exact_middle (I := I) U V hUV n).moduleCat_range_eq_ker
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    have hc : (HomologicalComplex.homologyMap (smvRestrictTotal I U V) n).hom c ∈
        LinearMap.ker (HomologicalComplex.homologyMap (smvDifferenceHom (I := I) U V) n).hom := by
      rw [← hex]
      exact LinearMap.mem_range_self _ c
    have key : smvDifferenceCoh I U V n (smvRestrictCoh I U V n c) =
        (HomologicalComplex.homologyMap (smvDifferenceHom (I := I) U V) n).hom
          ((HomologicalComplex.homologyMap (smvRestrictTotal I U V) n).hom c) :=
      (smvDifferenceCoh_apply_eq I U V n _).trans
        ((congrArg (fun y => (HomologicalComplex.homologyMap (smvDifferenceHom (I := I) U V) n).hom
          ((smvMiddleHomologyEquiv I U V n).symm y)) (smvRestrictCoh_apply_eq I U V n c)).trans
        (congrArg (HomologicalComplex.homologyMap (smvDifferenceHom (I := I) U V) n).hom
          ((smvMiddleHomologyEquiv I U V n).symm_apply_apply _)))
    exact key.trans hc
  · intro hx
    have hx' : (smvMiddleHomologyEquiv I U V n).symm x ∈
        LinearMap.ker (HomologicalComplex.homologyMap (smvDifferenceHom (I := I) U V) n).hom :=
      (smvDifferenceCoh_apply_eq I U V n x).symm.trans hx
    rw [← hex] at hx'
    obtain ⟨c, hc⟩ := hx'
    exact ⟨c, (smvRestrictCoh_apply_eq I U V n c).trans
      ((congrArg (smvMiddleHomologyEquiv I U V n) hc).trans
        ((smvMiddleHomologyEquiv I U V n).apply_symm_apply x))⟩

/-- Mayer–Vietoris, exactness at `H^n(U ⊓ V)`. -/
theorem range_smvDifferenceCoh_eq_ker (hUV : U ⊔ V = ⊤) (n : ℕ) :
    LinearMap.range (smvDifferenceCoh I U V n) =
      LinearMap.ker (smvConnecting I U V hUV n).hom := by
  have hex : LinearMap.range (HomologicalComplex.homologyMap (smvDifferenceHom (I := I) U V) n).hom =
      LinearMap.ker (smvConnecting I U V hUV n).hom :=
    (smv_exact_connecting_right (I := I) U V hUV n).moduleCat_range_eq_ker
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    rw [← hex]
    exact ⟨(smvMiddleHomologyEquiv I U V n).symm x, (smvDifferenceCoh_apply_eq I U V n x).symm⟩
  · intro hz
    rw [← hex] at hz
    obtain ⟨h, rfl⟩ := hz
    exact ⟨smvMiddleHomologyEquiv I U V n h, (smvDifferenceCoh_apply_eq I U V n _).trans
      (congrArg (HomologicalComplex.homologyMap (smvDifferenceHom (I := I) U V) n).hom
        ((smvMiddleHomologyEquiv I U V n).symm_apply_apply h))⟩

/-- Mayer–Vietoris, exactness at `H^{n+1}(M)`. -/
theorem range_smvConnecting_eq_ker (hUV : U ⊔ V = ⊤) (n : ℕ) :
    LinearMap.range (smvConnecting I U V hUV n).hom =
      LinearMap.ker (smvRestrictCoh I U V (n + 1)) := by
  have hex : LinearMap.range (smvConnecting I U V hUV n).hom =
      LinearMap.ker (HomologicalComplex.homologyMap (smvRestrictTotal I U V) (n + 1)).hom :=
    (smv_exact_connecting_left (I := I) U V hUV n).moduleCat_range_eq_ker
  ext z
  constructor
  · intro hz
    rw [hex] at hz
    have hz' : (HomologicalComplex.homologyMap (smvRestrictTotal I U V) (n + 1)).hom z = 0 := hz
    show smvRestrictCoh I U V (n + 1) z = 0
    exact (smvRestrictCoh_apply_eq I U V (n + 1) z).trans
      ((congrArg (smvMiddleHomologyEquiv I U V (n + 1)) hz').trans (map_zero _))
  · intro hz
    have hz' : smvMiddleHomologyEquiv I U V (n + 1)
        ((HomologicalComplex.homologyMap (smvRestrictTotal I U V) (n + 1)).hom z) = 0 :=
      (smvRestrictCoh_apply_eq I U V (n + 1) z).symm.trans hz
    rw [LinearEquiv.map_eq_zero_iff] at hz'
    rw [hex]
    exact hz'

end Restated

end Repackaging

end IndexTheory.DeRham
