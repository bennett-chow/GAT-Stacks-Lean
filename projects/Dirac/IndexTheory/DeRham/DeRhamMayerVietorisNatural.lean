import IndexTheory.DeRham.DeRhamMayerVietoris
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! # Mayer–Vietoris in de Rham cohomology: repackaging and naturality

* `mvMiddleHomologyEquiv`: the cohomology of the middle complex `mvMiddleComplex` is
  `H(U) × H(V)`; the long exact sequence restated with `H(U) × H(V)` in the middle:
  `range_mvRestrictCoh_eq_ker`, `range_mvDifferenceCoh_eq_ker`, `range_mvConnecting_eq_ker`,
  for the restriction `mvRestrictCoh : H(M) → H(U) × H(V)` and the difference
  `mvDifferenceCoh : H(U) × H(V) → H(U ⊓ V)`.
* Naturality under a smooth map `f : M' → M` with `f(U') ⊆ U`, `f(V') ⊆ V`: a morphism of the
  Mayer–Vietoris short exact sequences (`mvShortComplexMap`), naturality of the connecting map
  (`mvConnecting_naturality`) and of the restated maps (`mvRestrictCoh_naturality`,
  `mvDifferenceCoh_naturality`).
* Arbitrary open `U, V : Opens M`: the sequence
  `H(U ⊔ V) → H(U) × H(V) → H(U ⊓ V) → H^{n+1}(U ⊔ V)` is exact
  (`range_mvGenRestrictCoh_eq_ker`, `range_mvDifferenceCoh_eq_ker_mvGenConnecting`,
  `range_mvGenConnecting_eq_ker`), obtained from the cover of the open submanifold `U ⊔ V` by the
  copies `opensIn (U ⊔ V) U`, `opensIn (U ⊔ V) V`, whose de Rham cohomology is identified with
  that of `U`, `V`, `U ⊓ V` by the linear isomorphisms `mvGenEquivLeft`, `mvGenEquivRight`,
  `mvGenEquivInter` (pullback along mutually inverse smooth maps, `opensInCohomologyEquiv`).
-/

noncomputable section

open Bundle Set Function Filter TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Topology Manifold ContDiff Bundle

namespace IndexTheory.DeRham

universe u v w

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

section Repackaging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

section Middle

variable (U V : Opens M)

/-- Projection of the product complex onto the de Rham complex of `U`. -/
def mvFst : mvMiddleComplex I U V ⟶ deRhamCochainComplex (IM := I) (M := U) where
  f n := ModuleCat.ofHom (LinearMap.fst ℝ (DifferentialForm I U n) (DifferentialForm I V n))
  comm' := by
    intro i j hij
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [mvMiddleComplex_d, deRhamCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- Projection of the product complex onto the de Rham complex of `V`. -/
def mvSnd : mvMiddleComplex I U V ⟶ deRhamCochainComplex (IM := I) (M := V) where
  f n := ModuleCat.ofHom (LinearMap.snd ℝ (DifferentialForm I U n) (DifferentialForm I V n))
  comm' := by
    intro i j hij
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [mvMiddleComplex_d, deRhamCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- Inclusion of the de Rham complex of `U` into the product complex. -/
def mvInl : deRhamCochainComplex (IM := I) (M := U) ⟶ mvMiddleComplex I U V where
  f n := ModuleCat.ofHom (LinearMap.inl ℝ (DifferentialForm I U n) (DifferentialForm I V n))
  comm' := by
    intro i j hij
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [mvMiddleComplex_d, deRhamCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Prod.ext rfl ?_
    exact map_zero (exteriorDerivativeLinearMap (IM := I) (M := V) i)

/-- Inclusion of the de Rham complex of `V` into the product complex. -/
def mvInr : deRhamCochainComplex (IM := I) (M := V) ⟶ mvMiddleComplex I U V where
  f n := ModuleCat.ofHom (LinearMap.inr ℝ (DifferentialForm I U n) (DifferentialForm I V n))
  comm' := by
    intro i j hij
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [mvMiddleComplex_d, deRhamCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Prod.ext ?_ rfl
    exact map_zero (exteriorDerivativeLinearMap (IM := I) (M := U) i)

theorem mvInl_mvFst : mvInl I U V ≫ mvFst I U V = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem mvInr_mvSnd : mvInr I U V ≫ mvSnd I U V = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem mvInl_mvSnd : mvInl I U V ≫ mvSnd I U V = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem mvInr_mvFst : mvInr I U V ≫ mvFst I U V = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem mvFst_mvInl_add_mvSnd_mvInr :
    mvFst I U V ≫ mvInl I U V + mvSnd I U V ≫ mvInr I U V = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Prod.ext (add_zero x.1) (zero_add x.2)

theorem homologyMap_mvInl_mvFst (n : ℕ)
    (a : deRhamCohomology (IM := I) (M := U) n) :
    (HomologicalComplex.homologyMap (mvFst I U V) n).hom
      ((HomologicalComplex.homologyMap (mvInl I U V) n).hom a) = a := by
  have h : HomologicalComplex.homologyMap (mvInl I U V) n ≫
      HomologicalComplex.homologyMap (mvFst I U V) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, mvInl_mvFst, HomologicalComplex.homologyMap_id]
  exact congrArg (fun f => f.hom a) h

theorem homologyMap_mvInr_mvSnd (n : ℕ)
    (b : deRhamCohomology (IM := I) (M := V) n) :
    (HomologicalComplex.homologyMap (mvSnd I U V) n).hom
      ((HomologicalComplex.homologyMap (mvInr I U V) n).hom b) = b := by
  have h : HomologicalComplex.homologyMap (mvInr I U V) n ≫
      HomologicalComplex.homologyMap (mvSnd I U V) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, mvInr_mvSnd, HomologicalComplex.homologyMap_id]
  exact congrArg (fun f => f.hom b) h

theorem homologyMap_mvInl_mvSnd (n : ℕ)
    (a : deRhamCohomology (IM := I) (M := U) n) :
    (HomologicalComplex.homologyMap (mvSnd I U V) n).hom
      ((HomologicalComplex.homologyMap (mvInl I U V) n).hom a) = 0 := by
  have h : HomologicalComplex.homologyMap (mvInl I U V) n ≫
      HomologicalComplex.homologyMap (mvSnd I U V) n = 0 := by
    rw [← HomologicalComplex.homologyMap_comp, mvInl_mvSnd, HomologicalComplex.homologyMap_zero]
  exact congrArg (fun f => f.hom a) h

theorem homologyMap_mvInr_mvFst (n : ℕ)
    (b : deRhamCohomology (IM := I) (M := V) n) :
    (HomologicalComplex.homologyMap (mvFst I U V) n).hom
      ((HomologicalComplex.homologyMap (mvInr I U V) n).hom b) = 0 := by
  have h : HomologicalComplex.homologyMap (mvInr I U V) n ≫
      HomologicalComplex.homologyMap (mvFst I U V) n = 0 := by
    rw [← HomologicalComplex.homologyMap_comp, mvInr_mvFst, HomologicalComplex.homologyMap_zero]
  exact congrArg (fun f => f.hom b) h

theorem homologyMap_mvFst_mvInl_add (n : ℕ) (h : (mvMiddleComplex I U V).homology n) :
    (HomologicalComplex.homologyMap (mvInl I U V) n).hom
        ((HomologicalComplex.homologyMap (mvFst I U V) n).hom h) +
      (HomologicalComplex.homologyMap (mvInr I U V) n).hom
        ((HomologicalComplex.homologyMap (mvSnd I U V) n).hom h) = h := by
  have e : HomologicalComplex.homologyMap (mvFst I U V) n ≫
        HomologicalComplex.homologyMap (mvInl I U V) n +
      HomologicalComplex.homologyMap (mvSnd I U V) n ≫
        HomologicalComplex.homologyMap (mvInr I U V) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_add, mvFst_mvInl_add_mvSnd_mvInr,
      HomologicalComplex.homologyMap_id]
  exact congrArg (fun f => f.hom h) e

/-- The cohomology of the middle Mayer–Vietoris complex is `H(U) × H(V)`. -/
def mvMiddleHomologyEquiv (n : ℕ) :
    (mvMiddleComplex I U V).homology n ≃ₗ[ℝ]
      (deRhamCohomology (IM := I) (M := U) n × deRhamCohomology (IM := I) (M := V) n) :=
  LinearEquiv.ofLinearMap
    ((HomologicalComplex.homologyMap (mvFst I U V) n).hom.prod
      (HomologicalComplex.homologyMap (mvSnd I U V) n).hom)
    ((HomologicalComplex.homologyMap (mvInl I U V) n).hom.coprod
      (HomologicalComplex.homologyMap (mvInr I U V) n).hom)
    (by
      apply LinearMap.ext
      intro x
      refine Prod.ext ?_ ?_
      · change (HomologicalComplex.homologyMap (mvFst I U V) n).hom
            ((HomologicalComplex.homologyMap (mvInl I U V) n).hom x.1 +
              (HomologicalComplex.homologyMap (mvInr I U V) n).hom x.2) = x.1
        rw [map_add, homologyMap_mvInl_mvFst, homologyMap_mvInr_mvFst]
        exact add_zero x.1
      · change (HomologicalComplex.homologyMap (mvSnd I U V) n).hom
            ((HomologicalComplex.homologyMap (mvInl I U V) n).hom x.1 +
              (HomologicalComplex.homologyMap (mvInr I U V) n).hom x.2) = x.2
        rw [map_add, homologyMap_mvInl_mvSnd, homologyMap_mvInr_mvSnd]
        exact zero_add x.2)
    (by
      apply LinearMap.ext
      intro h
      exact homologyMap_mvFst_mvInl_add I U V n h)

theorem mvMiddleHomologyEquiv_apply (n : ℕ) (h : (mvMiddleComplex I U V).homology n) :
    mvMiddleHomologyEquiv I U V n h =
      ((HomologicalComplex.homologyMap (mvFst I U V) n).hom h,
        (HomologicalComplex.homologyMap (mvSnd I U V) n).hom h) := rfl

theorem mvMiddleHomologyEquiv_symm_apply (n : ℕ)
    (x : deRhamCohomology (IM := I) (M := U) n × deRhamCohomology (IM := I) (M := V) n) :
    (mvMiddleHomologyEquiv I U V n).symm x =
      (HomologicalComplex.homologyMap (mvInl I U V) n).hom x.1 +
        (HomologicalComplex.homologyMap (mvInr I U V) n).hom x.2 := rfl

end Middle

section Restated

variable (U V : Opens M)

/-- Restriction in de Rham cohomology `H(M) → H(U) × H(V)`. -/
def mvRestrictCoh (n : ℕ) :
    deRhamCohomology (IM := I) (M := M) n →ₗ[ℝ]
      deRhamCohomology (IM := I) (M := U) n × deRhamCohomology (IM := I) (M := V) n :=
  (pullbackCohomologyMap (Subtype.val : U → M) contMDiff_subtype_val n).hom.prod
    (pullbackCohomologyMap (Subtype.val : V → M) contMDiff_subtype_val n).hom

/-- The difference of restrictions `H(U) × H(V) → H(U ⊓ V)`, `(a, b) ↦ a|_{U ⊓ V} - b|_{U ⊓ V}`. -/
def mvDifferenceCoh (n : ℕ) :
    deRhamCohomology (IM := I) (M := U) n × deRhamCohomology (IM := I) (M := V) n →ₗ[ℝ]
      deRhamCohomology (IM := I) (M := (U ⊓ V : Opens M)) n :=
  (pullbackCohomologyMap (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
      (contMDiff_inclusion _) n).hom.coprod
    (-(pullbackCohomologyMap (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
      (contMDiff_inclusion _) n).hom)

theorem mvRestrictHom_mvFst :
    mvRestrictHom I U V ≫ mvFst I U V =
      pullbackCochainMap (Subtype.val : U → M) contMDiff_subtype_val := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro η
  rfl

theorem mvRestrictHom_mvSnd :
    mvRestrictHom I U V ≫ mvSnd I U V =
      pullbackCochainMap (Subtype.val : V → M) contMDiff_subtype_val := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro η
  rfl

theorem mvInl_mvDifferenceHom :
    mvInl I U V ≫ mvDifferenceHom I U V =
      pullbackCochainMap (Opens.inclusion (inf_le_left : U ⊓ V ≤ U)) (contMDiff_inclusion _) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  change restrictIncl I (inf_le_left : U ⊓ V ≤ U) n α -
      restrictIncl I (inf_le_right : U ⊓ V ≤ V) n 0 =
    restrictIncl I (inf_le_left : U ⊓ V ≤ U) n α
  rw [map_zero, sub_zero]

theorem mvInr_mvDifferenceHom :
    mvInr I U V ≫ mvDifferenceHom I U V =
      -pullbackCochainMap (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
        (contMDiff_inclusion _) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro β
  change restrictIncl I (inf_le_left : U ⊓ V ≤ U) n 0 -
      restrictIncl I (inf_le_right : U ⊓ V ≤ V) n β =
    -restrictIncl I (inf_le_right : U ⊓ V ≤ V) n β
  rw [map_zero, zero_sub]

theorem mvMiddleHomologyEquiv_comp_homologyMap_mvRestrictHom (n : ℕ) :
    (mvMiddleHomologyEquiv I U V n).toLinearMap ∘ₗ
        (HomologicalComplex.homologyMap (mvRestrictHom I U V) n).hom =
      mvRestrictCoh I U V n := by
  apply LinearMap.ext
  intro c
  have h1 := congrArg (fun f => f.hom c)
    (HomologicalComplex.homologyMap_comp (φ := mvRestrictHom I U V) (ψ := mvFst I U V) (i := n))
  have h2 := congrArg (fun f => f.hom c)
    (HomologicalComplex.homologyMap_comp (φ := mvRestrictHom I U V) (ψ := mvSnd I U V) (i := n))
  rw [mvRestrictHom_mvFst] at h1
  rw [mvRestrictHom_mvSnd] at h2
  exact Prod.ext h1.symm h2.symm

theorem homologyMap_mvDifferenceHom_comp_symm (n : ℕ) :
    (HomologicalComplex.homologyMap (mvDifferenceHom I U V) n).hom ∘ₗ
        (mvMiddleHomologyEquiv I U V n).symm.toLinearMap =
      mvDifferenceCoh I U V n := by
  apply LinearMap.ext
  intro x
  have h1 := congrArg (fun f => f.hom x.1)
    (HomologicalComplex.homologyMap_comp (φ := mvInl I U V) (ψ := mvDifferenceHom I U V) (i := n))
  have h2 := congrArg (fun f => f.hom x.2)
    (HomologicalComplex.homologyMap_comp (φ := mvInr I U V) (ψ := mvDifferenceHom I U V) (i := n))
  rw [mvInl_mvDifferenceHom] at h1
  rw [mvInr_mvDifferenceHom, HomologicalComplex.homologyMap_neg] at h2
  change (HomologicalComplex.homologyMap (mvDifferenceHom I U V) n).hom
      ((HomologicalComplex.homologyMap (mvInl I U V) n).hom x.1 +
        (HomologicalComplex.homologyMap (mvInr I U V) n).hom x.2) = _
  rw [map_add]
  exact congrArg₂ (· + ·) h1.symm h2.symm

theorem mvRestrictCoh_apply_eq (n : ℕ) (c : deRhamCohomology (IM := I) (M := M) n) :
    mvRestrictCoh I U V n c = mvMiddleHomologyEquiv I U V n
      ((HomologicalComplex.homologyMap (mvRestrictHom I U V) n).hom c) :=
  (LinearMap.congr_fun (mvMiddleHomologyEquiv_comp_homologyMap_mvRestrictHom I U V n) c).symm

theorem mvDifferenceCoh_apply_eq (n : ℕ)
    (x : deRhamCohomology (IM := I) (M := U) n × deRhamCohomology (IM := I) (M := V) n) :
    mvDifferenceCoh I U V n x = (HomologicalComplex.homologyMap (mvDifferenceHom I U V) n).hom
      ((mvMiddleHomologyEquiv I U V n).symm x) :=
  (LinearMap.congr_fun (homologyMap_mvDifferenceHom_comp_symm I U V n) x).symm

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- Mayer–Vietoris, exactness at `H(U) × H(V)`. -/
theorem range_mvRestrictCoh_eq_ker (hUV : U ⊔ V = ⊤) (n : ℕ) :
    LinearMap.range (mvRestrictCoh I U V n) = LinearMap.ker (mvDifferenceCoh I U V n) := by
  have hex : LinearMap.range (HomologicalComplex.homologyMap (mvRestrictHom I U V) n).hom =
      LinearMap.ker (HomologicalComplex.homologyMap (mvDifferenceHom I U V) n).hom :=
    (mayerVietoris_exact_middle I U V hUV n).moduleCat_range_eq_ker
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    have hc : (HomologicalComplex.homologyMap (mvRestrictHom I U V) n).hom c ∈
        LinearMap.ker (HomologicalComplex.homologyMap (mvDifferenceHom I U V) n).hom := by
      rw [← hex]
      exact LinearMap.mem_range_self _ c
    have key : mvDifferenceCoh I U V n (mvRestrictCoh I U V n c) =
        (HomologicalComplex.homologyMap (mvDifferenceHom I U V) n).hom
          ((HomologicalComplex.homologyMap (mvRestrictHom I U V) n).hom c) :=
      (mvDifferenceCoh_apply_eq I U V n _).trans
        ((congrArg (fun y => (HomologicalComplex.homologyMap (mvDifferenceHom I U V) n).hom
          ((mvMiddleHomologyEquiv I U V n).symm y)) (mvRestrictCoh_apply_eq I U V n c)).trans
        (congrArg (HomologicalComplex.homologyMap (mvDifferenceHom I U V) n).hom
          ((mvMiddleHomologyEquiv I U V n).symm_apply_apply _)))
    exact key.trans hc
  · intro hx
    have hx' : (mvMiddleHomologyEquiv I U V n).symm x ∈
        LinearMap.ker (HomologicalComplex.homologyMap (mvDifferenceHom I U V) n).hom :=
      (mvDifferenceCoh_apply_eq I U V n x).symm.trans hx
    rw [← hex] at hx'
    obtain ⟨c, hc⟩ := hx'
    exact ⟨c, (mvRestrictCoh_apply_eq I U V n c).trans
      ((congrArg (mvMiddleHomologyEquiv I U V n) hc).trans
        ((mvMiddleHomologyEquiv I U V n).apply_symm_apply x))⟩

/-- Mayer–Vietoris, exactness at `H^n(U ⊓ V)`. -/
theorem range_mvDifferenceCoh_eq_ker (hUV : U ⊔ V = ⊤) (n : ℕ) :
    LinearMap.range (mvDifferenceCoh I U V n) =
      LinearMap.ker (mvConnecting I U V hUV n).hom := by
  have hex : LinearMap.range (HomologicalComplex.homologyMap (mvDifferenceHom I U V) n).hom =
      LinearMap.ker (mvConnecting I U V hUV n).hom :=
    (mayerVietoris_exact_connecting_right I U V hUV n).moduleCat_range_eq_ker
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    rw [← hex]
    exact ⟨(mvMiddleHomologyEquiv I U V n).symm x, (mvDifferenceCoh_apply_eq I U V n x).symm⟩
  · intro hz
    rw [← hex] at hz
    obtain ⟨h, rfl⟩ := hz
    exact ⟨mvMiddleHomologyEquiv I U V n h, (mvDifferenceCoh_apply_eq I U V n _).trans
      (congrArg (HomologicalComplex.homologyMap (mvDifferenceHom I U V) n).hom
        ((mvMiddleHomologyEquiv I U V n).symm_apply_apply h))⟩

/-- Mayer–Vietoris, exactness at `H^{n+1}(M)`. -/
theorem range_mvConnecting_eq_ker (hUV : U ⊔ V = ⊤) (n : ℕ) :
    LinearMap.range (mvConnecting I U V hUV n).hom =
      LinearMap.ker (mvRestrictCoh I U V (n + 1)) := by
  have hex : LinearMap.range (mvConnecting I U V hUV n).hom =
      LinearMap.ker (HomologicalComplex.homologyMap (mvRestrictHom I U V) (n + 1)).hom :=
    (mayerVietoris_exact_connecting_left I U V hUV n).moduleCat_range_eq_ker
  ext z
  constructor
  · intro hz
    rw [hex] at hz
    have hz' : (HomologicalComplex.homologyMap (mvRestrictHom I U V) (n + 1)).hom z = 0 := hz
    show mvRestrictCoh I U V (n + 1) z = 0
    exact (mvRestrictCoh_apply_eq I U V (n + 1) z).trans
      ((congrArg (mvMiddleHomologyEquiv I U V (n + 1)) hz').trans (map_zero _))
  · intro hz
    have hz' : mvMiddleHomologyEquiv I U V (n + 1)
        ((HomologicalComplex.homologyMap (mvRestrictHom I U V) (n + 1)).hom z) = 0 :=
      (mvRestrictCoh_apply_eq I U V (n + 1) z).symm.trans hz
    rw [LinearEquiv.map_eq_zero_iff] at hz'
    rw [hex]
    exact hz'

end Restated

end Repackaging

/-! ### Naturality under smooth maps of covered manifolds -/

section Naturality

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type v} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {M' : Type w} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-- A map `f : M' → M` restricted to open sets `W' → W` with `f(W') ⊆ W`. -/
def restrictMap {W : Opens M} {W' : Opens M'} (f : M' → M) (h : ∀ x ∈ W', f x ∈ W) : W' → W :=
  fun p => ⟨f p, h p p.2⟩

omit [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
theorem contMDiff_restrictMap {W : Opens M} {W' : Opens M'} {f : M' → M}
    (hf : ContMDiff I' I ∞ f) (h : ∀ x ∈ W', f x ∈ W) :
    ContMDiff I' I ∞ (restrictMap f h) :=
  (ContMDiff.subtypeVal_comp_iff W (restrictMap f h)).mp (hf.comp contMDiff_subtype_val)

theorem pullback_subtype_val_pullback {W : Opens M} {W' : Opens M'} {f : M' → M}
    (hf : ContMDiff I' I ∞ f) (h : ∀ x ∈ W', f x ∈ W) {n : ℕ} (η : DifferentialForm I M n) :
    pullback (Subtype.val : W' → M') contMDiff_subtype_val (pullback f hf η) =
      pullback (restrictMap f h) (contMDiff_restrictMap I I' hf h)
        (pullback (Subtype.val : W → M) contMDiff_subtype_val η) :=
  (pullback_comp Subtype.val contMDiff_subtype_val f hf η).symm.trans
    (pullback_comp (restrictMap f h) (contMDiff_restrictMap I I' hf h) Subtype.val
      contMDiff_subtype_val η)

theorem pullback_inclusion_pullback_restrictMap {W Z : Opens M} {W' Z' : Opens M'} {f : M' → M}
    (hf : ContMDiff I' I ∞ f) (hW : ∀ x ∈ W', f x ∈ W) (hZ : ∀ x ∈ Z', f x ∈ Z)
    (hZW : Z ≤ W) (hZW' : Z' ≤ W') {n : ℕ} (α : DifferentialForm I W n) :
    pullback (Opens.inclusion hZW') (contMDiff_inclusion hZW')
        (pullback (restrictMap f hW) (contMDiff_restrictMap I I' hf hW) α) =
      pullback (restrictMap f hZ) (contMDiff_restrictMap I I' hf hZ)
        (pullback (Opens.inclusion hZW) (contMDiff_inclusion hZW) α) :=
  (pullback_comp (Opens.inclusion hZW') (contMDiff_inclusion hZW') (restrictMap f hW)
      (contMDiff_restrictMap I I' hf hW) α).symm.trans
    (pullback_comp (restrictMap f hZ) (contMDiff_restrictMap I I' hf hZ) (Opens.inclusion hZW)
      (contMDiff_inclusion hZW) α)

variable [BoundarylessManifold I M] [BoundarylessManifold I' M']
  (U V : Opens M) (U' V' : Opens M') {f : M' → M} (hf : ContMDiff I' I ∞ f)
  (hU : ∀ x ∈ U', f x ∈ U) (hV : ∀ x ∈ V', f x ∈ V)

theorem mapsTo_inf_of_mapsTo (hU : ∀ x ∈ U', f x ∈ U) (hV : ∀ x ∈ V', f x ∈ V) :
    ∀ x ∈ U' ⊓ V', f x ∈ U ⊓ V := fun x hx =>
  Opens.mem_inf.mpr ⟨hU x (Opens.mem_inf.mp hx).1, hV x (Opens.mem_inf.mp hx).2⟩

/-- The map of middle Mayer–Vietoris complexes induced by `f`. -/
def mvMiddleMap : mvMiddleComplex I U V ⟶ mvMiddleComplex I' U' V' where
  f n := ModuleCat.ofHom
    ((pullbackLinearMap (restrictMap f hU) (contMDiff_restrictMap I I' hf hU) n).prodMap
      (pullbackLinearMap (restrictMap f hV) (contMDiff_restrictMap I I' hf hV) n))
  comm' := by
    intro i j hij
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [mvMiddleComplex_d, mvMiddleComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Prod.ext ?_ ?_
    · exact (exteriorDerivative_pullback (restrictMap f hU)
        (contMDiff_restrictMap I I' hf hU) x.1).symm
    · exact (exteriorDerivative_pullback (restrictMap f hV)
        (contMDiff_restrictMap I I' hf hV) x.2).symm

/-- The morphism of Mayer–Vietoris short exact sequences induced by a smooth map `f : M' → M`
with `f(U') ⊆ U` and `f(V') ⊆ V`. -/
def mvShortComplexMap : mvShortComplex I U V ⟶ mvShortComplex I' U' V' where
  τ₁ := pullbackCochainMap f hf
  τ₂ := mvMiddleMap I I' U V U' V' hf hU hV
  τ₃ := pullbackCochainMap (restrictMap f (mapsTo_inf_of_mapsTo U V U' V' hU hV))
    (contMDiff_restrictMap I I' hf (mapsTo_inf_of_mapsTo U V U' V' hU hV))
  comm₁₂ := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro η
    exact Prod.ext (pullback_subtype_val_pullback I I' hf hU η)
      (pullback_subtype_val_pullback I I' hf hV η)
  comm₂₃ := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change restrictIncl I' (inf_le_left : U' ⊓ V' ≤ U') n
          (pullback (restrictMap f hU) (contMDiff_restrictMap I I' hf hU) x.1) -
        restrictIncl I' (inf_le_right : U' ⊓ V' ≤ V') n
          (pullback (restrictMap f hV) (contMDiff_restrictMap I I' hf hV) x.2) =
      pullbackLinearMap (restrictMap f (mapsTo_inf_of_mapsTo U V U' V' hU hV))
        (contMDiff_restrictMap I I' hf (mapsTo_inf_of_mapsTo U V U' V' hU hV)) n
        (restrictIncl I (inf_le_left : U ⊓ V ≤ U) n x.1 -
          restrictIncl I (inf_le_right : U ⊓ V ≤ V) n x.2)
    rw [map_sub]
    exact congrArg₂ (· - ·)
      (pullback_inclusion_pullback_restrictMap I I' hf hU _ inf_le_left inf_le_left x.1)
      (pullback_inclusion_pullback_restrictMap I I' hf hV _ inf_le_right inf_le_right x.2)

theorem mvRestrictHom_naturality :
    pullbackCochainMap f hf ≫ mvRestrictHom I' U' V' =
      mvRestrictHom I U V ≫ mvMiddleMap I I' U V U' V' hf hU hV :=
  (mvShortComplexMap I I' U V U' V' hf hU hV).comm₁₂

theorem mvDifferenceHom_naturality :
    mvMiddleMap I I' U V U' V' hf hU hV ≫ mvDifferenceHom I' U' V' =
      mvDifferenceHom I U V ≫ pullbackCochainMap
        (restrictMap f (mapsTo_inf_of_mapsTo U V U' V' hU hV))
        (contMDiff_restrictMap I I' hf (mapsTo_inf_of_mapsTo U V U' V' hU hV)) :=
  (mvShortComplexMap I I' U V U' V' hf hU hV).comm₂₃

/-- Naturality of the restriction `H(M) → H(U) × H(V)` under `f`. -/
theorem mvRestrictCoh_naturality (n : ℕ) (c : deRhamCohomology (IM := I) (M := M) n) :
    mvRestrictCoh I' U' V' n ((pullbackCohomologyMap f hf n).hom c) =
      ((pullbackCohomologyMap (restrictMap f hU) (contMDiff_restrictMap I I' hf hU) n).hom
          (mvRestrictCoh I U V n c).1,
        (pullbackCohomologyMap (restrictMap f hV) (contMDiff_restrictMap I I' hf hV) n).hom
          (mvRestrictCoh I U V n c).2) := by
  refine Prod.ext ?_ ?_
  · exact (congrArg (fun φ => φ.hom c) (pullbackCohomologyMap_comp (Subtype.val : U' → M')
      contMDiff_subtype_val f hf n)).symm.trans (congrArg (fun φ => φ.hom c)
        (pullbackCohomologyMap_comp (restrictMap f hU) (contMDiff_restrictMap I I' hf hU)
          (Subtype.val : U → M) contMDiff_subtype_val n))
  · exact (congrArg (fun φ => φ.hom c) (pullbackCohomologyMap_comp (Subtype.val : V' → M')
      contMDiff_subtype_val f hf n)).symm.trans (congrArg (fun φ => φ.hom c)
        (pullbackCohomologyMap_comp (restrictMap f hV) (contMDiff_restrictMap I I' hf hV)
          (Subtype.val : V → M) contMDiff_subtype_val n))

theorem pullbackCohomologyMap_inclusion_restrictMap {W Z : Opens M} {W' Z' : Opens M'}
    (hW : ∀ x ∈ W', f x ∈ W) (hZ : ∀ x ∈ Z', f x ∈ Z) (hZW : Z ≤ W) (hZW' : Z' ≤ W') (n : ℕ)
    (a : deRhamCohomology (IM := I) (M := W) n) :
    (pullbackCohomologyMap (Opens.inclusion hZW') (contMDiff_inclusion hZW') n).hom
        ((pullbackCohomologyMap (restrictMap f hW) (contMDiff_restrictMap I I' hf hW) n).hom a) =
      (pullbackCohomologyMap (restrictMap f hZ) (contMDiff_restrictMap I I' hf hZ) n).hom
        ((pullbackCohomologyMap (Opens.inclusion hZW) (contMDiff_inclusion hZW) n).hom a) :=
  (congrArg (fun φ => φ.hom a) (pullbackCohomologyMap_comp (Opens.inclusion hZW')
    (contMDiff_inclusion hZW') (restrictMap f hW) (contMDiff_restrictMap I I' hf hW) n)).symm.trans
    (congrArg (fun φ => φ.hom a) (pullbackCohomologyMap_comp (restrictMap f hZ)
      (contMDiff_restrictMap I I' hf hZ) (Opens.inclusion hZW) (contMDiff_inclusion hZW) n))

/-- Naturality of the difference map `H(U) × H(V) → H(U ⊓ V)` under `f`. -/
theorem mvDifferenceCoh_naturality (n : ℕ) (a : deRhamCohomology (IM := I) (M := U) n)
    (b : deRhamCohomology (IM := I) (M := V) n) :
    mvDifferenceCoh I' U' V' n
        ((pullbackCohomologyMap (restrictMap f hU) (contMDiff_restrictMap I I' hf hU) n).hom a,
          (pullbackCohomologyMap (restrictMap f hV) (contMDiff_restrictMap I I' hf hV) n).hom b) =
      (pullbackCohomologyMap (restrictMap f (mapsTo_inf_of_mapsTo U V U' V' hU hV))
          (contMDiff_restrictMap I I' hf (mapsTo_inf_of_mapsTo U V U' V' hU hV)) n).hom
        (mvDifferenceCoh I U V n (a, b)) := by
  change (pullbackCohomologyMap (Opens.inclusion (inf_le_left : U' ⊓ V' ≤ U'))
        (contMDiff_inclusion _) n).hom
        ((pullbackCohomologyMap (restrictMap f hU) (contMDiff_restrictMap I I' hf hU) n).hom a) +
      -(pullbackCohomologyMap (Opens.inclusion (inf_le_right : U' ⊓ V' ≤ V'))
        (contMDiff_inclusion _) n).hom
        ((pullbackCohomologyMap (restrictMap f hV) (contMDiff_restrictMap I I' hf hV) n).hom b) =
    (pullbackCohomologyMap (restrictMap f (mapsTo_inf_of_mapsTo U V U' V' hU hV))
        (contMDiff_restrictMap I I' hf (mapsTo_inf_of_mapsTo U V U' V' hU hV)) n).hom
      ((pullbackCohomologyMap (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
        (contMDiff_inclusion _) n).hom a +
        -(pullbackCohomologyMap (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
          (contMDiff_inclusion _) n).hom b)
  rw [map_add, map_neg, pullbackCohomologyMap_inclusion_restrictMap I I' hf hU _ inf_le_left
    inf_le_left, pullbackCohomologyMap_inclusion_restrictMap I I' hf hV _ inf_le_right
    inf_le_right]

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ E'] [T2Space M'] [SigmaCompactSpace M']

/-- Naturality of the Mayer–Vietoris connecting map under a smooth map `f : M' → M` sending the
cover `U', V'` of `M'` into the cover `U, V` of `M`. -/
theorem mvConnecting_naturality (hUV : U ⊔ V = ⊤) (hUV' : U' ⊔ V' = ⊤) (n : ℕ) :
    mvConnecting I U V hUV n ≫ pullbackCohomologyMap f hf (n + 1) =
      pullbackCohomologyMap (restrictMap f (mapsTo_inf_of_mapsTo U V U' V' hU hV))
          (contMDiff_restrictMap I I' hf (mapsTo_inf_of_mapsTo U V U' V' hU hV)) n ≫
        mvConnecting I' U' V' hUV' n :=
  HomologicalComplex.HomologySequence.δ_naturality (mvShortComplexMap I I' U V U' V' hf hU hV)
    (mvShortComplex_shortExact I U V hUV) (mvShortComplex_shortExact I' U' V' hUV') n (n + 1) rfl

end Naturality

/-! ### Mayer–Vietoris for two arbitrary open subsets -/

section GeneralOpens

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

include I in
omit [IsManifold I ∞ M] in
/-- Open submanifolds of a σ-compact finite-dimensional manifold are σ-compact. -/
theorem sigmaCompactSpace_opens [FiniteDimensional ℝ E] [SigmaCompactSpace M]
    (W : Opens M) : SigmaCompactSpace W := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  infer_instance

/-- An open subset `Z` of `M`, seen as an open subset of the open submanifold `W`. -/
def opensIn (W Z : Opens M) : Opens W :=
  ⟨Subtype.val ⁻¹' (Z : Set M), Z.isOpen.preimage continuous_subtype_val⟩

theorem opensIn_sup_eq_top (U V : Opens M) : opensIn (U ⊔ V) U ⊔ opensIn (U ⊔ V) V = ⊤ :=
  eq_top_iff.mpr fun p _ => Opens.mem_sup.mpr (Opens.mem_sup.mp p.2)

/-- The identification `Z' → Z` of an open subset `Z'` of `W` with the corresponding open
subset `Z` of `M`. -/
def opensInMap {W Z : Opens M} {Z' : Opens W} (hZ : ∀ p : W, p ∈ Z' ↔ (p : M) ∈ Z) : Z' → Z :=
  restrictMap (Subtype.val : W → M) (fun p hp => (hZ p).mp hp)

/-- The inverse identification `Z → Z'`. -/
def opensInInv {W Z : Opens M} {Z' : Opens W} (hZW : Z ≤ W)
    (hZ : ∀ p : W, p ∈ Z' ↔ (p : M) ∈ Z) : Z → Z' :=
  fun q => ⟨Opens.inclusion hZW q, (hZ _).mpr q.2⟩

omit [IsManifold I ∞ M] in
theorem contMDiff_opensInMap {W Z : Opens M} {Z' : Opens W}
    (hZ : ∀ p : W, p ∈ Z' ↔ (p : M) ∈ Z) : ContMDiff I I ∞ (opensInMap hZ) :=
  contMDiff_restrictMap I I contMDiff_subtype_val _

omit [IsManifold I ∞ M] in
theorem contMDiff_opensInInv {W Z : Opens M} {Z' : Opens W} (hZW : Z ≤ W)
    (hZ : ∀ p : W, p ∈ Z' ↔ (p : M) ∈ Z) : ContMDiff I I ∞ (opensInInv hZW hZ) :=
  (ContMDiff.subtypeVal_comp_iff Z' (opensInInv hZW hZ)).mp (contMDiff_inclusion hZW)

variable [BoundarylessManifold I M]

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
theorem pullbackCohomologyMap_eq_id {N : Type w} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [BoundarylessManifold I N] {φ : N → N} (hφ : ContMDiff I I ∞ φ)
    (h : ∀ x, φ x = x) (n : ℕ) : pullbackCohomologyMap φ hφ n = 𝟙 _ := by
  obtain rfl : φ = id := funext h
  exact pullbackCohomologyMap_id n

/-- The identification of de Rham cohomology of `Z' ⊆ W` with that of `Z ⊆ M`. -/
def opensInCohomologyEquiv {W Z : Opens M} {Z' : Opens W} (hZW : Z ≤ W)
    (hZ : ∀ p : W, p ∈ Z' ↔ (p : M) ∈ Z) (n : ℕ) :
    deRhamCohomology (IM := I) (M := Z') n ≃ₗ[ℝ] deRhamCohomology (IM := I) (M := Z) n where
  toFun := (pullbackCohomologyMap (opensInInv hZW hZ) (contMDiff_opensInInv I hZW hZ) n).hom
  invFun := (pullbackCohomologyMap (opensInMap hZ) (contMDiff_opensInMap I hZ) n).hom
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv a := by
    have h := (pullbackCohomologyMap_comp (opensInMap hZ) (contMDiff_opensInMap I hZ)
      (opensInInv hZW hZ) (contMDiff_opensInInv I hZW hZ) n).symm.trans
      (pullbackCohomologyMap_eq_id I (φ := opensInInv hZW hZ ∘ opensInMap hZ)
        ((contMDiff_opensInInv I hZW hZ).comp (contMDiff_opensInMap I hZ)) (fun _ => rfl) n)
    exact congrArg (fun φ => φ.hom a) h
  right_inv b := by
    have h := (pullbackCohomologyMap_comp (opensInInv hZW hZ) (contMDiff_opensInInv I hZW hZ)
      (opensInMap hZ) (contMDiff_opensInMap I hZ) n).symm.trans
      (pullbackCohomologyMap_eq_id I (φ := opensInMap hZ ∘ opensInInv hZW hZ)
        ((contMDiff_opensInMap I hZ).comp (contMDiff_opensInInv I hZW hZ)) (fun _ => rfl) n)
    exact congrArg (fun φ => φ.hom b) h

theorem opensInCohomologyEquiv_apply {W Z : Opens M} {Z' : Opens W} (hZW : Z ≤ W)
    (hZ : ∀ p : W, p ∈ Z' ↔ (p : M) ∈ Z) (n : ℕ)
    (a : deRhamCohomology (IM := I) (M := Z') n) :
    opensInCohomologyEquiv I hZW hZ n a =
      (pullbackCohomologyMap (opensInInv hZW hZ) (contMDiff_opensInInv I hZW hZ) n).hom a := rfl

variable (U V : Opens M)

theorem mem_opensIn_inf_iff (p : (U ⊔ V : Opens M)) :
    p ∈ opensIn (U ⊔ V) U ⊓ opensIn (U ⊔ V) V ↔ (p : M) ∈ U ⊓ V :=
  Opens.mem_inf.trans Opens.mem_inf.symm

/-- `H(U') ≃ H(U)` for the copy `U'` of `U` inside `U ⊔ V`. -/
def mvGenEquivLeft (n : ℕ) :
    deRhamCohomology (IM := I) (M := opensIn (U ⊔ V) U) n ≃ₗ[ℝ]
      deRhamCohomology (IM := I) (M := U) n :=
  opensInCohomologyEquiv I (le_sup_left : U ≤ U ⊔ V) (fun _ => Iff.rfl) n

/-- `H(V') ≃ H(V)` for the copy `V'` of `V` inside `U ⊔ V`. -/
def mvGenEquivRight (n : ℕ) :
    deRhamCohomology (IM := I) (M := opensIn (U ⊔ V) V) n ≃ₗ[ℝ]
      deRhamCohomology (IM := I) (M := V) n :=
  opensInCohomologyEquiv I (le_sup_right : V ≤ U ⊔ V) (fun _ => Iff.rfl) n

/-- `H(U' ⊓ V') ≃ H(U ⊓ V)`. -/
def mvGenEquivInter (n : ℕ) :
    deRhamCohomology (IM := I) (M := (opensIn (U ⊔ V) U ⊓ opensIn (U ⊔ V) V : Opens (U ⊔ V : Opens M))) n ≃ₗ[ℝ]
      deRhamCohomology (IM := I) (M := (U ⊓ V : Opens M)) n :=
  opensInCohomologyEquiv I (inf_le_left.trans le_sup_left : U ⊓ V ≤ U ⊔ V)
    (mem_opensIn_inf_iff U V) n

/-- Restriction `H(U ⊔ V) → H(U) × H(V)`. -/
def mvGenRestrictCoh (n : ℕ) :
    deRhamCohomology (IM := I) (M := (U ⊔ V : Opens M)) n →ₗ[ℝ]
      deRhamCohomology (IM := I) (M := U) n × deRhamCohomology (IM := I) (M := V) n :=
  (pullbackCohomologyMap (Opens.inclusion (le_sup_left : U ≤ U ⊔ V))
      (contMDiff_inclusion _) n).hom.prod
    (pullbackCohomologyMap (Opens.inclusion (le_sup_right : V ≤ U ⊔ V))
      (contMDiff_inclusion _) n).hom

theorem mvGenRestrictCoh_apply (n : ℕ)
    (c : deRhamCohomology (IM := I) (M := (U ⊔ V : Opens M)) n) :
    mvGenRestrictCoh I U V n c =
      (mvGenEquivLeft I U V n
          (mvRestrictCoh I (opensIn (U ⊔ V) U) (opensIn (U ⊔ V) V) n c).1,
        mvGenEquivRight I U V n
          (mvRestrictCoh I (opensIn (U ⊔ V) U) (opensIn (U ⊔ V) V) n c).2) := by
  refine Prod.ext ?_ ?_
  · exact congrArg (fun φ => φ.hom c) (pullbackCohomologyMap_comp
      (opensInInv (le_sup_left : U ≤ U ⊔ V) (fun _ => Iff.rfl))
      (contMDiff_opensInInv I (le_sup_left : U ≤ U ⊔ V) (fun _ => Iff.rfl))
      (Subtype.val : opensIn (U ⊔ V) U → (U ⊔ V : Opens M)) contMDiff_subtype_val n)
  · exact congrArg (fun φ => φ.hom c) (pullbackCohomologyMap_comp
      (opensInInv (le_sup_right : V ≤ U ⊔ V) (fun _ => Iff.rfl))
      (contMDiff_opensInInv I (le_sup_right : V ≤ U ⊔ V) (fun _ => Iff.rfl))
      (Subtype.val : opensIn (U ⊔ V) V → (U ⊔ V : Opens M)) contMDiff_subtype_val n)

theorem mvDifferenceCoh_mvGenEquiv (n : ℕ)
    (a : deRhamCohomology (IM := I) (M := opensIn (U ⊔ V) U) n)
    (b : deRhamCohomology (IM := I) (M := opensIn (U ⊔ V) V) n) :
    mvDifferenceCoh I U V n (mvGenEquivLeft I U V n a, mvGenEquivRight I U V n b) =
      mvGenEquivInter I U V n
        (mvDifferenceCoh I (opensIn (U ⊔ V) U) (opensIn (U ⊔ V) V) n (a, b)) := by
  have hA : (pullbackCohomologyMap (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
        (contMDiff_inclusion _) n).hom (mvGenEquivLeft I U V n a) =
      mvGenEquivInter I U V n ((pullbackCohomologyMap (Opens.inclusion
        (inf_le_left : opensIn (U ⊔ V) U ⊓ opensIn (U ⊔ V) V ≤ opensIn (U ⊔ V) U))
        (contMDiff_inclusion _) n).hom a) :=
    (congrArg (fun φ => φ.hom a) (pullbackCohomologyMap_comp
      (Opens.inclusion (inf_le_left : U ⊓ V ≤ U)) (contMDiff_inclusion _)
      (opensInInv (le_sup_left : U ≤ U ⊔ V) (fun _ => Iff.rfl))
      (contMDiff_opensInInv I (le_sup_left : U ≤ U ⊔ V) (fun _ => Iff.rfl)) n)).symm.trans
    (congrArg (fun φ => φ.hom a) (pullbackCohomologyMap_comp
      (opensInInv (inf_le_left.trans le_sup_left : U ⊓ V ≤ U ⊔ V) (mem_opensIn_inf_iff U V))
      (contMDiff_opensInInv I (inf_le_left.trans le_sup_left : U ⊓ V ≤ U ⊔ V)
        (mem_opensIn_inf_iff U V))
      (Opens.inclusion
        (inf_le_left : opensIn (U ⊔ V) U ⊓ opensIn (U ⊔ V) V ≤ opensIn (U ⊔ V) U))
      (contMDiff_inclusion _) n))
  have hB : (pullbackCohomologyMap (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
        (contMDiff_inclusion _) n).hom (mvGenEquivRight I U V n b) =
      mvGenEquivInter I U V n ((pullbackCohomologyMap (Opens.inclusion
        (inf_le_right : opensIn (U ⊔ V) U ⊓ opensIn (U ⊔ V) V ≤ opensIn (U ⊔ V) V))
        (contMDiff_inclusion _) n).hom b) :=
    (congrArg (fun φ => φ.hom b) (pullbackCohomologyMap_comp
      (Opens.inclusion (inf_le_right : U ⊓ V ≤ V)) (contMDiff_inclusion _)
      (opensInInv (le_sup_right : V ≤ U ⊔ V) (fun _ => Iff.rfl))
      (contMDiff_opensInInv I (le_sup_right : V ≤ U ⊔ V) (fun _ => Iff.rfl)) n)).symm.trans
    (congrArg (fun φ => φ.hom b) (pullbackCohomologyMap_comp
      (opensInInv (inf_le_left.trans le_sup_left : U ⊓ V ≤ U ⊔ V) (mem_opensIn_inf_iff U V))
      (contMDiff_opensInInv I (inf_le_left.trans le_sup_left : U ⊓ V ≤ U ⊔ V)
        (mem_opensIn_inf_iff U V))
      (Opens.inclusion
        (inf_le_right : opensIn (U ⊔ V) U ⊓ opensIn (U ⊔ V) V ≤ opensIn (U ⊔ V) V))
      (contMDiff_inclusion _) n))
  change (pullbackCohomologyMap (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
        (contMDiff_inclusion _) n).hom (mvGenEquivLeft I U V n a) +
      -(pullbackCohomologyMap (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
        (contMDiff_inclusion _) n).hom (mvGenEquivRight I U V n b) =
    mvGenEquivInter I U V n ((pullbackCohomologyMap (Opens.inclusion
        (inf_le_left : opensIn (U ⊔ V) U ⊓ opensIn (U ⊔ V) V ≤ opensIn (U ⊔ V) U))
        (contMDiff_inclusion _) n).hom a +
      -(pullbackCohomologyMap (Opens.inclusion
        (inf_le_right : opensIn (U ⊔ V) U ⊓ opensIn (U ⊔ V) V ≤ opensIn (U ⊔ V) V))
        (contMDiff_inclusion _) n).hom b)
  rw [map_add, map_neg, hA, hB]

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- The Mayer–Vietoris connecting map `H^n(U ⊓ V) → H^{n+1}(U ⊔ V)` for arbitrary open `U, V`. -/
def mvGenConnecting (n : ℕ) :
    deRhamCohomology (IM := I) (M := (U ⊓ V : Opens M)) n →ₗ[ℝ]
      deRhamCohomology (IM := I) (M := (U ⊔ V : Opens M)) (n + 1) :=
  haveI := sigmaCompactSpace_opens I (U ⊔ V)
  (mvConnecting I (opensIn (U ⊔ V) U) (opensIn (U ⊔ V) V) (opensIn_sup_eq_top U V) n).hom ∘ₗ
    (mvGenEquivInter I U V n).symm.toLinearMap

/-- Mayer–Vietoris for arbitrary open `U, V`: exactness at `H(U) × H(V)`. -/
theorem range_mvGenRestrictCoh_eq_ker (n : ℕ) :
    LinearMap.range (mvGenRestrictCoh I U V n) = LinearMap.ker (mvDifferenceCoh I U V n) := by
  have := sigmaCompactSpace_opens I (U ⊔ V)
  have hW := range_mvRestrictCoh_eq_ker I (opensIn (U ⊔ V) U) (opensIn (U ⊔ V) V)
    (opensIn_sup_eq_top U V) n
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    have hc : mvRestrictCoh I (opensIn (U ⊔ V) U) (opensIn (U ⊔ V) V) n c ∈
        LinearMap.ker (mvDifferenceCoh I (opensIn (U ⊔ V) U) (opensIn (U ⊔ V) V) n) := by
      rw [← hW]
      exact LinearMap.mem_range_self _ c
    rw [LinearMap.mem_ker, mvGenRestrictCoh_apply, mvDifferenceCoh_mvGenEquiv, Prod.mk.eta,
      LinearMap.mem_ker.mp hc, map_zero]
  · intro hx
    obtain ⟨⟨a, b⟩, rfl⟩ : ∃ y : deRhamCohomology (IM := I) (M := opensIn (U ⊔ V) U) n ×
        deRhamCohomology (IM := I) (M := opensIn (U ⊔ V) V) n,
        (mvGenEquivLeft I U V n y.1, mvGenEquivRight I U V n y.2) = x :=
      ⟨((mvGenEquivLeft I U V n).symm x.1, (mvGenEquivRight I U V n).symm x.2), by simp⟩
    rw [LinearMap.mem_ker, mvDifferenceCoh_mvGenEquiv, LinearEquiv.map_eq_zero_iff,
      ← LinearMap.mem_ker, ← hW] at hx
    obtain ⟨c, hc⟩ := hx
    exact ⟨c, by rw [mvGenRestrictCoh_apply, hc]⟩

/-- Mayer–Vietoris for arbitrary open `U, V`: exactness at `H^n(U ⊓ V)`. -/
theorem range_mvDifferenceCoh_eq_ker_mvGenConnecting (n : ℕ) :
    LinearMap.range (mvDifferenceCoh I U V n) = LinearMap.ker (mvGenConnecting I U V n) := by
  have := sigmaCompactSpace_opens I (U ⊔ V)
  have hW := range_mvDifferenceCoh_eq_ker I (opensIn (U ⊔ V) U) (opensIn (U ⊔ V) V)
    (opensIn_sup_eq_top U V) n
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨⟨a, b⟩, rfl⟩ : ∃ y : deRhamCohomology (IM := I) (M := opensIn (U ⊔ V) U) n ×
        deRhamCohomology (IM := I) (M := opensIn (U ⊔ V) V) n,
        (mvGenEquivLeft I U V n y.1, mvGenEquivRight I U V n y.2) = x :=
      ⟨((mvGenEquivLeft I U V n).symm x.1, (mvGenEquivRight I U V n).symm x.2), by simp⟩
    rw [mvDifferenceCoh_mvGenEquiv, LinearMap.mem_ker]
    change (mvConnecting I (opensIn (U ⊔ V) U) (opensIn (U ⊔ V) V) (opensIn_sup_eq_top U V)
      n).hom ((mvGenEquivInter I U V n).symm (mvGenEquivInter I U V n
        (mvDifferenceCoh I (opensIn (U ⊔ V) U) (opensIn (U ⊔ V) V) n
          ((a, b).1, (a, b).2)))) = 0
    rw [LinearEquiv.symm_apply_apply, ← LinearMap.mem_ker, ← hW]
    exact LinearMap.mem_range_self _ _
  · intro hz
    rw [LinearMap.mem_ker] at hz
    change (mvConnecting I (opensIn (U ⊔ V) U) (opensIn (U ⊔ V) V) (opensIn_sup_eq_top U V)
      n).hom ((mvGenEquivInter I U V n).symm z) = 0 at hz
    rw [← LinearMap.mem_ker, ← hW] at hz
    obtain ⟨y, hy⟩ := hz
    refine ⟨(mvGenEquivLeft I U V n y.1, mvGenEquivRight I U V n y.2), ?_⟩
    rw [mvDifferenceCoh_mvGenEquiv, Prod.mk.eta, hy, LinearEquiv.apply_symm_apply]

/-- Mayer–Vietoris for arbitrary open `U, V`: exactness at `H^{n+1}(U ⊔ V)`. -/
theorem range_mvGenConnecting_eq_ker (n : ℕ) :
    LinearMap.range (mvGenConnecting I U V n) =
      LinearMap.ker (mvGenRestrictCoh I U V (n + 1)) := by
  have := sigmaCompactSpace_opens I (U ⊔ V)
  have hW := range_mvConnecting_eq_ker I (opensIn (U ⊔ V) U) (opensIn (U ⊔ V) V)
    (opensIn_sup_eq_top U V) n
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    have h : (mvConnecting I (opensIn (U ⊔ V) U) (opensIn (U ⊔ V) V) (opensIn_sup_eq_top U V)
        n).hom ((mvGenEquivInter I U V n).symm z) ∈
        LinearMap.ker (mvRestrictCoh I (opensIn (U ⊔ V) U) (opensIn (U ⊔ V) V) (n + 1)) := by
      rw [← hW]
      exact LinearMap.mem_range_self _ _
    rw [LinearMap.mem_ker] at h ⊢
    change mvGenRestrictCoh I U V (n + 1) ((mvConnecting I (opensIn (U ⊔ V) U)
      (opensIn (U ⊔ V) V) (opensIn_sup_eq_top U V) n).hom ((mvGenEquivInter I U V n).symm z)) = 0
    rw [mvGenRestrictCoh_apply, h]
    simp
  · intro hw
    rw [LinearMap.mem_ker, mvGenRestrictCoh_apply] at hw
    have h0 : mvRestrictCoh I (opensIn (U ⊔ V) U) (opensIn (U ⊔ V) V) (n + 1) w = 0 :=
      Prod.ext ((mvGenEquivLeft I U V (n + 1)).map_eq_zero_iff.mp (congrArg Prod.fst hw))
        ((mvGenEquivRight I U V (n + 1)).map_eq_zero_iff.mp (congrArg Prod.snd hw))
    rw [← LinearMap.mem_ker, ← hW] at h0
    obtain ⟨z', hz'⟩ := h0
    refine ⟨mvGenEquivInter I U V n z', ?_⟩
    change (mvConnecting I (opensIn (U ⊔ V) U) (opensIn (U ⊔ V) V) (opensIn_sup_eq_top U V)
      n).hom ((mvGenEquivInter I U V n).symm (mvGenEquivInter I U V n z')) = w
    rw [LinearEquiv.symm_apply_apply, hz']

end GeneralOpens

end IndexTheory.DeRham
