import IndexTheory.SpinCIndex.Applications.IntegralSmoothCochainMap
import IndexTheory.SpinCIndex.Applications.RelativeSmoothIntegration
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-! Canonical coefficient change from original integral absolute and relative
cohomology into the existing smooth real cohomology. The maps come from
literal cochain maps, retain cocycle representatives, and commute with the
actual relative-to-absolute inclusion. Restriction of scalars is only a
categorical presentation change, with its representative formula proved. -/

noncomputable section
open CategoryTheory DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralSmoothCohomologyMap
open IntegralSmoothCochainMap
universe u

/-- Restrict the scalar field of the same real cochain complex to the integers. -/
abbrev restrictCochainScalars :
    CochainComplex (ModuleCat.{u} ℝ) ℕ ⥤ CochainComplex (ModuleCat.{u} ℤ) ℕ :=
  (ModuleCat.restrictScalars (Int.castRingHom ℝ)).mapHomologicalComplex (ComplexShape.up ℕ)

/-- The canonical homology comparison for restriction of scalars. -/
def restrictCohomologyIso (C : CochainComplex (ModuleCat.{u} ℝ) ℕ) (k : ℕ) :
    (restrictCochainScalars.obj C).homology k ≅
      (ModuleCat.restrictScalars (Int.castRingHom ℝ)).obj (C.homology k) :=
  (C.sc k).mapHomologyIso (ModuleCat.restrictScalars (Int.castRingHom ℝ))

private theorem restrictCohomologyIso_class (C : CochainComplex (ModuleCat.{u} ℝ) ℕ) (n : ℕ)
    (a : LinearMap.ker ((restrictCochainScalars.obj C).sc n).g.hom)
    (b : LinearMap.ker (C.sc n).g.hom) (hab : a.val = b.val) :
    (restrictCohomologyIso C n).hom
      (moduleHomologyClass ((restrictCochainScalars.obj C).sc n) a) =
        moduleHomologyClass (C.sc n) b := by
  let S := C.sc n
  let F := ModuleCat.restrictScalars (Int.castRingHom ℝ)
  let h := S.moduleCatLeftHomologyData.map F
  have hc : h.cyclesIso.hom
      (((restrictCochainScalars.obj C).sc n).moduleCatCyclesIso.inv a) =
      b := by
    apply (ModuleCat.mono_iff_injective h.i).mp inferInstance
    have hi := congrArg (fun f => f
      (((restrictCochainScalars.obj C).sc n).moduleCatCyclesIso.inv a))
      h.cyclesIso_hom_comp_i
    have ha := congrArg (fun f => f a)
      ((restrictCochainScalars.obj C).sc n).moduleCatCyclesIso_inv_iCycles
    exact hi.trans (ha.trans hab)
  have hp := congrArg (fun f => f
    (((restrictCochainScalars.obj C).sc n).moduleCatCyclesIso.inv a))
    h.homologyπ_comp_homologyIso_hom
  change h.homologyIso.hom (moduleHomologyClass ((restrictCochainScalars.obj C).sc n) a) =
    h.π (h.cyclesIso.hom (((restrictCochainScalars.obj C).sc n).moduleCatCyclesIso.inv a)) at hp
  change (S.mapHomologyIso F).hom
    (moduleHomologyClass ((restrictCochainScalars.obj C).sc n) a) = _
  rw [S.moduleCatLeftHomologyData.mapHomologyIso_eq F]
  change S.moduleCatHomologyIso.inv
    (h.homologyIso.hom (moduleHomologyClass ((restrictCochainScalars.obj C).sc n) a)) = _
  erw [hp, hc]
  exact (congrArg (fun f => f b) S.moduleCatCyclesIso_inv_π).symm

/-- Restriction of scalars preserves the actual maps induced on cohomology. -/
theorem restrictCohomologyIso_natural {C D : CochainComplex (ModuleCat.{u} ℝ) ℕ}
    (f : C ⟶ D) (k : ℕ) :
    HomologicalComplex.homologyMap (restrictCochainScalars.map f) k ≫
      (restrictCohomologyIso D k).hom =
        (restrictCohomologyIso C k).hom ≫
          (ModuleCat.restrictScalars (Int.castRingHom ℝ)).map
            (HomologicalComplex.homologyMap f k) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ k).map f)
    (ModuleCat.restrictScalars (Int.castRingHom ℝ))

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- The original absolute integral cochain complex maps to the same smooth real one. -/
def absoluteHom :
    integralSingularCochains M ⟶ restrictCochainScalars.obj (smoothCochainComplex I M) :=
  CochainComplex.ofHom (fun k => ModuleCat.semilinearMapAddEquiv (Int.castRingHom ℝ)
    ((integralSingularCochains M).X k) ((smoothCochainComplex I M).X k)
    { toFun := cochainMap I k
      map_add' := map_add _
      map_smul' := by
        intro r φ
        exact map_intCast_smul (cochainMap I k) ℤ ℝ r φ }) (fun k => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    change (smoothCochainComplex I M).d k (k + 1) (cochainMap I k φ) =
      cochainMap I (k + 1) (integralSingularCoboundary M k (k + 1) φ)
    rw [smoothCochainComplex_d]
    exact (cochainMap_coboundary I k φ).symm)

/-- The actual relative integral complex maps to the EXISTING relative smooth complex. -/
def relativeHom (A : Set M) :
    integralRelativeCochains A ⟶ restrictCochainScalars.obj (relCochainComplex I M A) :=
  CochainComplex.ofHom (fun k => ModuleCat.semilinearMapAddEquiv (Int.castRingHom ℝ)
    ((integralRelativeCochains A).X k) ((relCochainComplex I M A).X k)
    { toFun := relativeCochainMap I A k
      map_add' := map_add _
      map_smul' := by
        intro r φ
        exact map_intCast_smul (relativeCochainMap I A k) ℤ ℝ r φ }) (fun k => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    change (relCochainComplex I M A).d k (k + 1) (relativeCochainMap I A k φ) =
      relativeCochainMap I A (k + 1) ((integralRelativeCochains A).d k (k + 1) φ)
    rw [relCochainComplex_d]
    exact (relativeCochainMap_coboundary I A k φ).symm)

/-- At the literal complex level, coefficient change commutes with relative-to-absolute inclusion. -/
theorem relativeHom_inclusion (A : Set M) :
    relativeHom I A ≫ restrictCochainScalars.map
      (RelativeSmoothIntegration.relativeInclusion (I := I) A) =
      integralRelativeCochainInclusion A ≫ absoluteHom I := by
  ext k φ
  rfl

/-- The canonical coefficient map on original absolute integral cohomology. -/
def absoluteMap (k : ℕ) :
    integralSingularCohomology k M →ₗ[ℤ] smoothSingularCohomology I M k where
  toFun a := (restrictCohomologyIso (smoothCochainComplex I M) k).hom
    (HomologicalComplex.homologyMap (absoluteHom I) k a)
  map_add' a b := map_add (HomologicalComplex.homologyMap (absoluteHom I) k ≫
    (restrictCohomologyIso (smoothCochainComplex I M) k).hom).hom a b
  map_smul' n a := ((HomologicalComplex.homologyMap (absoluteHom I) k ≫
      (restrictCohomologyIso (smoothCochainComplex I M) k).hom).hom.map_smul' n a).trans
        (int_smul_eq_zsmul ((ModuleCat.restrictScalars (Int.castRingHom ℝ)).obj
          ((smoothCochainComplex I M).homology k)).isModule n _)

/-- The canonical coefficient map on original relative integral cohomology. -/
def relativeMap (A : Set M) (k : ℕ) :
    integralRelativeCohomology k A →ₗ[ℤ] relCohomology I M A k where
  toFun a := (restrictCohomologyIso (relCochainComplex I M A) k).hom
    (HomologicalComplex.homologyMap (relativeHom I A) k a)
  map_add' a b := map_add (HomologicalComplex.homologyMap (relativeHom I A) k ≫
    (restrictCohomologyIso (relCochainComplex I M A) k).hom).hom a b
  map_smul' n a := ((HomologicalComplex.homologyMap (relativeHom I A) k ≫
      (restrictCohomologyIso (relCochainComplex I M A) k).hom).hom.map_smul' n a).trans
        (int_smul_eq_zsmul ((ModuleCat.restrictScalars (Int.castRingHom ℝ)).obj
          ((relCochainComplex I M A).homology k)).isModule n _)

/-- The canonical coefficient map commutes with the actual relative-to-absolute map. -/
theorem relativeMap_absolute (A : Set M) (k : ℕ)
    (a : integralRelativeCohomology k A) :
    RelativeSmoothIntegration.relativeToAbsolute A k (relativeMap I A k a) =
      absoluteMap I k (integralRelativeToAbsoluteCohomology k A a) := by
  have h := congrArg (fun f => HomologicalComplex.homologyMap f k)
    (relativeHom_inclusion I A)
  simp only [HomologicalComplex.homologyMap_comp] at h
  have hn := restrictCohomologyIso_natural
    (RelativeSmoothIntegration.relativeInclusion (I := I) A) k
  have he : HomologicalComplex.homologyMap (relativeHom I A) k ≫
      (restrictCohomologyIso (relCochainComplex I M A) k).hom ≫
      (ModuleCat.restrictScalars (Int.castRingHom ℝ)).map
        (HomologicalComplex.homologyMap (RelativeSmoothIntegration.relativeInclusion (I := I) A) k) =
    HomologicalComplex.homologyMap (integralRelativeCochainInclusion A) k ≫
      HomologicalComplex.homologyMap (absoluteHom I) k ≫
        (restrictCohomologyIso (smoothCochainComplex I M) k).hom := by
    rw [← hn, ← Category.assoc, h, Category.assoc]
  exact congrArg (fun f => f a) he

private theorem absoluteCocycleClass_homologyι (k : ℕ)
    (α : (smoothCoboundary (I := I) (M := M) k).ker) :
    (smoothCochainComplex I M).homologyι k (smoothCocycleClass k α) =
      (smoothCochainComplex I M).pOpcycles k α.val := by
  let C := smoothCochainComplex I M
  let incl : ModuleCat.of ℝ (smoothCoboundary (I := I) (M := M) k).ker ⟶ C.X k :=
    ModuleCat.ofHom (smoothCoboundary k).ker.subtype
  have hi : incl ≫ C.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    change C.d k (k + 1) β.val = 0
    rw [smoothCochainComplex_d]
    exact β.property
  have h : (C.liftCycles incl (k + 1) (by simp) hi) ≫
      C.homologyπ k ≫ C.homologyι k = incl ≫ C.pOpcycles k := by
    rw [HomologicalComplex.homology_π_ι, ← Category.assoc,
      HomologicalComplex.liftCycles_i]
  exact congrArg (fun f => f α) h

/-- The same original relative integral cocycle becomes its literal smooth real cocycle. -/
def relativeCocycleMap (A : Set M) (k : ℕ)
    (φ : LinearMap.ker ((integralRelativeCochains A).sc k).g.hom) :
    relCocycles I M A k :=
  ⟨relativeCochainMap I A k φ.val, mem_relCocycles.mpr (by
    have h := φ.property
    change (integralRelativeCochains A).d k ((ComplexShape.up ℕ).next k) φ.val = 0 at h
    rw [CochainComplex.next] at h
    exact (relativeCochainMap_coboundary I A k φ.val).symm.trans
      ((congrArg (relativeCochainMap I A (k + 1)) h).trans
        (map_zero (relativeCochainMap I A (k + 1)))))⟩

private theorem moduleClass_homologyι (K : CochainComplex (ModuleCat.{u} ℝ) ℕ)
    (k : ℕ) (φ : LinearMap.ker (K.sc k).g.hom) :
    K.homologyι k (moduleHomologyClass (K.sc k) φ) = K.pOpcycles k φ.val := by
  change (((K.sc k).moduleCatCyclesIso.inv ≫ (K.sc k).homologyπ ≫
    (K.sc k).homologyι) φ) = _
  rw [ShortComplex.homology_π_ι, ← Category.assoc, (K.sc k).moduleCatCyclesIso_inv_iCycles]
  rfl

private theorem moduleClass_eq_relativeClass (A : Set M) (k : ℕ)
    (φ : LinearMap.ker ((relCochainComplex I M A).sc k).g.hom)
    (ψ : relCocycles I M A k) (h : φ.val = ψ.val) :
    moduleHomologyClass ((relCochainComplex I M A).sc k) φ = relCocycleClass A k ψ := by
  apply (ModuleCat.mono_iff_injective ((relCochainComplex I M A).homologyι k)).mp inferInstance
  rw [moduleClass_homologyι]
  exact (congrArg ((relCochainComplex I M A).pOpcycles k) h).trans
    (cocomplexCycleClass_homologyι (relCochainComplex I M A) k ψ).symm

/-- The canonical relative coefficient map retains the actual cocycle representative. -/
theorem relativeMap_class (A : Set M) (k : ℕ)
    (φ : LinearMap.ker ((integralRelativeCochains A).sc k).g.hom) :
    relativeMap I A k (moduleHomologyClass ((integralRelativeCochains A).sc k) φ) =
      relCocycleClass A k (relativeCocycleMap I A k φ) := by
  let ψ := relativeCocycleMap I A k φ
  let b : LinearMap.ker ((relCochainComplex I M A).sc k).g.hom := ⟨ψ.val, by
    change (relCochainComplex I M A).d k ((ComplexShape.up ℕ).next k) ψ.val = 0
    rw [CochainComplex.next, relCochainComplex_d]
    exact mem_relCocycles.mp ψ.property⟩
  change (restrictCohomologyIso (relCochainComplex I M A) k).hom
    (HomologicalComplex.homologyMap (relativeHom I A) k _) = _
  erw [moduleHomologyClass_map
    ((HomologicalComplex.shortComplexFunctor _ _ k).map (relativeHom I A))]
  exact (restrictCohomologyIso_class _ k _ b rfl).trans
    (moduleClass_eq_relativeClass I A k b ψ rfl)

/-- The same original absolute integral cocycle, restricted to smooth simplices and cast to real values. -/
def absoluteCocycleMap (k : ℕ)
    (φ : LinearMap.ker ((integralSingularCochains M).sc k).g.hom) :
    (smoothCoboundary (I := I) (M := M) k).ker :=
  ⟨cochainMap I k φ.val, by
    have h := φ.property
    change integralSingularCoboundary M k ((ComplexShape.up ℕ).next k) φ.val = 0 at h
    rw [CochainComplex.next] at h
    exact (cochainMap_coboundary I k φ.val).symm.trans
      ((congrArg (cochainMap I (k + 1)) h).trans (map_zero (cochainMap I (k + 1))))⟩

/-- The canonical absolute coefficient map retains its actual smooth cocycle representative. -/
theorem absoluteMap_class (k : ℕ)
    (φ : LinearMap.ker ((integralSingularCochains M).sc k).g.hom) :
    absoluteMap I k (moduleHomologyClass ((integralSingularCochains M).sc k) φ) =
      smoothCocycleClass k (absoluteCocycleMap I k φ) := by
  let ψ := absoluteCocycleMap I k φ
  let b : LinearMap.ker ((smoothCochainComplex I M).sc k).g.hom := ⟨ψ.val, by
    change (smoothCochainComplex I M).d k ((ComplexShape.up ℕ).next k) ψ.val = 0
    rw [CochainComplex.next, smoothCochainComplex_d]
    exact ψ.property⟩
  change (restrictCohomologyIso (smoothCochainComplex I M) k).hom
    (HomologicalComplex.homologyMap (absoluteHom I) k _) = _
  erw [moduleHomologyClass_map
    ((HomologicalComplex.shortComplexFunctor _ _ k).map (absoluteHom I))]
  have h := restrictCohomologyIso_class (smoothCochainComplex I M) k _ b rfl
  refine h.trans ?_
  apply (ModuleCat.mono_iff_injective ((smoothCochainComplex I M).homologyι k)).mp inferInstance
  rw [moduleClass_homologyι, absoluteCocycleClass_homologyι]

end IndexTheory.SpinCIndex.IntegralSmoothCohomologyMap
