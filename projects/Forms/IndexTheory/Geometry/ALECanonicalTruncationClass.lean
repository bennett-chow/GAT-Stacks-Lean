import IndexTheory.Topology.OrientedBallInterior
import IndexTheory.DeRham.OrientedBallExistence
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Orientation
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Maps
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.ConnectedComponents
import IndexTheory.Topology.ImageCupPairingSignatureInvariance
import IndexTheory.Geometry.ALECollarShift
import IndexTheory.Geometry.ALESignatureFormulaReduction

/-!
# Naturality of the relative fundamental class and the canonical ALE truncation classes

Real relative classes transport along maps of pairs and are invariant under homotopies through
maps of pairs. An injective map sending boundary to boundary and oriented balls to oriented balls
carries the relative fundamental class to the relative fundamental class; in particular an
orientation-preserving diffeomorphism does. For ALE truncations the canonical class of
`(K_T, ∂K_T)` is carried to that of `(K_{T'}, ∂K_{T'})` by the collar shift, so the ALE signature
formula reduces to the compact APS theorem for the truncations (an explicit hypothesis) with the
canonical classes.
-/
noncomputable section

open CategoryTheory Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.SingularPair

namespace IndexTheory.DeRham

section RealNaturality

variable {T U : Type} [TopologicalSpace T] [TopologicalSpace U]

/-- The image of an integral relative cycle under a map of pairs is a relative cycle. -/
theorem integralRelativeCycle_map (f : C(T, U)) (A : Set T) (B : Set U) (hf : MapsTo f A B)
    (j : ℕ) (c : (integralSingularChains T).X (j + 1))
    (hc : (integralRelativeChainSequence A).g.f (j + 1) c ∈
      LinearMap.ker ((integralRelativeChains A).sc (j + 1)).g.hom) :
    (integralRelativeChainSequence B).g.f (j + 1) ((integralSingularChainMap f).f (j + 1) c) ∈
      LinearMap.ker ((integralRelativeChains B).sc (j + 1)).g.hom := by
  have hcomm := congrArg (fun F => F c) (congrArg ModuleCat.Hom.hom (congrArg
    (fun φ => HomologicalComplex.Hom.f φ (j + 1)) (integralRelativeSequenceMap f hf).comm₂₃))
  change (integralRelativeChainSequence B).g.f (j + 1) ((integralSingularChainMap f).f (j + 1) c) =
    (integralRelativeChainMap f hf).f (j + 1) ((integralRelativeChainSequence A).g.f (j + 1) c)
    at hcomm
  change ((integralRelativeChains B).d (j + 1) ((ComplexShape.down ℕ).next (j + 1))).hom
    ((integralRelativeChainSequence B).g.f (j + 1) ((integralSingularChainMap f).f (j + 1) c)) = 0
  rw [hcomm]
  have h2 := congrArg (fun F => F.hom ((integralRelativeChainSequence A).g.f (j + 1) c))
    ((integralRelativeChainMap f hf).comm (j + 1) ((ComplexShape.down ℕ).next (j + 1)))
  change ((integralRelativeChains B).d (j + 1) ((ComplexShape.down ℕ).next (j + 1))).hom
      (((integralRelativeChainMap f hf).f (j + 1)).hom
        ((integralRelativeChainSequence A).g.f (j + 1) c)) =
    ((integralRelativeChainMap f hf).f ((ComplexShape.down ℕ).next (j + 1))).hom
      (((integralRelativeChains A).d (j + 1) ((ComplexShape.down ℕ).next (j + 1))).hom
        ((integralRelativeChainSequence A).g.f (j + 1) c)) at h2
  have h3 : ((integralRelativeChains A).d (j + 1) ((ComplexShape.down ℕ).next (j + 1))).hom
      ((integralRelativeChainSequence A).g.f (j + 1) c) = 0 := hc
  erw [h2, h3, map_zero]

/-- The integral pushforward of the class of a relative cycle is the class of its image. -/
theorem integralRelativeHomologyMap_class (f : C(T, U)) (A : Set T) (B : Set U)
    (hf : MapsTo f A B) (j : ℕ) (c : (integralSingularChains T).X (j + 1))
    (hcA : (integralRelativeChainSequence A).g.f (j + 1) c ∈
      LinearMap.ker ((integralRelativeChains A).sc (j + 1)).g.hom)
    (hcB : (integralRelativeChainSequence B).g.f (j + 1) ((integralSingularChainMap f).f (j + 1) c) ∈
      LinearMap.ker ((integralRelativeChains B).sc (j + 1)).g.hom) :
    integralRelativeHomologyMap (j + 1) f hf
        (moduleHomologyClass ((integralRelativeChains A).sc (j + 1)) ⟨_, hcA⟩) =
      moduleHomologyClass ((integralRelativeChains B).sc (j + 1)) ⟨_, hcB⟩ := by
  have hm := moduleHomologyClass_map ((HomologicalComplex.shortComplexFunctor _ _ (j + 1)).map
    (integralRelativeChainMap f hf)) ⟨_, hcA⟩
  refine hm.trans (congrArg _ (Subtype.ext ?_))
  have hcomm := congrArg (fun F => F c) (congrArg ModuleCat.Hom.hom (congrArg
    (fun φ => HomologicalComplex.Hom.f φ (j + 1)) (integralRelativeSequenceMap f hf).comm₂₃))
  change (integralRelativeChainSequence B).g.f (j + 1) ((integralSingularChainMap f).f (j + 1) c) =
    (integralRelativeChainMap f hf).f (j + 1) ((integralRelativeChainSequence A).g.f (j + 1) c)
    at hcomm
  exact hcomm.symm

/-- **Naturality of the real relative class** of an integral relative class under any continuous
map of pairs. -/
theorem realRelativeClass_map (f : C(T, U)) (A : Set T) (B : Set U) (hf : MapsTo f A B)
    (j : ℕ) (α : integralRelativeHomology (j + 1) A) :
    SSetPair.homologyMap (pairMap (TopCat.ofHom f) hf) (ModuleCat.of ℝ (ULift.{0} ℝ)) (j + 1)
        (realRelativeClass A j α) =
      realRelativeClass B j (integralRelativeHomologyMap (j + 1) f hf α) := by
  obtain ⟨c, hc, hclass, hcℝ⟩ := exists_integralRelativeCycle_rep A j α
  have hcB := integralRelativeCycle_map f A B hf j c hc
  have hπ : (SSetPair.chainComplexMap (pairMap (TopCat.ofHom f) hf)
        (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
        (((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
          (intChainToReal (j + 1) c)) =
      ((pair (TopCat.of U) B).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
        (intChainToReal (j + 1) ((integralSingularChainMap f).f (j + 1) c)) := by
    have hnat := congrArg (fun F => (F.f (j + 1)).hom (intChainToReal (j + 1) c))
      (((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℝ)).app
        (ModuleCat.of ℝ (ULift.{0} ℝ))).naturality (pairMap (TopCat.ofHom f) hf))
    change ((pair (TopCat.of U) B).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
        ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f))
          (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) (intChainToReal (j + 1) c)) =
      (SSetPair.chainComplexMap (pairMap (TopCat.ofHom f) hf)
          (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
        (((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
          (intChainToReal (j + 1) c)) at hnat
    rw [← hnat, intChainToReal_map]
  have hcℝB : ((pair (TopCat.of U) B).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
      (intChainToReal (j + 1) ((integralSingularChainMap f).f (j + 1) c)) ∈
      complexCycles ((pair (TopCat.of U) B).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ)))
        (j + 1) := by
    rw [← hπ]
    exact complexCycles_map _ (j + 1) hcℝ
  rw [realRelativeClass_eq A j α c hc hcℝ hclass]
  rw [realRelativeClass_eq B j _ _ hcB hcℝB (by
    rw [← hclass]
    exact (integralRelativeHomologyMap_class f A B hf j c hc hcB).symm)]
  rw [homologyMap_complexCycleClass]
  congr 1
  exact Subtype.ext hπ

end RealNaturality

section PairHomotopy


/-- The chain homotopy equivalence of real singular chains induced by a homotopy equivalence. -/
def realChainHomotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    HomotopyEquiv (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of X))
      (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of Y)) where
  hom := ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj (ModuleCat.of ℝ (ULift.{0} ℝ))).map (TopCat.ofHom e.toFun)
  inv := ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj (ModuleCat.of ℝ (ULift.{0} ℝ))).map (TopCat.ofHom e.invFun)
  homotopyHomInvId := by
    rw [← Functor.map_comp]
    exact (TopCat.Homotopy.singularChainComplexFunctorObjMap (X := TopCat.of X) (Y := TopCat.of X)
      (f := TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) (g := 𝟙 _)
      (Classical.choice e.left_inv) (ModuleCat.of ℝ (ULift.{0} ℝ))).trans (Homotopy.ofEq (by simp))
  homotopyInvHomId := by
    rw [← Functor.map_comp]
    exact (TopCat.Homotopy.singularChainComplexFunctorObjMap (X := TopCat.of Y) (Y := TopCat.of Y)
      (f := TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun) (g := 𝟙 _)
      (Classical.choice e.right_inv) (ModuleCat.of ℝ (ULift.{0} ℝ))).trans (Homotopy.ofEq (by simp))

/-- A map of pairs which is a quasi-isomorphism on both pieces induces isomorphisms on real
relative homology. -/
theorem isIso_ssetPair_homologyMap_of_quasiIso {P P' : SSetPair.{0}} (φ : P ⟶ P')
    (h₁ : QuasiIso (SSet.chainComplexMap φ.left (ModuleCat.of ℝ (ULift.{0} ℝ))))
    (h₂ : QuasiIso (SSet.chainComplexMap φ.right (ModuleCat.of ℝ (ULift.{0} ℝ)))) (n : ℕ) :
    IsIso (SSetPair.homologyMap φ (ModuleCat.of ℝ (ULift.{0} ℝ)) n) := by
  let S : P.chainComplexShortComplex (ModuleCat.of ℝ (ULift.{0} ℝ)) ⟶ P'.chainComplexShortComplex (ModuleCat.of ℝ (ULift.{0} ℝ)) :=
    ShortComplex.homMk (SSet.chainComplexMap φ.left (ModuleCat.of ℝ (ULift.{0} ℝ))) (SSet.chainComplexMap φ.right (ModuleCat.of ℝ (ULift.{0} ℝ)))
      (SSetPair.chainComplexMap φ (ModuleCat.of ℝ (ULift.{0} ℝ)))
      (by
        dsimp only [SSetPair.chainComplexShortComplex]
        rw [← Functor.map_comp, ← Functor.map_comp, MorphismProperty.Arrow.w])
      (((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℝ)).app (ModuleCat.of ℝ (ULift.{0} ℝ))).naturality φ)
  have : QuasiIso (SSetPair.chainComplexMap φ (ModuleCat.of ℝ (ULift.{0} ℝ))) :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃ S
      (P.shortExact_chainComplexShortComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (P'.shortExact_chainComplexShortComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) h₁ h₂
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance

/-- **Homotopy invariance of real relative homology.** Maps of pairs that are homotopic through
maps of pairs induce the same map on real relative homology. -/
theorem ssetPair_homologyMap_eq_of_homotopy {X Y : TopCat.{0}} {A : Set X} {B : Set Y}
    (f₀ f₁ : X ⟶ Y) (h₀ : MapsTo f₀ A B) (h₁ : MapsTo f₁ A B)
    (F : ContinuousMap.Homotopy f₀.hom f₁.hom) (hF : ∀ t, ∀ x ∈ A, F (t, x) ∈ B) (k : ℕ) :
    SSetPair.homologyMap (pairMap f₀ h₀) (ModuleCat.of ℝ (ULift.{0} ℝ)) k = SSetPair.homologyMap (pairMap f₁ h₁) (ModuleCat.of ℝ (ULift.{0} ℝ)) k := by
  let P : TopCat.{0} := TopCat.of (unitInterval × X)
  let PA : Set (unitInterval × X) := {q | q.2 ∈ A}
  let i₀ : X ⟶ P := TopCat.ofHom ⟨fun x => ((0 : unitInterval), x), by fun_prop⟩
  let i₁ : X ⟶ P := TopCat.ofHom ⟨fun x => ((1 : unitInterval), x), by fun_prop⟩
  let p : P ⟶ X := TopCat.ofHom ⟨fun q : unitInterval × X => q.2, by fun_prop⟩
  let Fm : P ⟶ Y := TopCat.ofHom F.toContinuousMap
  have hi₀ : MapsTo i₀ A PA := fun _ hx => hx
  have hi₁ : MapsTo i₁ A PA := fun _ hx => hx
  have hp : MapsTo p PA A := fun _ hq => hq
  have hFm : MapsTo Fm PA B := fun q hq => hF q.1 q.2 hq
  have hcongr : ∀ {S T : TopCat.{0}} {C : Set S} {D : Set T} (g g' : S ⟶ T)
      (hg : MapsTo g C D) (hg' : MapsTo g' C D), g = g' →
      SSetPair.homologyMap (pairMap g hg) (ModuleCat.of ℝ (ULift.{0} ℝ)) k = SSetPair.homologyMap (pairMap g' hg') (ModuleCat.of ℝ (ULift.{0} ℝ)) k := by
    rintro S T C D g g' hg hg' rfl
    rfl
  have hcomp : ∀ {S T W : TopCat.{0}} {C : Set S} {D : Set T} {E : Set W} (g : S ⟶ T)
      (g' : T ⟶ W) (hg : MapsTo g C D) (hg' : MapsTo g' D E),
      SSetPair.homologyMap (pairMap (g ≫ g') (hg'.comp hg)) (ModuleCat.of ℝ (ULift.{0} ℝ)) k =
        SSetPair.homologyMap (pairMap g hg) (ModuleCat.of ℝ (ULift.{0} ℝ)) k ≫ SSetPair.homologyMap (pairMap g' hg') (ModuleCat.of ℝ (ULift.{0} ℝ)) k := by
    intro S T W C D E g g' hg hg'
    rw [← SSetPair.homologyMap_comp]
    rfl
  have e₀ : f₀ = i₀ ≫ Fm := by
    ext x
    exact (F.apply_zero x).symm
  have e₁ : f₁ = i₁ ≫ Fm := by
    ext x
    exact (F.apply_one x).symm
  let eX : ContinuousMap.HomotopyEquiv (unitInterval × X) X :=
    { toFun := ⟨fun q : unitInterval × X => q.2, by fun_prop⟩
      invFun := ⟨fun x => ((0 : unitInterval), x), by fun_prop⟩
      left_inv := ⟨{ toFun := fun r : unitInterval × (unitInterval × X) => (r.1 * r.2.1, r.2.2)
                     continuous_toFun := by fun_prop
                     map_zero_left := fun q => by simp
                     map_one_left := fun q => by simp }⟩
      right_inv := ContinuousMap.Homotopic.refl _ }
  let eA : ContinuousMap.HomotopyEquiv ↥PA ↥A :=
    { toFun := ⟨fun q : ↥PA => (⟨(q : unitInterval × X).2, q.2⟩ : ↥A), by fun_prop⟩
      invFun := ⟨fun a : ↥A => (⟨((0 : unitInterval), (a : X)), a.2⟩ : ↥PA), by fun_prop⟩
      left_inv := ⟨{ toFun := fun r : unitInterval × ↥PA =>
                       (⟨(r.1 * (r.2 : unitInterval × X).1, (r.2 : unitInterval × X).2),
                         r.2.2⟩ : ↥PA)
                     continuous_toFun := by fun_prop
                     map_zero_left := fun q => by ext <;> simp
                     map_one_left := fun q => by ext <;> simp }⟩
      right_inv := ContinuousMap.Homotopic.refl _ }
  have hqX : QuasiIso (SSet.chainComplexMap (pairMap p hp).right (ModuleCat.of ℝ (ULift.{0} ℝ))) :=
    (inferInstance : QuasiIso (realChainHomotopyEquiv eX).hom)
  have hqA : QuasiIso (SSet.chainComplexMap (pairMap p hp).left (ModuleCat.of ℝ (ULift.{0} ℝ))) :=
    (inferInstance : QuasiIso (realChainHomotopyEquiv eA).hom)
  have : IsIso (SSetPair.homologyMap (pairMap p hp) (ModuleCat.of ℝ (ULift.{0} ℝ)) k) :=
    isIso_ssetPair_homologyMap_of_quasiIso (pairMap p hp) hqA hqX k
  have hA : MapsTo (𝟙 X) A A := fun _ hx => hx
  have hi : SSetPair.homologyMap (pairMap i₀ hi₀) (ModuleCat.of ℝ (ULift.{0} ℝ)) k =
      SSetPair.homologyMap (pairMap i₁ hi₁) (ModuleCat.of ℝ (ULift.{0} ℝ)) k := by
    refine (cancel_mono (SSetPair.homologyMap (pairMap p hp) (ModuleCat.of ℝ (ULift.{0} ℝ)) k)).1 ?_
    rw [← hcomp i₀ p hi₀ hp, ← hcomp i₁ p hi₁ hp]
    exact hcongr _ _ _ _ rfl
  rw [hcongr f₀ (i₀ ≫ Fm) h₀ (hFm.comp hi₀) e₀, hcongr f₁ (i₁ ≫ Fm) h₁ (hFm.comp hi₁) e₁,
    hcomp i₀ Fm hi₀ hFm, hcomp i₁ Fm hi₁ hFm, hi]

end PairHomotopy

end IndexTheory.DeRham

namespace IndexTheory.Topology

open IndexTheory.DeRham
open scoped Manifold ContDiff

section FundamentalClassNaturality

variable {n : ℕ} {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]
  [IsManifold (𝓡∂ (n + 1)) ∞ N] [T2Space N] [CompactSpace N]

/-- **Naturality of the integral relative fundamental class.** Let `F : M → N` be an injective
continuous map of oriented compact manifolds with boundary, sending `∂M` into `∂N`, such that every
interior point of `N` is the centre of a positively oriented ball parametrization of `N` which is
`F` composed with a positively oriented ball parametrization of `M`. Then `F` carries
`[M, ∂M]` to `[N, ∂N]`. -/
theorem integralRelativeFundamentalClass_map_eq
    (oM : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1))
    (oN : ManifoldOrientation (𝓡∂ (n + 1)) N (n + 1)) (F : C(M, N))
    (hF : MapsTo F ((𝓡∂ (n + 1)).boundary M) ((𝓡∂ (n + 1)).boundary N))
    (hinj : Function.Injective F)
    (hball : ∀ p : N, p ∉ (𝓡∂ (n + 1)).boundary N →
      ∃ (ψ : OrientedBallParam n oM) (ψ' : OrientedBallParam n oN),
        ψ'.toFun 0 = p ∧ ∀ y, F (ψ.toFun y) = ψ'.toFun y) :
    integralRelativeHomologyMap (n + 1) F hF (integralRelativeFundamentalClass oM) =
      integralRelativeFundamentalClass oN := by
  rw [← sub_eq_zero]
  apply integralRelativeHomology_eq_zero_of_local oN
  intro p hp
  obtain ⟨ψ, ψ', hψ0, hFψ⟩ := hball p hp
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hr0 : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  have hr : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) :=
    one_div_lt_one_div_of_lt hn (by linarith)
  have hr1 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 := hr.le.trans (by
    rw [div_le_one hn]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  set r : ℝ := 1 / (2 * ((n : ℝ) + 1)) with hrdef
  have hpB : p ∈ ψ'.ballImage r := ⟨0, Metric.mem_closedBall_self hr0.le, hψ0⟩
  have hFB : MapsTo F (ψ.ballImage r)ᶜ (ψ'.ballImage r)ᶜ := by
    intro x hx hFx
    obtain ⟨y, hy, hyx⟩ := hFx
    apply hx
    refine ⟨y, hy, hinj ?_⟩
    rw [hFψ y, hyx]
  have hMb : MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) (ψ.ballImage r)ᶜ :=
    fun _q hq hqK => (ballImage_subset_interior_of_le ψ hr1) hqK hq
  have hNb : MapsTo (ContinuousMap.id N) ((𝓡∂ (n + 1)).boundary N) (ψ'.ballImage r)ᶜ :=
    fun _q hq hqK => (ballImage_subset_interior_of_le ψ' hr1) hqK hq
  have hNp : MapsTo (ContinuousMap.id N) (ψ'.ballImage r)ᶜ ({p}ᶜ : Set N) :=
    fun q hq hqp => hq (by
      have h : q = p := hqp
      rw [h]
      exact hpB)
  have hcomm : ∀ x, integralRelativeHomologyMap (n + 1) (ContinuousMap.id N) hNb
      (integralRelativeHomologyMap (n + 1) F hF x) =
      integralRelativeHomologyMap (n + 1) F hFB
        (integralRelativeHomologyMap (n + 1) (ContinuousMap.id M) hMb x) := by
    intro x
    rw [← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp, ← LinearMap.comp_apply,
      ← integralRelativeHomologyMap_comp]
    rfl
  have hσ : F.comp (ballSimplexM ψ) = ballSimplexM ψ' := by
    ext t
    simp only [ContinuousMap.comp_apply, ballSimplexM_apply, hFψ]
  have hballEq : integralRelativeHomologyMap (n + 1) (ContinuousMap.id N) hNb
      (tauLocalDegree n • integralRelativeHomologyMap (n + 1) F hF
        (integralRelativeFundamentalClass oM)) =
      integralRelativeHomologyMap (n + 1) (ContinuousMap.id N) hNb
        (tauLocalDegree n • integralRelativeFundamentalClass oN) := by
    rw [← map_zsmul, hcomm, integralRelativeFundamentalClass_ball_eq oM ψ hr,
      simplexRelClass_map, integralRelativeFundamentalClass_ball_eq oN ψ' hr]
    exact simplexRelClass_congr n hσ _ _ _
  have hpt : ∀ x, integralRelativeHomologyMap (n + 1) (ContinuousMap.id N)
      (show MapsTo (ContinuousMap.id N) ((𝓡∂ (n + 1)).boundary N) ({p}ᶜ : Set N) from
        fun _y hy hyp => hp ((mem_singleton_iff.mp hyp) ▸ hy)) x =
      integralRelativeHomologyMap (n + 1) (ContinuousMap.id N) hNp
        (integralRelativeHomologyMap (n + 1) (ContinuousMap.id N) hNb x) := by
    intro x
    rw [← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp]
    rfl
  have hτ := tauLocalDegree_pos n
  apply integralLocalHomology_boundary_torsionFree oN p hp _ (tauLocalDegree n).toNat
    (by omega)
  rw [Int.toNat_of_nonneg hτ.le]
  have h1 := hpt (tauLocalDegree n • (integralRelativeHomologyMap (n + 1) F hF
    (integralRelativeFundamentalClass oM) - integralRelativeFundamentalClass oN))
  rw [map_zsmul] at h1
  refine h1.trans ?_
  rw [zsmul_sub]
  rw [map_sub]
  rw [hballEq]
  rw [sub_self, map_zero]

/-- **Naturality of the real relative fundamental class** under an injective map of oriented
manifolds with boundary carrying oriented balls to oriented balls. -/
theorem realRelativeFundamentalClass_map_eq
    (oM : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1))
    (oN : ManifoldOrientation (𝓡∂ (n + 1)) N (n + 1)) (F : C(M, N))
    (hF : MapsTo F ((𝓡∂ (n + 1)).boundary M) ((𝓡∂ (n + 1)).boundary N))
    (hinj : Function.Injective F)
    (hball : ∀ p : N, p ∉ (𝓡∂ (n + 1)).boundary N →
      ∃ (ψ : OrientedBallParam n oM) (ψ' : OrientedBallParam n oN),
        ψ'.toFun 0 = p ∧ ∀ y, F (ψ.toFun y) = ψ'.toFun y) :
    SSetPair.homologyMap (pairMap (TopCat.ofHom F) hF) (ModuleCat.of ℝ (ULift.{0} ℝ)) (n + 1)
        (realRelativeFundamentalClass oM) = realRelativeFundamentalClass oN := by
  rw [realRelativeFundamentalClass, realRelativeFundamentalClass, realRelativeClass_map,
    integralRelativeFundamentalClass_map_eq oM oN F hF hinj hball]

end FundamentalClassNaturality

end IndexTheory.Topology

end


noncomputable section

open Set Metric Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry

namespace IndexTheory.DeRham

section Shrink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem norm_tauMap_le' {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : x ∈ stdSimplexAff (m + 1)) : ‖tauMap (m + 1) x‖ ≤ (m : ℝ) + 1 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hi : x i ≤ 1 := (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2
  rw [Real.norm_eq_abs, abs_le]
  change -((m : ℝ) + 1) ≤ (((m + 1 : ℕ) : ℝ) + 1) * x i - 1 ∧
    (((m + 1 : ℕ) : ℝ) + 1) * x i - 1 ≤ (m : ℝ) + 1
  simp only [Nat.cast_add, Nat.cast_one]
  constructor <;> nlinarith [hx.1 i, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- **Small oriented balls.** Around every point of a boundaryless oriented manifold there is a
positively oriented ball parametrization whose whole image lies in a prescribed neighbourhood. -/
theorem exists_orientedBallParam_subset {m : ℕ} (o : ManifoldOrientation I M (m + 1)) (p : M)
    {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ ψ : OrientedBallParam m o, ψ.toFun 0 = p ∧ ψ.toFun '' ψ.domain ⊆ U := by
  obtain ⟨c, h0c, hcp, hc⟩ := Topology.exists_centered_positive_partialDiffeomorph o p
  have hV : c.source ∩ c ⁻¹' U ∈ 𝓝 (0 : Fin (m + 1) → ℝ) := by
    have hcont : ContinuousAt c 0 :=
      c.contMDiffOn_toFun.continuousOn.continuousAt (c.open_source.mem_nhds h0c)
    exact inter_mem (c.open_source.mem_nhds h0c)
      (hcont.preimage_mem_nhds (by rw [hcp]; exact hU))
  obtain ⟨ε, hε, hεc⟩ := Metric.mem_nhds_iff.mp hV
  let a := ε / (2 * ((m : ℝ) + 2))
  have ha : 0 < a := div_pos hε (by positivity)
  let L := (LinearEquiv.smulOfNeZero ℝ (Fin (m + 1) → ℝ) a ha.ne').toContinuousLinearEquiv
  let F := L.toDiffeomorph.toPartialDiffeomorph.trans c
  have hbound : a * ((m : ℝ) + 1) < ε := by
    dsimp [a]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  let D : Set (Fin (m + 1) → ℝ) := F.source ∩ L ⁻¹' Metric.ball 0 ε
  have hDo : IsOpen D := F.open_source.inter (Metric.isOpen_ball.preimage L.continuous)
  have hDF : D ⊆ F.source := inter_subset_left
  have hbuffer : Metric.closedBall (0 : Fin (m + 1) → ℝ) ((m : ℝ) + 1) ⊆ D := by
    intro x hx
    have hLx : L x ∈ Metric.ball (0 : Fin (m + 1) → ℝ) ε := by
      change a • x ∈ Metric.ball 0 ε
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) ha.le).trans_lt hbound
    exact ⟨⟨mem_univ _, (hεc hLx).1⟩, hLx⟩
  have hpos (x : Fin (m + 1) → ℝ) (hx : x ∈ F.source) :
      Orientation.map (Fin (m + 1))
        ((F.isLocalDiffeomorphAt _ _ ∞ hx).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        (Pi.basisFun ℝ (Fin (m + 1))).orientation = o.orientation (F x) := by
    let A : (Fin (m + 1) → ℝ) ≃L[ℝ] E :=
      (c.isLocalDiffeomorphAt _ _ ∞ hx.2).mfderivToContinuousLinearEquiv (by simp)
    have hd : ((F.isLocalDiffeomorphAt _ _ ∞ hx).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv = L.toLinearEquiv.trans A.toLinearEquiv := by
      ext v
      change mfderiv _ _ (c ∘ L) x v = mfderiv _ _ c (L x) (L v)
      erw [mfderiv_comp_apply (f := (L : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)))
        (g := (c : (Fin (m + 1) → ℝ) → M)) x (c.mdifferentiableAt (by simp) hx.2)
        ((L.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      change _ = mfderiv _ _ c (L x) (L v)
      rw [L.hasFDerivAt.fderiv]
      rfl
    have hL : Orientation.map (Fin (m + 1)) L.toLinearEquiv
        (Pi.basisFun ℝ (Fin (m + 1))).orientation =
        (Pi.basisFun ℝ (Fin (m + 1))).orientation := by
      apply (Orientation.map_eq_iff_det_pos _ _ (by simp)).mpr
      change 0 < LinearMap.det (a • (LinearMap.id : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)))
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos ha _
    erw [hd, ← DifferentialGeometry.VectorBundle.map_orientation_trans_between, hL]
    exact hc (L x) hx.2
  refine ⟨{
    domain := D
    isOpen_domain := hDo
    closedBall_subset := (Metric.closedBall_subset_closedBall
      (le_add_of_nonneg_left (Nat.cast_nonneg m))).trans hbuffer
    tauMap_mem := fun x hx => hbuffer (mem_closedBall_zero_iff.mpr (norm_tauMap_le' hx))
    toFun := F
    contMDiffOn := F.contMDiffOn_toFun.mono hDF
    injOn := F.toPartialEquiv.injOn.mono hDF
    isOpen_image := fun V hV hVo =>
      DifferentialGeometry.image_opens_isOpen F (U := ⟨V, hVo⟩) (hV.trans hDF)
    orientation_eq := fun x hx => ⟨
      (F.isLocalDiffeomorphAt _ _ ∞ (hDF hx)).mfderivToContinuousLinearEquiv (by simp),
      (fun _ => rfl), hpos x (hDF hx)⟩
  }, ?_, ?_⟩
  · change c (L 0) = p
    rw [map_zero, hcp]
  · rintro _ ⟨x, hx, rfl⟩
    exact (hεc hx.2).2

end Shrink

section MapDiffeo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Pushing an oriented ball forward by an orientation-preserving diffeomorphism.** -/
def OrientedBallParam.mapDiffeo {m : ℕ} {o : ManifoldOrientation I M (m + 1)}
    (ψ : OrientedBallParam m o) (Φ : M ≃ₘ⟮I, I⟯ M)
    (hΦ : ∀ x, Orientation.map (Fin (m + 1))
      (Φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (o.orientation x) =
        o.orientation (Φ x)) :
    OrientedBallParam m o where
  domain := ψ.domain
  isOpen_domain := ψ.isOpen_domain
  closedBall_subset := ψ.closedBall_subset
  tauMap_mem := ψ.tauMap_mem
  toFun := Φ ∘ ψ.toFun
  contMDiffOn := Φ.contMDiff.comp_contMDiffOn ψ.contMDiffOn
  injOn := Φ.injective.comp_injOn ψ.injOn
  isOpen_image V hV hVo := by
    rw [image_comp]
    exact Φ.toHomeomorph.isOpenMap _ (ψ.isOpen_image V hV hVo)
  orientation_eq y hy := by
    obtain ⟨e, he, ho⟩ := ψ.orientation_eq y hy
    refine ⟨e.trans (Φ.mfderivToContinuousLinearEquiv (by simp) (ψ.toFun y)), fun v => ?_, ?_⟩
    · have hψd : MDifferentiableAt 𝓘(ℝ, Fin (m + 1) → ℝ) I ψ.toFun y :=
        (ψ.contMDiffOn.contMDiffAt (ψ.isOpen_domain.mem_nhds hy)).mdifferentiableAt (by simp)
      erw [mfderiv_comp_apply (f := ψ.toFun) (g := (Φ : M → M)) y
        (Φ.contMDiff.mdifferentiableAt (by simp)) hψd]
      change mfderiv I I Φ (ψ.toFun y) (e v) = _
      rw [he v]
    · erw [← DifferentialGeometry.VectorBundle.map_orientation_trans_between, ho]
      exact hΦ (ψ.toFun y)

@[simp]
theorem OrientedBallParam.mapDiffeo_toFun {m : ℕ} {o : ManifoldOrientation I M (m + 1)}
    (ψ : OrientedBallParam m o) (Φ : M ≃ₘ⟮I, I⟯ M)
    (hΦ : ∀ x, Orientation.map (Fin (m + 1))
      (Φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (o.orientation x) =
        o.orientation (Φ x)) (y : Fin (m + 1) → ℝ) :
    (ψ.mapDiffeo Φ hΦ).toFun y = Φ (ψ.toFun y) := rfl

end MapDiffeo

section Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {m : ℕ} {K : Set M}

open Classical in
/-- The parametrization read in the subset `K` (by a fixed point of `K` off the preimage). -/
def liftToSubset {o : ManifoldOrientation I M (m + 1)} (ψ : OrientedBallParam m o)
    (h0 : ψ.toFun 0 ∈ K) (y : Fin (m + 1) → ℝ) : K :=
  if h : ψ.toFun y ∈ K then ⟨ψ.toFun y, h⟩ else ⟨ψ.toFun 0, h0⟩

theorem liftToSubset_val {o : ManifoldOrientation I M (m + 1)} (ψ : OrientedBallParam m o)
    (h0 : ψ.toFun 0 ∈ K) {y : Fin (m + 1) → ℝ} (hy : ψ.toFun y ∈ K) :
    ((liftToSubset ψ h0 y : K) : M) = ψ.toFun y := by
  unfold liftToSubset
  simp only [hy, ↓reduceDIte]

/-- Orientation compatibility of the inclusion differential with the atlas orientation. -/
theorem orientation_map_trans_inclusion (C : Topology.SmoothBoundaryAtlas I (m + 1) K)
    (O : ManifoldOrientation I M (m + 1)) (x : K)
    (e : (Fin (m + 1) → ℝ) ≃L[ℝ] E)
    (ho : Orientation.map (Fin (m + 1)) e.toLinearEquiv (Pi.basisFun ℝ (Fin (m + 1))).orientation =
      O.orientation x.val) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    Orientation.map (Fin (m + 1)) (e.trans (C.inclusionDifferentialEquiv x).symm).toLinearEquiv
        (Pi.basisFun ℝ (Fin (m + 1))).orientation = (C.orientation O).orientation x := by
  intro _ _
  have hι := C.orientation_map_inclusion O x
  erw [← DifferentialGeometry.VectorBundle.map_orientation_trans_between, ho, ← hι]
  exact Equiv.symm_apply_apply
    (Orientation.map (Fin (m + 1)) (C.inclusionDifferentialEquiv x).toLinearEquiv) _

/-- Transport of an orientation identity along an equality of base points. -/
theorem orientation_map_eq_of_eq (O : ManifoldOrientation I M (m + 1)) {a b : M} (h : a = b)
    (e : (Fin (m + 1) → ℝ) ≃L[ℝ] E)
    (ho : Orientation.map (Fin (m + 1)) e.toLinearEquiv (Pi.basisFun ℝ (Fin (m + 1))).orientation =
      O.orientation a) :
    Orientation.map (Fin (m + 1)) e.toLinearEquiv (Pi.basisFun ℝ (Fin (m + 1))).orientation =
      O.orientation b := by
  subst h
  exact ho

/-- **Oriented balls inside a smooth domain.** A positively oriented ball parametrization of the
ambient manifold whose image lies in the smooth domain `K` is a positively oriented ball
parametrization of `K` (with the orientation induced by the atlas). -/
def OrientedBallParam.toAtlas (C : Topology.SmoothBoundaryAtlas I (m + 1) K)
    {O : ManifoldOrientation I M (m + 1)} (ψ : OrientedBallParam m O)
    (hK : ψ.toFun '' ψ.domain ⊆ K) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    OrientedBallParam (I := 𝓡∂ (m + 1)) (M := K) m (C.orientation O) := by
  intro _ _
  have h0 : ψ.toFun 0 ∈ K :=
    hK ⟨0, ψ.closedBall_subset (Metric.mem_closedBall_self zero_le_one), rfl⟩
  have hval : ∀ y ∈ ψ.domain, ((liftToSubset ψ h0 y : K) : M) = ψ.toFun y :=
    fun y hy => liftToSubset_val ψ h0 (hK ⟨y, hy, rfl⟩)
  have hsmooth : ContMDiffOn 𝓘(ℝ, Fin (m + 1) → ℝ) (𝓡∂ (m + 1)) ∞ (liftToSubset ψ h0)
      ψ.domain :=
    (C.contMDiffOn_iff_subtype_val _ _).mpr (ψ.contMDiffOn.congr (fun y hy => hval y hy))
  exact {
    domain := ψ.domain
    isOpen_domain := ψ.isOpen_domain
    closedBall_subset := ψ.closedBall_subset
    tauMap_mem := ψ.tauMap_mem
    toFun := liftToSubset ψ h0
    contMDiffOn := hsmooth
    injOn := fun a ha b hb hab => ψ.injOn ha hb (by rw [← hval a ha, ← hval b hb, hab])
    isOpen_image := fun V hV hVo => by
      have himg : liftToSubset ψ h0 '' V = Subtype.val ⁻¹' (ψ.toFun '' V) := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y, hy, (hval y (hV hy)).symm⟩
        · rintro ⟨y, hy, hyx⟩
          exact ⟨y, hy, Subtype.ext ((hval y (hV hy)).trans hyx)⟩
      rw [himg]
      exact (ψ.isOpen_image V hV hVo).preimage continuous_subtype_val
    orientation_eq := fun y hy => by
      obtain ⟨e, he, ho⟩ := ψ.orientation_eq y hy
      have hxv : ((liftToSubset ψ h0 y : K) : M) = ψ.toFun y := hval y hy
      let e₀ : (Fin (m + 1) → ℝ) ≃L[ℝ] E := e
      have ho' : Orientation.map (Fin (m + 1)) e₀.toLinearEquiv
          (Pi.basisFun ℝ (Fin (m + 1))).orientation =
          O.orientation (liftToSubset ψ h0 y : K).val :=
        orientation_map_eq_of_eq O hxv.symm e₀ ho
      refine ⟨e₀.trans (C.inclusionDifferentialEquiv (liftToSubset ψ h0 y)).symm, fun v => ?_,
        orientation_map_trans_inclusion C O _ e₀ ho'⟩
      apply (C.inclusionDifferentialEquiv (liftToSubset ψ h0 y)).injective
      change C.inclusionDifferentialEquiv (liftToSubset ψ h0 y)
          ((C.inclusionDifferentialEquiv (liftToSubset ψ h0 y)).symm (e₀ v)) =
        C.inclusionDifferentialEquiv (liftToSubset ψ h0 y)
          (mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) (𝓡∂ (m + 1)) (liftToSubset ψ h0) y v)
      rw [ContinuousLinearEquiv.apply_symm_apply]
      change e₀ v = mfderiv (𝓡∂ (m + 1)) I (Subtype.val : K → M) (liftToSubset ψ h0 y)
        (mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) (𝓡∂ (m + 1)) (liftToSubset ψ h0) y v)
      have hlift : MDifferentiableAt 𝓘(ℝ, Fin (m + 1) → ℝ) (𝓡∂ (m + 1)) (liftToSubset ψ h0) y :=
        (hsmooth.contMDiffAt (ψ.isOpen_domain.mem_nhds hy)).mdifferentiableAt (by simp)
      erw [← mfderiv_comp_apply (f := liftToSubset ψ h0) (g := (Subtype.val : K → M)) y
        (C.contMDiff_subtype_val.mdifferentiableAt (by simp)) hlift]
      have heq : (Subtype.val ∘ liftToSubset ψ h0) =ᶠ[𝓝 y] ψ.toFun := by
        filter_upwards [ψ.isOpen_domain.mem_nhds hy] with z hz using hval z hz
      rw [heq.mfderiv_eq]
      exact he v }

theorem OrientedBallParam.toAtlas_toFun_val (C : Topology.SmoothBoundaryAtlas I (m + 1) K)
    {O : ManifoldOrientation I M (m + 1)} (ψ : OrientedBallParam m O)
    (hK : ψ.toFun '' ψ.domain ⊆ K) (y : Fin (m + 1) → ℝ) (hy : ψ.toFun y ∈ K) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ((ψ.toAtlas C hK).toFun y : M) = ψ.toFun y := by
  intro _ _
  exact liftToSubset_val ψ _ hy

theorem OrientedBallParam.toAtlas_toFun_val_of_not_mem
    (C : Topology.SmoothBoundaryAtlas I (m + 1) K)
    {O : ManifoldOrientation I M (m + 1)} (ψ : OrientedBallParam m O)
    (hK : ψ.toFun '' ψ.domain ⊆ K) (y : Fin (m + 1) → ℝ) (hy : ψ.toFun y ∉ K) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ((ψ.toAtlas C hK).toFun y : M) = ψ.toFun 0 := by
  intro _ _
  change ((liftToSubset ψ _ y : K) : M) = _
  unfold liftToSubset
  simp only [hy, ↓reduceDIte]

end Lift

end IndexTheory.DeRham

end

noncomputable section

open Set Manifold Filter CategoryTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.SingularPair

namespace IndexTheory.Topology

open IndexTheory.DeRham

section DomainNaturality

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {m : ℕ} {K K' : Set M}

/-- The restriction `K → K'` of a diffeomorphism carrying `K` onto `K'`. -/
def restrictDiffeo (Φ : M ≃ₘ⟮I, I⟯ M) (himg : Φ '' K = K') : C(K, K') :=
  ⟨fun x => ⟨Φ x, (himg ▸ mem_image_of_mem Φ x.2 : Φ x ∈ K')⟩,
    (Φ.continuous.comp continuous_subtype_val).subtype_mk _⟩

@[simp]
theorem restrictDiffeo_apply_val (Φ : M ≃ₘ⟮I, I⟯ M) (himg : Φ '' K = K') (x : K) :
    (restrictDiffeo Φ himg x : M) = Φ x := rfl

/-- The boundary of the atlas manifold `K` is the frontier of `K`. -/
theorem mem_boundary_atlas_iff (C : SmoothBoundaryAtlas I (m + 1) K) (x : K) :
    let _ := C.toChartedSpace
    x ∈ (𝓡∂ (m + 1)).boundary K ↔ x.val ∈ frontier K := by
  intro _
  exact (C.isBoundaryPoint_iff x).trans (C.ambientChart_eq_zero_iff_mem_frontier x)

/-- The restriction of a diffeomorphism carrying `K` onto `K'` maps `∂K` into `∂K'`. -/
theorem restrictDiffeo_mapsTo_boundary (C : SmoothBoundaryAtlas I (m + 1) K)
    (C' : SmoothBoundaryAtlas I (m + 1) K') (Φ : M ≃ₘ⟮I, I⟯ M) (himg : Φ '' K = K') :
    let _ := C.toChartedSpace
    let _ := C'.toChartedSpace
    MapsTo (restrictDiffeo Φ himg) ((𝓡∂ (m + 1)).boundary K) ((𝓡∂ (m + 1)).boundary K') := by
  intro _ _ x hx
  have hxf := (mem_boundary_atlas_iff C x).mp hx
  have hfr : Φ '' frontier K = frontier K' := by
    rw [← himg]
    exact Φ.toHomeomorph.image_frontier K
  apply (mem_boundary_atlas_iff C' (restrictDiffeo Φ himg x)).mpr
  rw [restrictDiffeo_apply_val, ← hfr]
  exact mem_image_of_mem Φ hxf

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]

/-- **Diffeomorphism invariance of the relative fundamental class of a smooth domain.** An
orientation-preserving diffeomorphism `Φ` of the ambient manifold carrying the compact smooth
domain `K` onto the compact smooth domain `K'` carries `[K, ∂K]_ℝ` to `[K', ∂K']_ℝ` (orientations
induced by the atlases from the ambient orientation). -/
theorem realRelativeFundamentalClass_restrictDiffeo (C : SmoothBoundaryAtlas I (m + 1) K)
    (C' : SmoothBoundaryAtlas I (m + 1) K') (hK : IsCompact K) (hK' : IsCompact K')
    (O : ManifoldOrientation I M (m + 1)) (Φ : M ≃ₘ⟮I, I⟯ M)
    (hΦ : ∀ x, Orientation.map (Fin (m + 1))
      (Φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (O.orientation x) =
        O.orientation (Φ x))
    (himg : Φ '' K = K') :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := C'.toChartedSpace
    let _ := C'.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let _ : CompactSpace K' := isCompact_iff_compactSpace.mp hK'
    SSetPair.homologyMap (pairMap (TopCat.ofHom (restrictDiffeo Φ himg))
        (restrictDiffeo_mapsTo_boundary C C' Φ himg)) (ModuleCat.of ℝ (ULift.{0} ℝ)) (m + 1)
        (realRelativeFundamentalClass (C.orientation O)) =
      realRelativeFundamentalClass (C'.orientation O) := by
  intro _ _ _ _ _ _
  refine realRelativeFundamentalClass_map_eq (C.orientation O) (C'.orientation O)
    (restrictDiffeo Φ himg) _ ?_ ?_
  · intro a b h
    exact Subtype.ext (Φ.injective (congrArg Subtype.val h))
  · intro p hp
    have hnf : p.val ∉ frontier K' := fun h => hp ((mem_boundary_atlas_iff C' p).mpr h)
    have hpi : p.val ∈ interior K' := (mem_interior_iff_notMem_frontier p.2).mpr hnf
    have hint : Φ '' interior K = interior K' := by
      rw [← himg]
      exact Φ.toHomeomorph.image_interior K
    rw [← hint] at hpi
    obtain ⟨q, hq, hqp⟩ := hpi
    obtain ⟨ψ0, hψ00, hψ0K⟩ := exists_orientedBallParam_subset O q (isOpen_interior.mem_nhds hq)
    have hψ0K' : ψ0.toFun '' ψ0.domain ⊆ K := hψ0K.trans interior_subset
    have hψ1K : (ψ0.mapDiffeo Φ hΦ).toFun '' (ψ0.mapDiffeo Φ hΦ).domain ⊆ K' := by
      rintro _ ⟨y, hy, rfl⟩
      rw [← himg]
      exact ⟨ψ0.toFun y, hψ0K' ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨ψ0.toAtlas C hψ0K', (ψ0.mapDiffeo Φ hΦ).toAtlas C' hψ1K, ?_, ?_⟩
    · apply Subtype.ext
      have h0 : (ψ0.mapDiffeo Φ hΦ).toFun 0 ∈ K' := hψ1K ⟨0,
        (ψ0.mapDiffeo Φ hΦ).closedBall_subset (Metric.mem_closedBall_self zero_le_one), rfl⟩
      rw [OrientedBallParam.toAtlas_toFun_val C' (ψ0.mapDiffeo Φ hΦ) hψ1K 0 h0,
        OrientedBallParam.mapDiffeo_toFun, hψ00, hqp]
    · intro y
      apply Subtype.ext
      rw [restrictDiffeo_apply_val]
      by_cases hy : ψ0.toFun y ∈ K
      · have hy' : (ψ0.mapDiffeo Φ hΦ).toFun y ∈ K' := by
          rw [← himg]
          exact ⟨_, hy, rfl⟩
        rw [OrientedBallParam.toAtlas_toFun_val C ψ0 hψ0K' y hy,
          OrientedBallParam.toAtlas_toFun_val C' (ψ0.mapDiffeo Φ hΦ) hψ1K y hy',
          OrientedBallParam.mapDiffeo_toFun]
      · have hy' : (ψ0.mapDiffeo Φ hΦ).toFun y ∉ K' := by
          rw [← himg]
          rintro ⟨z, hz, hzy⟩
          apply hy
          rw [OrientedBallParam.mapDiffeo_toFun] at hzy
          rw [← Φ.injective hzy]
          exact hz
        rw [OrientedBallParam.toAtlas_toFun_val_of_not_mem C ψ0 hψ0K' y hy,
          OrientedBallParam.toAtlas_toFun_val_of_not_mem C' (ψ0.mapDiffeo Φ hΦ) hψ1K y hy',
          OrientedBallParam.mapDiffeo_toFun]

end DomainNaturality

end IndexTheory.Topology

end

noncomputable section

open Set
open scoped Topology unitInterval

namespace IndexTheory

section CollarHomotopy

variable {L M : Type*} [TopologicalSpace L] [TopologicalSpace M] {K : Set M}
  (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))

/-- A time-dependent collar coordinate change `(z, t) ↦ (z, g(s, t))`. -/
def collarHomCoord (g : I × ℝ → ℝ) (hg : ∀ s t, 0 ≤ t → 0 ≤ g (s, t)) (s : I)
    (q : L × Ici (0 : ℝ)) : L × Ici (0 : ℝ) :=
  (q.1, ⟨g (s, q.2.val), hg s _ q.2.property⟩)

open Classical in
/-- **The collar homotopy**: `e(z, t) ↦ e(z, g(s, t))` on the collar and the identity on the
interior of the core. -/
def collarHomMap (g : I × ℝ → ℝ) (hg : ∀ s t, 0 ≤ t → 0 ≤ g (s, t)) (p : I × M) : M :=
  if hx : p.2 ∈ (interior K)ᶜ then (e (collarHomCoord g hg p.1 (e.symm ⟨p.2, hx⟩)) : M) else p.2

theorem collarHomMap_apply_collar (g : I × ℝ → ℝ) (hg : ∀ s t, 0 ≤ t → 0 ≤ g (s, t)) (s : I)
    (q : L × Ici (0 : ℝ)) :
    collarHomMap e g hg (s, (e q : M)) = e (collarHomCoord g hg s q) := by
  unfold collarHomMap
  simp only [Subtype.coe_prop, ↓reduceDIte, Subtype.coe_eta, Homeomorph.symm_apply_apply]

theorem collarHomMap_of_mem_interior (g : I × ℝ → ℝ) (hg : ∀ s t, 0 ≤ t → 0 ≤ g (s, t))
    (s : I) {x : M} (hx : x ∈ interior K) : collarHomMap e g hg (s, x) = x := by
  unfold collarHomMap
  simp only [mem_compl_iff, hx, not_true_eq_false, ↓reduceDIte]

theorem collarHomMap_of_mem_core
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (g : I × ℝ → ℝ) (hg : ∀ s t, 0 ≤ t → 0 ≤ g (s, t)) (hg0 : ∀ s, g (s, 0) = 0)
    (s : I) {x : M} (hx : x ∈ K) : collarHomMap e g hg (s, x) = x := by
  by_cases hi : x ∈ interior K
  · exact collarHomMap_of_mem_interior e g hg s hi
  · obtain ⟨q, hq⟩ : ∃ q, e q = ⟨x, hi⟩ := ⟨_, e.apply_symm_apply _⟩
    have hxq : (e q : M) = x := congrArg Subtype.val hq
    subst hxq
    have h0 := hzero (e q) hx
    rw [e.symm_apply_apply] at h0
    have hc : collarHomCoord g hg s q = q := by
      refine Prod.ext rfl (Subtype.ext ?_)
      change g (s, q.2.val) = q.2.val
      rw [h0, hg0]
    rw [collarHomMap_apply_collar, hc]

/-- A collar homotopy agrees with any map acting the same way on the collar and fixing the core. -/
theorem collarHomMap_eq_of_collar (g : I × ℝ → ℝ) (hg : ∀ s t, 0 ≤ t → 0 ≤ g (s, t)) (s : I)
    (Φ : M → M) (hcol : ∀ q, Φ (e q) = e (collarHomCoord g hg s q)) (hcore : ∀ x ∈ K, Φ x = x)
    (x : M) : collarHomMap e g hg (s, x) = Φ x := by
  by_cases hx : x ∈ (interior K)ᶜ
  · obtain ⟨q, hq⟩ : ∃ q, e q = ⟨x, hx⟩ := ⟨_, e.apply_symm_apply _⟩
    have hxq : (e q : M) = x := congrArg Subtype.val hq
    subst hxq
    rw [collarHomMap_apply_collar, hcol]
  · have hi : x ∈ interior K := not_not.mp hx
    rw [collarHomMap_of_mem_interior e g hg s hi, hcore x (interior_subset hi)]

/-- A collar homotopy at a time where it is a linear rescaling is the collar rescaling. -/
theorem collarHomMap_eq_collarScale (g : I × ℝ → ℝ) (hg : ∀ s t, 0 ≤ t → 0 ≤ g (s, t))
    (s : I) (a : ℝ) (ha : 0 < a) (hs : ∀ t, g (s, t) = a * t) (x : M) :
    collarHomMap e g hg (s, x) = collarScale e a ha x := by
  unfold collarHomMap collarScale
  by_cases hx : x ∈ (interior K)ᶜ
  · simp only [hx, ↓reduceDIte]
    exact congrArg (fun q => (e q : M)) (Prod.ext rfl (Subtype.ext (hs _)))
  · simp only [hx, ↓reduceDIte]

/-- **Continuity of the collar homotopy.** -/
theorem continuous_collarHomMap (hK : IsClosed K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (g : I × ℝ → ℝ) (hg : ∀ s t, 0 ≤ t → 0 ≤ g (s, t)) (hg0 : ∀ s, g (s, 0) = 0)
    (hgc : Continuous g) : Continuous (collarHomMap e g hg) := by
  have h1 : ContinuousOn (collarHomMap e g hg) (univ ×ˢ K) :=
    continuous_snd.continuousOn.congr
      (fun p hp => collarHomMap_of_mem_core e hzero g hg hg0 p.1 hp.2)
  have h2 : ContinuousOn (collarHomMap e g hg) (univ ×ˢ (interior K)ᶜ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hr : (univ ×ˢ (interior K)ᶜ).domRestrict (collarHomMap e g hg) =
        fun p => (e (collarHomCoord g hg p.1.1 (e.symm ⟨p.1.2, p.2.2⟩)) : M) := by
      funext p
      have hp : p.1.2 ∈ (interior K)ᶜ := p.2.2
      change collarHomMap e g hg p.1 = _
      unfold collarHomMap
      simp only [hp, ↓reduceDIte]
    rw [hr]
    have hq : Continuous fun p : ↥(univ ×ˢ (interior K)ᶜ : Set (I × M)) =>
        e.symm ⟨p.1.2, p.2.2⟩ :=
      e.symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hs : Continuous fun p : ↥(univ ×ˢ (interior K)ᶜ : Set (I × M)) => p.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have hcoord : Continuous fun p : ↥(univ ×ˢ (interior K)ᶜ : Set (I × M)) =>
        collarHomCoord g hg p.1.1 (e.symm ⟨p.1.2, p.2.2⟩) :=
      (continuous_fst.comp hq).prodMk ((hgc.comp (hs.prodMk
        (continuous_subtype_val.comp (continuous_snd.comp hq)))).subtype_mk _)
    exact continuous_subtype_val.comp (e.continuous.comp hcoord)
  have hu : (univ ×ˢ K) ∪ (univ ×ˢ (interior K)ᶜ) = (univ : Set (I × M)) := by
    refine eq_univ_of_forall fun p => ?_
    by_cases hx : p.2 ∈ interior K
    · exact Or.inl ⟨mem_univ _, interior_subset hx⟩
    · exact Or.inr ⟨mem_univ _, hx⟩
  have h := h1.union_of_isClosed h2 (isClosed_univ.prod hK)
    (isClosed_univ.prod isOpen_interior.isClosed_compl)
  rw [hu, continuousOn_univ] at h
  exact h

/-- A collar point outside the core lies in the truncation `K_S` exactly up to radius `S`. -/
theorem collar_le_of_mem_truncation {q : L × Ici (0 : ℝ)} (hq : (e q : M) ∉ K) {S : ℝ}
    (h : (e q : M) ∈ exteriorCollarTruncation e S) : q.2.val ≤ S := by
  rcases h with h | ⟨q', hq', heq⟩
  · exact absurd h hq
  · have hqq : q' = q := e.injective (Subtype.ext heq)
    rw [← hqq]
    exact hq'

/-- The collar homotopy maps `K_S` into `K_{S'}` when `g(s, ·)` maps `[0, S]` into `(-∞, S']`. -/
theorem collarHomMap_mem_truncation
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (g : I × ℝ → ℝ) (hg : ∀ s t, 0 ≤ t → 0 ≤ g (s, t)) (hg0 : ∀ s, g (s, 0) = 0)
    {S S' : ℝ} (hgS : ∀ s t, 0 ≤ t → t ≤ S → g (s, t) ≤ S') (s : I) {x : M}
    (hx : x ∈ exteriorCollarTruncation e S) :
    collarHomMap e g hg (s, x) ∈ exteriorCollarTruncation e S' := by
  by_cases hxK : x ∈ K
  · rw [collarHomMap_of_mem_core e hzero g hg hg0 s hxK]
    exact subset_exteriorCollarTruncation e S' hxK
  · have hi : x ∈ (interior K)ᶜ := fun h => hxK (interior_subset h)
    obtain ⟨q, hq⟩ : ∃ q, e q = ⟨x, hi⟩ := ⟨_, e.apply_symm_apply _⟩
    have hxq : (e q : M) = x := congrArg Subtype.val hq
    subst hxq
    have hle := collar_le_of_mem_truncation e hxK hx
    rw [collarHomMap_apply_collar]
    exact Or.inr ⟨_, hgS s _ q.2.property hle, rfl⟩

/-- The collar homotopy maps the frontier of `K_S` into the frontier of `K_{S'}` when
`g(s, S) = S'`. -/
theorem collarHomMap_mem_frontier (hK : IsClosed K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (g : I × ℝ → ℝ) (hg : ∀ s t, 0 ≤ t → 0 ≤ g (s, t))
    {S S' : ℝ} (hS : 0 < S) (hS' : 0 < S') (hgS : ∀ s, g (s, S) = S') (s : I) {x : M}
    (hx : x ∈ frontier (exteriorCollarTruncation e S)) :
    collarHomMap e g hg (s, x) ∈ frontier (exteriorCollarTruncation e S') := by
  rw [frontier_exteriorCollarTruncation hK e hzero hS] at hx
  obtain ⟨z, rfl⟩ := hx
  rw [frontier_exteriorCollarTruncation hK e hzero hS', collarHomMap_apply_collar]
  refine ⟨z, ?_⟩
  exact congrArg (fun q => (e q : M)) (Prod.ext rfl (Subtype.ext (hgS s).symm))

end CollarHomotopy

end IndexTheory

end

noncomputable section

open Set Filter Manifold CategoryTheory
open scoped Manifold ContDiff Topology unitInterval
open DifferentialGeometry DifferentialGeometry.Topology.SingularPair IndexTheory.DeRham

namespace IndexTheory

section PairMapHelpers

/-- Real relative homology maps of maps of pairs depend only on the underlying map. -/
theorem homologyMap_pairMap_congr {X Y : TopCat.{0}} {A : Set X} {B : Set Y} (f f' : X ⟶ Y)
    (hf : MapsTo f A B) (hf' : MapsTo f' A B) (h : f = f') (k : ℕ) :
    SSetPair.homologyMap (pairMap f hf) (ModuleCat.of ℝ (ULift.{0} ℝ)) k =
      SSetPair.homologyMap (pairMap f' hf') (ModuleCat.of ℝ (ULift.{0} ℝ)) k := by
  subst h
  rfl

/-- Real relative homology maps of maps of pairs compose. -/
theorem homologyMap_pairMap_comp_apply {X Y Z : TopCat.{0}} {A : Set X} {B : Set Y} {D : Set Z}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : MapsTo f A B) (hg : MapsTo g B D) (k : ℕ)
    (x : (pair X A).homology (C := ModuleCat.{0} ℝ) (ModuleCat.of ℝ (ULift.{0} ℝ)) k) :
    SSetPair.homologyMap (pairMap g hg) (ModuleCat.of ℝ (ULift.{0} ℝ)) k
        (SSetPair.homologyMap (pairMap f hf) (ModuleCat.of ℝ (ULift.{0} ℝ)) k x) =
      SSetPair.homologyMap (pairMap (f ≫ g) (hg.comp hf)) (ModuleCat.of ℝ (ULift.{0} ℝ)) k x := by
  rw [← ConcreteCategory.comp_apply, ← SSetPair.homologyMap_comp]
  rfl

end PairMapHelpers

local notation "E4" => EuclideanSpace ℝ (Fin 4)

section CanonicalClass

variable {J : Type} {Γ : J → Type} [∀ j, Group (Γ j)] [∀ j, Finite (Γ j)]
  (ρ : ∀ j, Γ j →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ j a, LinearMap.det (ρ j a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ j (a : Γ j) (x : Metric.sphere (0 : E4) 1), ρ j a (x : E4) = x → a = 1)
  {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {K : Set M}
  (e : ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) × Ici (0 : ℝ))
    ≃ₜ ↥((interior K)ᶜ))
  (p : ∀ j, PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4)
    ((orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ) M ∞)
  (hsource : ∀ j, (p j).source = univ ×ˢ Ioi (0 : ℝ))
  (hp : ∀ j z t (ht : 0 < t), p j (z, t) = (e (⟨j, z⟩, ⟨t, ht.le⟩) : M))

/-- **The canonical relative class of a truncation**: the real relative fundamental class
`[K_T, ∂K_T]_ℝ` of the compact smooth domain `K_T` (atlas `Cat T`, orientation induced from `o`),
read in `H₄(K_T, ∂K_T; ℝ)` with `∂K_T` the frontier of `K_T`. -/
def canonicalTruncationClass [Fintype J] (hK : IsCompact K)
    (o : ManifoldOrientation (𝓡 4) M 4)
    (Cat : ∀ T : ℝ, Topology.SmoothBoundaryAtlas (𝓡 4) 4 (exteriorCollarTruncation e T))
    (T : ℝ) :
    (pair (TopCat.of (exteriorCollarTruncation e T)) (truncationBoundary e T)).homology
      (C := ModuleCat.{0} ℝ) (ModuleCat.of ℝ (ULift.{0} ℝ)) (2 * 2) :=
  let _ := (Cat T).toChartedSpace
  let _ := (Cat T).isManifold
  let _ : CompactSpace (exteriorCollarTruncation e T) :=
    isCompact_iff_compactSpace.mp (isCompact_exteriorCollarTruncation hK e T)
  SSetPair.homologyMap (pairMap (𝟙 (TopCat.of (exteriorCollarTruncation e T)))
      (fun x hx => (Topology.mem_boundary_atlas_iff (Cat T) x).mp hx))
    (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1)
    (realRelativeFundamentalClass (n := 3) ((Cat T).orientation o))

include hsource hp in
/-- **The canonical classes are compatible with the collar shift**: discharges the hypothesis
`hc` of `aleSignatureFormula_of_compactAPS`. The collar shift `truncationShift` is homotopic,
through maps of pairs, to the restriction of the smooth orientation-preserving collar
diffeomorphism, which carries `[K_T, ∂K_T]_ℝ` to `[K_{T'}, ∂K_{T'}]_ℝ`. -/
theorem canonicalTruncationClass_shift [Fintype J] (hK : IsCompact K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (o : ManifoldOrientation (𝓡 4) M 4)
    (hpos : ∀ j z t (ht : 0 < t), Orientation.map (Fin 4)
      (((p j).isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (by rw [hsource]; exact ⟨mem_univ _, ht⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
          (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation).orientation
            (z, t)) =
          o.orientation (p j (z, t)))
    (Cat : ∀ T : ℝ, Topology.SmoothBoundaryAtlas (𝓡 4) 4 (exteriorCollarTruncation e T))
    {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') :
    canonicalTruncationClass ρ hdet hfree e hK o Cat T' =
      SSetPair.homologyMap (pairIsoOfHomeomorph (truncationShift e hK.isClosed hzero hT hT')
        (truncationShift_image_boundary e hK.isClosed hzero hT hT')).hom
        (ModuleCat.of ℝ (ULift.{0} ℝ)) (2 * 2) (canonicalTruncationClass ρ hdet hfree e hK o Cat T) := by
  obtain ⟨ψ, Φ, -, hψT, hΦe, hΦK, hΦimg, hΦfr, hΦo⟩ :=
    exists_collarShift_diffeomorph ρ hdet hfree e p hsource hp o hpos hzero hT hT'
  have hKT := isCompact_exteriorCollarTruncation hK e T
  have hKT' := isCompact_exteriorCollarTruncation hK e T'
  let i1 := (Cat T).toChartedSpace
  let i2 := (Cat T).isManifold
  let i3 := (Cat T').toChartedSpace
  let i4 := (Cat T').isManifold
  let i5 : CompactSpace (exteriorCollarTruncation e T) := isCompact_iff_compactSpace.mp hKT
  let i6 : CompactSpace (exteriorCollarTruncation e T') := isCompact_iff_compactSpace.mp hKT'
  have hD := Topology.realRelativeFundamentalClass_restrictDiffeo (Cat T) (Cat T') hKT hKT' o Φ
    hΦo hΦimg
  -- the collar homotopy from the linear collar shift to the profile diffeomorphism
  have ha : 0 < T' / T := div_pos hT' hT
  let g : I × ℝ → ℝ := fun q => (1 - (q.1 : ℝ)) * (T' / T * q.2) + (q.1 : ℝ) * ψ.toHomeomorph q.2
  have hg : ∀ s t, 0 ≤ t → 0 ≤ g (s, t) := fun s t ht =>
    add_nonneg (mul_nonneg (unitInterval.one_minus_nonneg s) (mul_nonneg ha.le ht))
      (mul_nonneg s.2.1 (ψ.map_nonneg ht))
  have hψ0 : ψ.toHomeomorph 0 = 0 := ψ.eq_of_le 0 ψ.δ_pos.le
  have hg0 : ∀ s, g (s, 0) = 0 := fun s => by simp [g, hψ0]
  have hgc : Continuous g := by
    have h1 : Continuous fun q : I × ℝ => ((q.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h1).mul (continuous_const.mul continuous_snd)).add
      (h1.mul (ψ.toHomeomorph.continuous.comp continuous_snd))
  have hgS : ∀ s t, 0 ≤ t → t ≤ T → g (s, t) ≤ T' := by
    intro s t ht htT
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have h1 : T' / T * t ≤ T' := by
      calc T' / T * t ≤ T' / T * T := mul_le_mul_of_nonneg_left htT ha.le
        _ = T' := div_mul_cancel₀ T' hT.ne'
    have h2 : ψ.toHomeomorph t ≤ T' := by
      rw [← hψT]
      exact ψ.strictMono.monotone htT
    have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hs1)
    have h4 := mul_le_mul_of_nonneg_left h2 hs0
    change (1 - (s : ℝ)) * (T' / T * t) + (s : ℝ) * ψ.toHomeomorph t ≤ T'
    nlinarith
  have hgT : ∀ s, g (s, T) = T' := by
    intro s
    change (1 - (s : ℝ)) * (T' / T * T) + (s : ℝ) * ψ.toHomeomorph T = T'
    rw [hψT, div_mul_cancel₀ T' hT.ne']
    ring
  let F : ContinuousMap.Homotopy
      ((truncationShift e hK.isClosed hzero hT hT' :
        C(exteriorCollarTruncation e T, exteriorCollarTruncation e T')))
      (Topology.restrictDiffeo Φ hΦimg) :=
    { toFun := fun q => ⟨collarHomMap e g hg (q.1, q.2.val),
        collarHomMap_mem_truncation e hzero g hg hg0 hgS q.1 q.2.2⟩
      continuous_toFun := ((continuous_collarHomMap e hK.isClosed hzero g hg hg0 hgc).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (by
        change collarHomMap e g hg (0, x.val) = collarScale e (T' / T) ha x.val
        exact collarHomMap_eq_collarScale e g hg 0 (T' / T) ha (fun t => by simp [g]) x.val)
      map_one_left := fun x => Subtype.ext (by
        change collarHomMap e g hg (1, x.val) = Φ x.val
        refine collarHomMap_eq_of_collar e g hg 1 Φ (fun q => ?_) hΦK x.val
        rw [hΦe q]
        exact congrArg (fun q => (e q : M)) (Prod.ext rfl (Subtype.ext (by
          simp [g, collarProfileCoord, collarHomCoord])))) }
  have hsubT : MapsTo (𝟙 (TopCat.of (exteriorCollarTruncation e T)))
      ((𝓡∂ (3 + 1)).boundary (exteriorCollarTruncation e T)) (truncationBoundary e T) :=
    fun x hx => (Topology.mem_boundary_atlas_iff (Cat T) x).mp hx
  have hsubT' : MapsTo (𝟙 (TopCat.of (exteriorCollarTruncation e T')))
      ((𝓡∂ (3 + 1)).boundary (exteriorCollarTruncation e T')) (truncationBoundary e T') :=
    fun x hx => (Topology.mem_boundary_atlas_iff (Cat T') x).mp hx
  have h₀ : MapsTo (TopCat.ofHom ((truncationShift e hK.isClosed hzero hT hT' :
      C(exteriorCollarTruncation e T, exteriorCollarTruncation e T'))))
      ((𝓡∂ (3 + 1)).boundary (exteriorCollarTruncation e T)) (truncationBoundary e T') := by
    intro x hx
    rw [← truncationShift_image_boundary e hK.isClosed hzero hT hT']
    exact mem_image_of_mem _ (hsubT hx)
  have h₁ : MapsTo (TopCat.ofHom (Topology.restrictDiffeo Φ hΦimg))
      ((𝓡∂ (3 + 1)).boundary (exteriorCollarTruncation e T)) (truncationBoundary e T') :=
    fun x hx => hsubT' (Topology.restrictDiffeo_mapsTo_boundary (Cat T) (Cat T') Φ hΦimg hx)
  have hF : ∀ t, ∀ x ∈ (𝓡∂ (3 + 1)).boundary (exteriorCollarTruncation e T),
      F (t, x) ∈ truncationBoundary e T' := fun t x hx =>
    collarHomMap_mem_frontier e hK.isClosed hzero g hg hT hT' hgT t (hsubT hx)
  have hH := ssetPair_homologyMap_eq_of_homotopy
    (TopCat.ofHom ((truncationShift e hK.isClosed hzero hT hT' :
      C(exteriorCollarTruncation e T, exteriorCollarTruncation e T'))))
    (TopCat.ofHom (Topology.restrictDiffeo Φ hΦimg)) h₀ h₁ F hF (3 + 1)
  have hcalc : ∀ y, SSetPair.homologyMap (pairIsoOfHomeomorph
        (truncationShift e hK.isClosed hzero hT hT')
        (truncationShift_image_boundary e hK.isClosed hzero hT hT')).hom
        (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1)
        (SSetPair.homologyMap (pairMap (𝟙 (TopCat.of (exteriorCollarTruncation e T))) hsubT)
          (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1) y) =
      SSetPair.homologyMap (pairMap (𝟙 (TopCat.of (exteriorCollarTruncation e T'))) hsubT')
        (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1)
        (SSetPair.homologyMap (pairMap (TopCat.ofHom (Topology.restrictDiffeo Φ hΦimg))
          (Topology.restrictDiffeo_mapsTo_boundary (Cat T) (Cat T') Φ hΦimg))
          (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1) y) := by
    intro y
    have h₀' : MapsTo (TopCat.ofHom ((truncationShift e hK.isClosed hzero hT hT' :
        C(exteriorCollarTruncation e T, exteriorCollarTruncation e T'))))
        (truncationBoundary e T) (truncationBoundary e T') := by
      intro x hx
      rw [← truncationShift_image_boundary e hK.isClosed hzero hT hT']
      exact mem_image_of_mem _ hx
    have hsh : (pairIsoOfHomeomorph (truncationShift e hK.isClosed hzero hT hT')
        (truncationShift_image_boundary e hK.isClosed hzero hT hT')).hom =
        pairMap (TopCat.ofHom ((truncationShift e hK.isClosed hzero hT hT' :
          C(exteriorCollarTruncation e T, exteriorCollarTruncation e T')))) h₀' := rfl
    rw [hsh, homologyMap_pairMap_comp_apply, homologyMap_pairMap_comp_apply]
    rw [homologyMap_pairMap_congr _ _ _ h₀ (Category.id_comp _),
      homologyMap_pairMap_congr _ _ _ h₁ (Category.comp_id _), hH]
  unfold canonicalTruncationClass
  dsimp only
  rw [hcalc, hD]

end CanonicalClass

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold Module DifferentialGeometry
open MeasureTheory DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators Topology

namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)

section E06Canonical

open IndexTheory.SpectralEta IndexTheory.DeRham DifferentialGeometry.Topology.SingularPair
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

private local instance : NormedAddCommGroup (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

variable {J : Type} [Fintype J] {Γ : J → Type} [∀ j, Group (Γ j)] [∀ j, Finite (Γ j)]
  (ρ : ∀ j, Γ j →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ j a, LinearMap.det (ρ j a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ j (a : Γ j) (x : Metric.sphere (0 : E4) 1), ρ j a (x : E4) = x → a = 1)
  (R₀ : J → ℝ) (hR₀ : ∀ j, 0 ≤ R₀ j)
  {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {K : Set M}
  (e : ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) × Ici (0 : ℝ))
    ≃ₜ ↥((interior K)ᶜ))
  (p : ∀ j, PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4)
    ((orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ) M ∞)
  (hsource : ∀ j, (p j).source = univ ×ˢ Ioi (0 : ℝ))
  (hp : ∀ j z t (ht : 0 < t), p j (z, t) = (e (⟨j, z⟩, ⟨t, ht.le⟩) : M))
  (g : SmoothRiemannianMetric (𝓡 4) M)

local notation "Ext" j => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi (R₀ j)))
  (isOpen_Ioi.preimage continuous_norm))

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **E06 with the canonical relative classes, still assuming the compact APS theorem.** The
same reduction as `aleSignatureFormula_of_compactAPS`, with the class family fixed to the real
relative fundamental classes `c_T = [K_T, ∂K_T]_ℝ` (`canonicalTruncationClass`). The collar-shift
compatibility hypothesis `hc` is no longer assumed: it is `canonicalTruncationClass_shift`.
*The compact APS signature theorem for the truncations remains the hypothesis `hAPS`.* -/
theorem aleSignatureFormula_of_compactAPS_canonical [Nonempty J] (hK : IsCompact K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (o : ManifoldOrientation (𝓡 4) M 4)
    (hpos : ∀ j z t (ht : 0 < t), Orientation.map (Fin 4)
      (((p j).isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (by rw [hsource]; exact ⟨mem_univ _, ht⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
          (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation).orientation
            (z, t)) =
          o.orientation (p j (z, t)))
    {C τ Rdecay : J → ℝ} (hC : ∀ j, 0 ≤ C j) (hτ : ∀ j, 0 < τ j)
    (hdecay : ∀ j (k : ℕ), k ≤ 2 → ∀ x : Ext j, Rdecay j ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen (Ext j) (orthogonalExteriorMetric (ρ j) (hdet j) (hfree j)
          (R₀ j) (hR₀ j) g (p j) (by rw [hsource j])) y -
            (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C j * ‖(x : E4)‖ ^ (-τ j - (k : ℝ)))
    (Cat : ∀ T : ℝ, Topology.SmoothBoundaryAtlas (𝓡 4) 4 (exteriorCollarTruncation e T))
    (hAPS : ∀ᶠ R in atTop,
      let _ : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
      let _ := (Cat (4 * R)).toChartedSpace
      let _ := (Cat (4 * R)).isManifold
      let _ : CompactSpace (exteriorCollarTruncation e (4 * R)) :=
        isCompact_iff_compactSpace.mp (isCompact_exteriorCollarTruncation hK e (4 * R))
      let _ : CompactSpace (BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e (4 * R))) :=
        isCompact_iff_compactSpace.mp
          (((𝓡∂ 4).isClosed_boundary (M := exteriorCollarTruncation e (4 * R)) (n := ∞)
            (by simp)).isCompact)
      (truncationSignature ρ hdet hfree e (4 * R)
          (canonicalTruncationClass ρ hdet hfree e hK o Cat (4 * R)) : ℂ) =
        ((∫ x in exteriorCollarTruncation e (4 * R), metricSignatureDensity4
            (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) o x
            ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M)
              (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) : ℝ) : ℂ) -
          etaEven (inducedMetric ((Cat (4 * R)).inducedMetric
              (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)))
            (boundaryOrientation ((Cat (4 * R)).inducedMetric
              (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R))
              ((Cat (4 * R)).orientation o)))
    (hm : ∀ j, MellinConvergent (signedHeatTrace (evenSigEigenvalue
      (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
      (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation)) ((0 + 1) / 2)) :
    let _ : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    ∀ T₀ : ℝ, 0 < T₀ →
      (truncationSignature ρ hdet hfree e T₀
          (canonicalTruncationClass ρ hdet hfree e hK o Cat T₀) : ℂ) +
          ∑ j, etaEven (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
            (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation =
        ((∫ x, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g : ℝ) :
          ℂ) :=
  aleSignatureFormula_of_compactAPS ρ hdet hfree R₀ hR₀ e p hsource hp g hK hzero o hpos hC hτ
    hdecay (canonicalTruncationClass ρ hdet hfree e hK o Cat)
    (fun _ _ hT hT' => canonicalTruncationClass_shift ρ hdet hfree e p hsource hp hK hzero o hpos
      Cat hT hT') Cat hAPS hm

end E06Canonical

end IndexTheory
