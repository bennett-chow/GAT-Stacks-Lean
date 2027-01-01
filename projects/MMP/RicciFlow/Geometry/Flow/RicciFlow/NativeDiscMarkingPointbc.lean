/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointhermitian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Endpoint Bott–Chern classes on the regular carrier -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

open FCapacityReferenceVolumeRicciProof

/-- Smooth Bott–Chern equivalence on the source. The global primitive
is a smooth function in regular coordinates locally at every complex point.
The two-form identity is only on the regular carrier. -/
def nativeDiscPointBC {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of ℂ))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} (P : Y → (Spec (CommRingCat.of ℂ) ⟶ X))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (r : V → (Spec (CommRingCat.of ℂ) ⟶ X)) (A : Form F V 2)
    (H : Y → (Spec (CommRingCat.of ℂ) ⟶ X) → ℝ) : Prop :=
  let x := fun g : Spec (CommRingCat.of ℂ) ⟶ X => g (IsLocalRing.closedPoint ℂ)
  ∃ a : (Spec (CommRingCat.of ℂ) ⟶ X) → ℝ,
    (∀ g, g ≫ s = 𝟙 _ →
      ∃ (O : X.Opens) (n : ℕ) (b : Fin n → Γ(X, O)) (K : Set (Fin n → ℂ))
        (f : (Fin n → ℂ) → ℝ) (hg : x g ∈ O),
        let Z := fun t (ht : x t ∈ O) i =>
          nativeDiscPointEvaluation t (X.presheaf.germ O (x t) ht (b i))
        IsOpen K ∧ Z g hg ∈ K ∧ ContDiffAt ℝ ∞ f (Z g hg) ∧
          ∀ t, t ≫ s = 𝟙 _ → ∀ ht : x t ∈ O, Z t ht ∈ K → a t = f (Z t ht)) ∧
    ∀ p v, r v = P p →
      (∀ᶠ w in 𝓝 v, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (H p ∘ r) w) ∧
      ∀ u w : TangentSpace 𝓘(ℝ, F) v,
        A v ![u, w] + localDdc (a ∘ r) v u w = localDdc (H p ∘ r) v u w

/-- The primitive extends smoothly over the whole resolution. The
comparison on its isomorphism open uses the original regular form. -/
def nativeDiscMarkingPointbcContract : Prop :=
  ∀ {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of ℂ))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] (P : Y → (Spec (CommRingCat.of ℂ) ⟶ X))
    {V : Type*} [TopologicalSpace V] [T2Space V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (r : V → (Spec (CommRingCat.of ℂ) ⟶ X)) (A : Form F V 2)
    (H : Y → (Spec (CommRingCat.of ℂ) ⟶ X) → ℝ)
    (Ω : TopologicalSpace.Opens Y) (j : Ω → V) (hj : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ j)
    (c : Y → OpenPartialHomeomorph Y F) (U : Y → Set F) (G : Y → F → ℝ) (C : Form F Y 2),
    (∀ y, P y ≫ s = 𝟙 _) → (∀ v, r v ≫ s = 𝟙 _) → (∀ x, r (j x) = P x.val) →
    nativeDiscPointSections F (fun y => P y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (P y)) →
    nativeDiscPointSections F (fun v => r v (IsLocalRing.closedPoint ℂ))
      (fun v => nativeDiscPointEvaluation (r v)) →
    (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y ∧ p ∈ (c p).source) →
    (∀ p, c p p ∈ U p) → (∀ p z, G p z = H p (P ((c p).symm z))) →
    nativeDiscPointBackground c U G C → nativeDiscPointBC s P r A H →
    nativeDiscPointEquivalent Ω
      (DifferentialForm.pullback j (SchwarzPotential.contMDiff_real_of_complex hj) A)
      (DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C)

open private smooth_extension from RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTest
open private forms_ext from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointforms
open private pluri_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpluri

variable {X : Scheme.{0}} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V] [ChartedSpace F Y]

local notation "IC" => 𝓘(ℂ, F)
local notation "II" => 𝓘(ℝ, F)

private lemma bc_ambient (s : X ⟶ Spec (CommRingCat.of ℂ))
    (a : (Spec (CommRingCat.of ℂ) ⟶ X) → ℝ) (P : Y → (Spec (CommRingCat.of ℂ) ⟶ X))
    (hp : ∀ y, P y ≫ s = 𝟙 _)
    (hs : nativeDiscPointSections F (fun y => P y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (P y))) :
    let x := fun g : Spec (CommRingCat.of ℂ) ⟶ X => g (IsLocalRing.closedPoint ℂ)
    (∀ g, g ≫ s = 𝟙 _ →
      ∃ (O : X.Opens) (n : ℕ) (b : Fin n → Γ(X, O)) (K : Set (Fin n → ℂ))
        (f : (Fin n → ℂ) → ℝ) (hg : x g ∈ O),
        let Z := fun t (ht : x t ∈ O) i =>
          nativeDiscPointEvaluation t (X.presheaf.germ O (x t) ht (b i))
        IsOpen K ∧ Z g hg ∈ K ∧ ContDiffAt ℝ ∞ f (Z g hg) ∧
          ∀ t, t ≫ s = 𝟙 _ → ∀ ht : x t ∈ O, Z t ht ∈ K → a t = f (Z t ht)) →
    ContMDiff II 𝓘(ℝ) ∞ (a ∘ P) := by
  intro x h y
  obtain ⟨O, n, b, K, f, hy, ho, hk, hd, he⟩ := h (P y) (hp y)
  obtain ⟨g, -, hg⟩ := hs.1.2 O y hy
  let Z := fun w i => g w (b i)
  have hZ : ContMDiffAt IC 𝓘(ℂ, Fin n → ℂ) ∞ Z y :=
    contMDiffAt_pi_space.mpr fun i => hs.2 O y hy (b i) _
      (Eventually.of_forall fun t ht => hg t ht _)
  have hr : ContMDiffAt II 𝓘(ℝ, Fin n → ℂ) ∞ Z y := by
    rw [contMDiffAt_iff] at hZ ⊢
    refine ⟨hZ.1, ?_⟩
    simpa only [mfld_simps] using hZ.2.restrict_scalars ℝ
  have hq (t) (ht : x (P t) ∈ O) : Z t = fun i =>
      nativeDiscPointEvaluation (P t) (X.presheaf.germ O (x (P t)) ht (b i)) :=
    funext fun i => hg t ht (b i)
  have hk' : Z y ∈ K := (hq y hy).symm ▸ hk
  have hd' : ContDiffAt ℝ ∞ f (Z y) := (hq y hy).symm ▸ hd
  apply (hd'.contMDiffAt.comp y hr).congr_of_eventuallyEq
  filter_upwards [hs.1.1.continuousAt.eventually (O.isOpen.eventually_mem hy),
    hr.continuousAt.eventually (ho.eventually_mem hk')] with t ht hK
  change a (P t) = f (Z t)
  rw [hq t ht] at hK ⊢
  exact he _ (hp t) ht hK

variable [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ Y] [T2Space Y]
  [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V] [T2Space V]

omit [IsManifold 𝓘(ℂ, F) ∞ V] [T2Space V] in
private lemma bc_regular {Ω : TopologicalSpace.Opens Y} (j : Ω → V)
    (hj : ContMDiff IC IC ∞ j) (H : V → ℝ) (B : Y → ℝ) (x : Ω)
    (he : H ∘ j = B ∘ (Subtype.val : Ω → Y))
    (hs : ∀ᶠ w in 𝓝 (j x), ContMDiffAt II 𝓘(ℝ) ∞ H w) :
    ∃ L : C^∞⟮II, Y; ℝ⟯, ⇑L =ᶠ[𝓝 x.val] B := by
  have hr := SchwarzPotential.contMDiff_real_of_complex hj
  have hb : ∀ᶠ y in 𝓝 x, ContMDiffAt II 𝓘(ℝ) ∞ B y.val := by
    filter_upwards [hj.continuous.continuousAt.eventually hs] with y hy
    have h := hy.comp y (hr y)
    rw [he] at h
    exact contMDiffAt_subtype_iff.mp h
  obtain ⟨O, hO, ho, hx⟩ := _root_.mem_nhds_iff.mp hb
  obtain ⟨L, hl⟩ := smooth_extension (isCompact_singleton (x := x.val))
    (Ω.isOpen.isOpenMap_subtype_val O ho) (singleton_subset_iff.mpr ⟨x, hx, rfl⟩) B
    (by rintro _ ⟨y, hy, rfl⟩; exact hO hy)
  exact ⟨L, hl _ rfl⟩

omit [T2Space Y] in
private lemma bc_background (c : Y → OpenPartialHomeomorph Y F) (U : Y → Set F)
    (G : Y → F → ℝ) (C : Form F Y 2) (hC : nativeDiscPointBackground c U G C)
    (p : Y) (hc : c p ∈ IsManifold.maximalAtlas IC ∞ Y) (hp : p ∈ (c p).source)
    (hu : c p p ∈ U p) (L : C^∞⟮II, Y; ℝ⟯) (hl : G p =ᶠ[𝓝 (c p p)] ⇑L ∘ (c p).symm) :
    C p = manifoldDdc J L L.contMDiff p := by
  apply forms_ext _ _ hC.1.2 (isReal11_manifoldDdc L.contMDiff) (c p) hc p hp
  intro w
  exact (hC.2.1 p _ hu w).symm.trans ((native_disc_intrinsic_levi L _ _ _
    (contMDiffAt_symm_of_mem_maximalAtlas hc ((c p).map_source hp)) hl).2 w)

private lemma bc_transport {U : Type*} [TopologicalSpace U] [ChartedSpace F U]
    [IsManifold 𝓘(ℂ, F) ∞ U] (j : U → V) (hj : ContMDiff IC IC ∞ j)
    (x : U) (G : U → ℝ) (H : V → ℝ)
    (hH : ∀ᶠ y in 𝓝 (j x), ContMDiffAt II 𝓘(ℝ) ∞ H y)
    (he : H ∘ j =ᶠ[𝓝 x] G) (u w : TangentSpace II x) :
    localDdc H (j x) (mfderiv II II j x u) (mfderiv II II j x w) = localDdc G x u w := by
  obtain ⟨O, hs, ho, hx⟩ := _root_.mem_nhds_iff.mp hH
  obtain ⟨L, hL⟩ := smooth_extension (isCompact_singleton (x := j x)) ho
    (singleton_subset_iff.mpr hx) H (fun y hy => hs hy)
  have hl := hL (j x) rfl
  have hr := SchwarzPotential.contMDiff_real_of_complex hj
  have hd := pullback_manifoldDdc J J hr
    (fun y v => canonicalRealTangentJ_mfderiv (hj.mdifferentiable (by simp) y) v) L.contMDiff
  rw [← localDdc_congr hl, ← manifoldDdc_eq_localDdc L L.contMDiff,
    ← pluri_pair j hr, hd, manifoldDdc_eq_localDdc,
    localDdc_congr ((hl.comp_tendsto (hj.continuous.continuousAt)).trans he)]

/-- Carry the smooth scalar through every exceptional center and compare the
two Levi forms on the isomorphism open by functoriality in both maps. -/
theorem native_disc_marking_pointbc : nativeDiscMarkingPointbcContract := by
  intro X s F _ _ _ Y _ _ _ _ P V _ _ _ _ r A H Ω j hj c U G C
    hP hr hi hsy hsv hc hu hG hC h
  obtain ⟨a, ha, hb⟩ := h
  have hay := bc_ambient s a P hP hsy ha
  have hav := bc_ambient s a r hr hsv ha
  let R : C^∞⟮𝓘(ℝ, F), Y; ℝ⟯ := ⟨a ∘ P, hay⟩
  refine ⟨R, ?_⟩
  apply ContMDiffSection.ext
  intro x
  obtain ⟨hH, hslot⟩ := hb x.val (j x) (hi x)
  have he (b : (Spec (CommRingCat.of ℂ) ⟶ X) → ℝ) :
      (b ∘ r) ∘ j = (b ∘ P) ∘ (Subtype.val : Ω → Y) :=
    funext fun z => congrArg b (hi z)
  obtain ⟨L, hL⟩ := bc_regular j hj (H x.val ∘ r) (H x.val ∘ P) x (he _) hH
  let d := c x.val
  have hp : x.val ∈ d.source := (hc x.val).2
  have ht : Tendsto d.symm (𝓝 (d x.val)) (𝓝 x.val) := by
    simpa only [d.left_inv hp] using (d.continuousAt_symm (d.map_source hp)).tendsto
  have hlev : G x.val =ᶠ[𝓝 (d x.val)] ⇑L ∘ d.symm :=
    (EventuallyEq.of_eq (funext (hG x.val))).trans (hL.symm.comp_tendsto ht)
  have hcmp := bc_background c U G C hC x.val (hc x.val).1 hp (hu x.val) L hlev
  let i := (Subtype.val : Ω → Y)
  have hi' : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ i := contMDiff_subtype_val
  have htrans : (H x.val ∘ r) ∘ j =ᶠ[𝓝 x] ⇑L ∘ i :=
    (EventuallyEq.of_eq (he _)).trans (hL.symm.comp_tendsto hi'.continuous.continuousAt)
  have hpair (u w : TangentSpace 𝓘(ℝ, F) x) :
      (DifferentialForm.pullback j (SchwarzPotential.contMDiff_real_of_complex hj) A +
        nativeDiscPointShift Ω R) x ![u, w] =
      DifferentialForm.pullback i contMDiff_subtype_val C x ![u, w] := by
    change DifferentialForm.pullback j (SchwarzPotential.contMDiff_real_of_complex hj)
      A x ![u, w] + nativeDiscPointShift Ω R x ![u, w] = _
    have ha' := bc_transport j hj x (⇑R ∘ i) (a ∘ r) (Eventually.of_forall hav)
      (EventuallyEq.of_eq (he a)) u w
    have hb' := bc_transport j hj x _ _ hH htrans u w
    have hc' := bc_transport i hi' x (⇑L ∘ i) L (Eventually.of_forall L.contMDiff)
      EventuallyEq.rfl u w
    rw [pluri_pair, pluri_pair, nativeDiscPointShift, manifoldDdc_eq_localDdc]
    exact ((congrArg (_ + ·) ha'.symm).trans ((hslot _ _).trans hb')).trans
      (hc'.symm.trans ((manifoldDdc_eq_localDdc L L.contMDiff _ _ _).symm.trans
        (congrArg (fun B => B ![mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x u,
          mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x w]) hcmp.symm)))
  ext t
  have hv : ![t 0, t 1] = t := by funext l; fin_cases l <;> rfl
  simpa only [hv] using hpair (t 0) (t 1)

end DifferentialGeometry.PDE.RicciFlow
end
