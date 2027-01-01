/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcoframe
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # The common rational canonical form in the function field -/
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

/-- Write the rational top form in a basis of the function field differentials.
On the regular carrier its density is tested in nonsingular algebraic coordinates
without reference to the resolution. The resolution uses the same rational form. -/
def nativeDiscPointFieldFrame {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (D : V → ℝ) : Prop :=
  let m := fun y => P y (IsLocalRing.closedPoint ℂ)
  let zV := fun v => rV v (IsLocalRing.closedPoint ℂ)
  let I := Fin (Module.finrank ℂ F)
  letI : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars sX)).toAlgebra
  ∃ (Q : Module.Basis I X.functionField (KaehlerDifferential ℂ X.functionField))
      (a : X.functionField) (e : X.functionField ≃+* M.functionField)
      (E : Module.Basis I ℂ F) (ℓ : ℕ)
      (K : AlgebraicCycle M ℤ) (U : X → X.Opens) (d : X → X.functionField) (H : X → V → ℝ),
    let R := fun t : I → X.functionField =>
      a / Q.det (fun i => KaehlerDifferential.D ℂ X.functionField (t i))
    a ≠ 0 ∧ 0 < ℓ ∧
    (∀ j, j ∈ U j ∧ d j ≠ 0) ∧
    (∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x) ∧
    (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
      e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
        algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) ∧
    (∀ x : M, Order.coheight x = 1 →
      (ℓ : ℝ) * K x = (Scheme.ord (X := M) (e (d (p₀ x))) x : ℝ) +
        ℓ * ∑ i, Set.indicator {z i} (fun _ => α i) x) ∧
    (∀ j v, zV v ∈ U j →
      (∀ᶠ w in 𝓝 v, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (H j) w) ∧
      (∀ u w : TangentSpace 𝓘(ℝ, F) v, χ v ![u, w] = 2 * localDdc (H j) v u w) ∧
      ∀ (W : X.Opens) (hW : zV v ∈ W) (s : I → Γ(X, W)) (ψ : V → I → ℂ),
        (∀ᶠ v' in 𝓝 v, ∃ hv : zV v' ∈ W, ∀ l, ψ v' l =
          nativeDiscPointEvaluation (rV v') (X.presheaf.germ W (zV v') hv (s l))) →
        let A := (Pi.basisFun ℂ I).det.compLinearMap
          (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, I → ℂ) ψ v : F →L[ℂ] (I → ℂ)).toLinearMap
        A ≠ 0 →
        let t := fun i => algebraMap (X.presheaf.stalk (zV v)) X.functionField
          (X.presheaf.germ W (zV v) hW (s i))
        ∀ u : X.presheaf.stalk (zV v), IsUnit u →
          algebraMap (X.presheaf.stalk (zV v)) X.functionField u = R t ^ ℓ / d j →
          let σ := nativeDiscPointEvaluation (rV v) u
          D v = Real.exp (H j v) * (‖σ * A E ^ ℓ‖ ^ 2) ^ (1 / (ℓ : ℝ))) ∧
  ∀ p : Y, ∃ (L : M.Opens) (j : X) (G : Y → ℝ) (b : I → Γ(M, L)) (hp : m p ∈ L),
    let t := fun i => e.symm (algebraMap (M.presheaf.stalk (m p)) M.functionField
      (M.presheaf.germ L (m p) hp (b i)))
    L ≤ p₀ ⁻¹ᵁ U j ∧ R t ≠ 0 ∧
    IsLocalRing.maximalIdeal (M.presheaf.stalk (m p)) =
      Ideal.span (Set.range fun i => M.presheaf.germ L (m p) hp (b i)) ∧
    (∀ x ∈ L, Order.coheight x = 1 → Scheme.ord (X := M) (e (R t)) x = K x) ∧
    ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ G y ∧
      ∀ v, rV v = P y ≫ p₀ → H j v = G y

/-- Pull the coordinate formula through the isomorphism open. Establish
nondegeneracy on a neighborhood, not just on the selected center. -/
def nativeDiscMarkingPointfieldframeContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M] {X : Scheme.{0}} [IsIntegral X]
    (p₀ : M ⟶ X) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ),
    let m := fun y => P y (IsLocalRing.closedPoint ℂ)
    let ε := fun y => nativeDiscPointEvaluation (P y)
    let Ω := nativeDiscPointDomain p₀ m
    ∀ {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X)) (iV : Ω → V) (χ : Form F V 2) (D : V → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ)),
    nativeDiscPointSections F m ε →
    (∀ p, nativeDiscPointParameters m ε (chartAt F p) (chartAt F p p)) →
    (∀ a : ℂ, ∃ c : Γ(M, ⊤), ∀ y, ε y (M.presheaf.germ ⊤ (m y) (by simp) c) = a) →
    nativeDiscPointForward F iV → (∀ x, rV (iV x) = P x.val ≫ p₀) →
    nativeDiscPointSections F (fun v => rV v (IsLocalRing.closedPoint ℂ))
      (fun v => nativeDiscPointEvaluation (rV v)) →
    nativeDiscPointFieldFrame p₀ F P z α sX rV χ D →
    nativeDiscPointCoframe p₀ F P z α Ω rV iV χ D

open private coframe_chart coframe_rank coframe_represent coframe_restrict from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcoframe
open private generator_sections from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgenerators
open private stalk_rank from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalk
open private local_kernel from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointparameters
open private frame_center from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointwedge

variable {M X : Scheme.{0}} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V] [ChartedSpace F Y]
  [IsManifold 𝓘(ℂ, F) ∞ Y] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "IC" => 𝓘(ℂ, F)
local notation "VC" n => 𝓘(ℂ, Fin n → ℂ)

private lemma field_tuple [IsIntegral M] [IsIntegral X] (p : M ⟶ X)
    (e : X.functionField ≃+* M.functionField)
    (he : ∀ x : M, ∀ a : X.presheaf.stalk (p x),
      e (algebraMap (X.presheaf.stalk (p x)) X.functionField a) =
        algebraMap (M.presheaf.stalk x) M.functionField (p.stalkMap x a))
    (x y : M) (L : M.Opens) (hx : x ∈ L) (hy : y ∈ L)
    (W : X.Opens) (hw : p y ∈ W) (b : Γ(M, L)) (s : Γ(X, W))
    (h : p.stalkMap y (X.presheaf.germ W _ hw s) = M.presheaf.germ L y hy b) :
    algebraMap (X.presheaf.stalk (p y)) X.functionField (X.presheaf.germ W _ hw s) =
      e.symm (algebraMap (M.presheaf.stalk x) M.functionField (M.presheaf.germ L x hx b)) := by
  have : Nonempty L := ⟨⟨x, hx⟩⟩
  apply e.injective
  rw [RingEquiv.apply_symm_apply, he, h, M.algebraMap_germ_eq_germToFunctionField,
    M.algebraMap_germ_eq_germToFunctionField]

private lemma field_near [FiniteDimensional ℂ F] {n : ℕ} (hn : Module.finrank ℂ F = n)
    (E : Module.Basis (Fin n) ℂ F) (p : Y) (Z : Y → Fin n → ℂ)
    (hZ : ∀ᶠ y in 𝓝 p, ContMDiffAt IC (VC n) ∞ Z y)
    (hi : LinearIndependent ℂ fun i =>
      (fderiv ℂ ((fun y => Z y i) ∘ (chartAt F p).symm) (chartAt F p p)).toLinearMap) :
    ∀ᶠ y in 𝓝 p, (Pi.basisFun ℂ (Fin n)).det.compLinearMap
      (mfderiv IC (VC n) Z y : F →L[ℂ] (Fin n → ℂ)).toLinearMap ≠ 0 := by
  let c := chartAt F p
  have hp := mem_chart_source F p
  obtain ⟨hder, hb⟩ := coframe_chart E Z p hZ
  have hz' : ContMDiffAt IC (VC n) ∞ Z (c.symm (c p)) := by
    rw [c.left_inv hp]
    exact hZ.self_of_nhds
  have hd : ContDiffAt ℂ ∞ (Z ∘ c.symm) (c p) :=
    contMDiffAt_iff_contDiffAt.mp (hz'.comp (c p)
      ((contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := IC) (n := ∞) p)).contMDiffAt
          (c.open_target.mem_nhds (mem_chart_target F p))))
  let B : Y → F [⋀^Fin n]→ₗ[ℂ] ℂ := fun y => (Pi.basisFun ℂ (Fin n)).det.compLinearMap
    (mfderiv IC (VC n) Z y : F →L[ℂ] (Fin n → ℂ)).toLinearMap
  let R := fun w => (mfderiv IC IC c.symm w : F →L[ℂ] F)
  let b := fun w => B (c.symm w) (R w ∘ E)
  have hB : B p ≠ 0 := by
    unfold B
    rw [hder]
    exact coframe_rank hn _ _ (hd.differentiableAt (by simp)) hi
  have he : b (c p) = B p E := by
    have hR : R (c p) = ContinuousLinearMap.id ℂ F := frame_center p
    unfold b
    rw [hR, c.left_inv hp]
    rfl
  have hne : b (c p) ≠ 0 := he ▸ (AlternatingMap.map_basis_ne_zero_iff E (B p)).mpr hB
  have hbc : ContinuousAt b (c p) := hb.self_of_nhds.continuousAt
  filter_upwards [(c.continuousAt hp).eventually (hbc.eventually_ne hne),
    c.open_source.eventually_mem hp] with y h hy
  intro hy'
  change B y = 0 at hy'
  apply h
  change B (c.symm (c y)) _ = _
  rw [c.left_inv hy, hy', AlternatingMap.zero_apply]

omit [IsManifold 𝓘(ℂ, F) ∞ V] in
private lemma field_detect {Ω : TopologicalSpace.Opens Y} {n : ℕ} (x : Ω)
    (Z : Y → Fin n → ℂ) (hZ : ContMDiffAt IC (VC n) ∞ Z x.val)
    (hn : (Pi.basisFun ℂ (Fin n)).det.compLinearMap
      (mfderiv IC (VC n) Z x.val : F →L[ℂ] (Fin n → ℂ)).toLinearMap ≠ 0)
    (iV : Ω → V) (hi : ContMDiff IC IC ∞ iV)
    (ψ : V → Fin n → ℂ) (hψ : ContMDiffAt IC (VC n) ∞ ψ (iV x))
    (he : (Z ∘ Subtype.val : Ω → Fin n → ℂ) =ᶠ[𝓝 x] ψ ∘ iV) :
    (Pi.basisFun ℂ (Fin n)).det.compLinearMap
      (mfderiv IC (VC n) ψ (iV x) : F →L[ℂ] (Fin n → ℂ)).toLinearMap ≠ 0 := by
  have hd := he.mfderiv_eq (I := IC) (I' := VC n)
  rw [mfderiv_comp x (hψ.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))] at hd
  intro hh
  apply hn
  rw [← coframe_restrict x Z hZ, hd]
  ext t
  exact DFunLike.congr_fun hh ((mfderiv IC IC iV x : F →L[ℂ] F) ∘ t)

/-- Both coordinate systems evaluate the same tuple in the function field.
The regular coordinate test is used only after proving the wedge nonzero. -/
theorem native_disc_marking_pointfieldframe : nativeDiscMarkingPointfieldframeContract := by
  intro M _ _ X _ p₀ F _ _ _ Y _ _ _ P δ _ z α m ε Ω V _ _ _ rV iV χ D sX hs hp hc hfor hi hV h
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars sX)).toAlgebra
  let I := Fin (Module.finrank ℂ F)
  obtain ⟨Q, a, e, E, ℓ, K, U, d, H, -, hℓ, hu, ht, he, hdisc, hreg, hloc⟩ := h
  let R := fun t : I → X.functionField =>
    a / Q.det (fun i => KaehlerDifferential.D ℂ X.functionField (t i))
  refine ⟨E, ℓ, K, U, d, hℓ, hu, ht, ?_⟩
  intro f hf
  have heq : f = e.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := X.presheaf.stalk (p₀ (genericPoint M)))
    exact fun b => (hf _ b).trans (he _ b).symm
  subst f
  refine ⟨hdisc, ?_⟩
  intro p
  obtain ⟨L, j, G, b, hl, hL, hr, hm, hk, hw⟩ := hloc p
  let t := fun i => e.symm (algebraMap (M.presheaf.stalk (m p)) M.functionField
    (M.presheaf.germ L (m p) hl (b i)))
  refine ⟨L, R t, j, G, H j, b, hl, hL, hr, hm, hk, ?_, ?_⟩
  · intro hΩ v
    have hu' : rV v (IsLocalRing.closedPoint ℂ) ∈ U j := by
      rw [show rV v = P p ≫ p₀ from hi ⟨p, hΩ⟩]
      exact hL hl
    exact ⟨(hreg j v hu').1, (hreg j v hu').2.1⟩
  obtain ⟨g, -, hg⟩ := hs.1.2 L p hl
  let Z := fun y i => g y (b i)
  have hz (y) (hy : m y ∈ L) : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, I → ℂ) ∞ Z y :=
    contMDiffAt_pi_space.mpr fun i =>
      hs.2 L y hy (b i) _ (Eventually.of_forall fun t h' => hg t h' _)
  have : IsLocalHom (ε p) := Scheme.isLocalHom_stalkClosedPointTo' (P p)
  have hn := hs.1.1.continuousAt.eventually (L.isOpen.eventually_mem hl)
  have ha := stalk_rank rfl hs p (hp p) hc L hl b ((local_kernel (ε p)).trans hm) g hg
  have hnear := field_near rfl E p Z (hn.mono hz) ha
  filter_upwards [hw, hnear] with y hy hn'
  refine ⟨hy.1, ?_⟩
  intro hy' x
  refine ⟨hy.2 _ (hi x), ?_⟩
  intro hyL W hW s ψ hst hψ
  have hφ := coframe_represent hs.1.1 p₀ Ω x L hyL b W hW s hst g hg
  obtain ⟨hsm, hcomp⟩ := generator_sections p₀ P rV iV hfor.1.continuous hi hV
    x W s ψ (Z ∘ Subtype.val) hψ hφ
  have hA := field_detect x Z (hz y hyL) hn' iV hfor.1 ψ hsm hcomp
  have hu' : rV (iV x) (IsLocalRing.closedPoint ℂ) ∈ U j := by rw [hi x]; exact hL hyL
  have hden := fun h' => (hreg j (iV x) hu').2.2 W h' s ψ hψ hA
  let A := (Pi.basisFun ℂ I).det.compLinearMap
    (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, I → ℂ) ψ (iV x) : F →L[ℂ] (I → ℂ)).toLinearMap
  let prop := fun g : Spec (CommRingCat.of ℂ) ⟶ X =>
    let q := g (IsLocalRing.closedPoint ℂ)
    ∀ h' : q ∈ W, ∀ u : X.presheaf.stalk q, IsUnit u →
      algebraMap (X.presheaf.stalk q) X.functionField u =
        R (fun i => algebraMap (X.presheaf.stalk q) X.functionField
          (X.presheaf.germ W q h' (s i))) ^ ℓ / d j →
      D (iV x) = Real.exp (H j (iV x)) *
        (‖nativeDiscPointEvaluation g u * A E ^ ℓ‖ ^ 2) ^ (1 / (ℓ : ℝ))
  have hden' : prop (P y ≫ p₀) := (congrArg prop (hi x)).mp hden
  intro u hu₀ hu₁
  refine hden' hW u hu₀ ?_
  have ht' : (fun i => algebraMap (X.presheaf.stalk (p₀ (m y))) X.functionField
      (X.presheaf.germ W (p₀ (m y)) hW (s i))) = t :=
    funext fun i => field_tuple p₀ e he _ _ L hl hyL W hW (b i) (s i) (hst i)
  exact hu₁.trans (congrArg (fun q => R q ^ ℓ / d j) ht'.symm)

end DifferentialGeometry.PDE.RicciFlow
end
