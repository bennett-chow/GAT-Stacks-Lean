/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointbc
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Reconstruct the resolution cycle from orders through each center -/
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

open Classical in
/-- Test the discrepancy on primes through the center using the coefficient of
the same rational top form in a system of regular parameters in the stalk. -/
def nativeDiscPointOrders {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*}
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
      (U : X → X.Opens) (d : X → X.functionField)
      (C : ℝ) (N : X → ℕ) (b : ∀ j, Fin (N j) → Γ(X, U j))
      (h : ∀ j, (Fin (N j) → ℂ) → ℝ),
    let x := fun g : Spec (CommRingCat.of ℂ) ⟶ X => g (IsLocalRing.closedPoint ℂ)
    let q := fun j g (hg : x g ∈ U j) i =>
      nativeDiscPointEvaluation g (X.presheaf.germ (U j) (x g) hg (b j i))
    let S := fun j g => if hg : x g ∈ U j then h j (q j g hg) else 1
    let R := fun t : I → X.functionField =>
      a / Q.det (fun i => KaehlerDifferential.D ℂ X.functionField (t i))
    0 < C ∧
    (∀ j g, g ≫ sX = 𝟙 _ → ∀ hg : x g ∈ U j,
      ContDiffAt ℝ ∞ (h j) (q j g hg) ∧ 0 < h j (q j g hg)) ∧
    a ≠ 0 ∧ 0 < ℓ ∧
    (∀ j, j ∈ U j ∧ d j ≠ 0) ∧
    (∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x) ∧
    (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
      e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
        algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) ∧
    (∀ j v, zV v ∈ U j →
      (∀ u w : TangentSpace 𝓘(ℝ, F) v, χ v ![u, w] =
        (-2 / (ℓ : ℝ)) * localDdc (fun v' => Real.log (S j (rV v'))) v u w) ∧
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
          D v = C * (‖σ * A E ^ ℓ‖ ^ 2 / S j (rV v)) ^ (1 / (ℓ : ℝ))) ∧
  ∀ p : Y, ∃ b : I → M.presheaf.stalk (m p),
    let t := fun i => e.symm (algebraMap (M.presheaf.stalk (m p)) M.functionField (b i))
    IsLocalRing.maximalIdeal (M.presheaf.stalk (m p)) = Ideal.span (Set.range b) ∧
    R t ≠ 0 ∧ ∀ x : M, x ⤳ m p → Order.coheight x = 1 →
      (ℓ : ℝ) * Scheme.ord (X := M) (e (R t)) x =
        (Scheme.ord (X := M) (e (d (p₀ (m p)))) x : ℝ) +
          ℓ * ∑ i, Set.indicator {z i} (fun _ => α i) x

/-- Produce a locally finite integral cycle and actual neighborhoods of
all resolution centers, with a common representative of each parameter tuple. -/
def nativeDiscMarkingPointordersContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M] [CompactSpace M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X)) (χ : Form F V 2) (D : V → ℝ),
    (∀ x : M, ∃ p, x ⤳ P p (IsLocalRing.closedPoint ℂ)) →
    nativeDiscPointOrders p₀ F P z α sX rV χ D →
    nativeDiscPointHermitian p₀ F P z α sX rV χ D

open private center_inter from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointparameters
open private transition_order from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdivisor

variable {M : Scheme.{0}}

private lemma orders_avoid (y : M) (S : Set M) (hs : S.Finite) :
    ∃ W : M.Opens, y ∈ W ∧ ∀ x ∈ W, x ∈ S → x ⤳ y := by
  classical
  have := hs.to_subtype
  let B (x : S) : M.Opens :=
    if x.val ⤳ y then ⊤ else ⟨(closure {x.val})ᶜ, isClosed_closure.isOpen_compl⟩
  have hy (x : S) : y ∈ B x := by
    by_cases h : x.val ⤳ y
    · simp [B, h]
    simp only [B, ite_eq_right h]
    exact fun h' => h (specializes_iff_mem_closure.mpr h')
  refine ⟨⨅ x, B x, center_inter B hy, ?_⟩
  intro x hx h
  have hx' : x ∈ B ⟨x, h⟩ := iInf_le B ⟨x, h⟩ hx
  by_contra hn
  simp only [B, ite_eq_right hn] at hx'
  exact hx' (subset_closure (mem_singleton x))

variable [IsIntegral M] [IsLocallyNoetherian M] [CompactSpace M]

private lemma orders_finite (f : M.functionField) (hf : f ≠ 0) :
    (Function.support (Scheme.ord (X := M) f)).Finite := by
  let : AlgebraicGeometry.IsNoetherian M := ⟨⟩
  obtain ⟨U, -, a, hn, rfl, ha⟩ := exists_isUnit_germ_eq M f hf
  let Z := (U : Set M)ᶜ
  have hc : IsClosed Z := U.isOpen.isClosed_compl
  have : QuasiSober Z := hc.isClosedEmbedding_subtypeVal.quasiSober
  have hz : closure Z ≠ Set.univ := by
    rw [hc.closure_eq]
    obtain ⟨x⟩ := hn
    exact fun h => (show x.val ∈ Z from h.symm ▸ mem_univ x.val) x.property
  refine (TopologicalSpace.NoetherianSpace.finite_coheight_one_of_closure_ne_univ hz).subset ?_
  intro x hx
  exact ⟨fun hu => hx (Scheme.ord_of_isUnit ha hu),
    by_contra fun h => hx (Scheme.ord_eq_zero_of_coheight_neq_one h _)⟩

private lemma orders_cycle {Y : Type*} (m : Y → M) (hm : ∀ x, ∃ p, x ⤳ m p)
    (f : Y → M.functionField) (hf : ∀ p, f p ≠ 0)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (G : M → ℝ) (hs : LocallyFiniteSupport G)
    (h : ∀ p, ∀ x : M, x ⤳ m p → Order.coheight x = 1 →
      (ℓ : ℝ) * Scheme.ord (X := M) (f p) x = G x) :
    ∃ K : AlgebraicCycle M ℤ, (∀ x : M, Order.coheight x = 1 → (ℓ : ℝ) * K x = G x) ∧
      ∀ p, ∃ W : M.Opens, m p ∈ W ∧
        ∀ x ∈ W, Order.coheight x = 1 → Scheme.ord (X := M) (f p) x = K x := by
  classical
  choose i hi using hm
  let k := fun x : M => Scheme.ord (X := M) (f (i x)) x
  have hk (x : M) (hx : Order.coheight x = 1) : (ℓ : ℝ) * k x = G x := h _ _ (hi x) hx
  have hl : (ℓ : ℝ) ≠ 0 := by positivity
  have he (p : Y) (x : M) (hp : x ⤳ m p) (hx : Order.coheight x = 1) :
      Scheme.ord (X := M) (f p) x = k x := by
    exact_mod_cast mul_left_cancel₀ hl ((h p x hp hx).trans (hk x hx).symm)
  have hs' : Function.support k ⊆ Function.support G := by
    intro x hx
    have hc : Order.coheight x = 1 := Classical.byContradiction fun hn =>
      hx (Scheme.ord_eq_zero_of_coheight_neq_one hn _)
    intro hg
    exact hx (Int.cast_eq_zero.mp ((mul_eq_zero.mp ((hk x hc).trans hg)).resolve_left hl))
  let K : AlgebraicCycle M ℤ := ⟨k, Set.subset_univ _, fun x _ => by
    obtain ⟨t, ht, hfin⟩ := hs x
    exact ⟨t, ht, hfin.subset (fun _ h => ⟨h.1, hs' h.2⟩)⟩⟩
  refine ⟨K, hk, ?_⟩
  intro p
  obtain ⟨t, ht, hfin⟩ := hs (m p)
  obtain ⟨U, hU, ho, hu⟩ := _root_.mem_nhds_iff.mp ht
  obtain ⟨W, hw, hw'⟩ := orders_avoid (m p) _
    ((orders_finite (f p) (hf p)).union hfin)
  refine ⟨W ⊓ ⟨U, ho⟩, ⟨hw, hu⟩, ?_⟩
  intro x hx hc
  by_cases hp : x ⤳ m p
  · exact he p x hp hc
  have hn := mt (hw' x hx.1) hp
  have hz : Scheme.ord (X := M) (f p) x = 0 :=
    Classical.byContradiction fun h => hn (.inl h)
  have hz' : k x = 0 := Classical.byContradiction fun h => hn (.inr ⟨hU hx.2, hs' h⟩)
  exact hz.trans hz'.symm

private lemma orders_cartier {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (e : X.functionField ≃+* M.functionField) (U : X → X.Opens) (d : X → X.functionField)
    (hu : ∀ j, j ∈ U j ∧ d j ≠ 0)
    (ht : ∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x)
    (he : ∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
      e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
        algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    {Y : Type*} (m : Y → M) (hm : ∀ x, ∃ p, x ⤳ m p)
    (f : Y → M.functionField) (hf : ∀ p, f p ≠ 0) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (h : ∀ p, ∀ x : M, x ⤳ m p → Order.coheight x = 1 →
      (ℓ : ℝ) * Scheme.ord (X := M) (f p) x =
        (Scheme.ord (X := M) (e (d (p₀ (m p)))) x : ℝ) +
          ℓ * ∑ i, Set.indicator {z i} (fun _ => α i) x) :
    ∃ K : AlgebraicCycle M ℤ, (∀ x : M, Order.coheight x = 1 →
      (ℓ : ℝ) * K x = (Scheme.ord (X := M) (e (d (p₀ x))) x : ℝ) +
        ℓ * ∑ i, Set.indicator {z i} (fun _ => α i) x) ∧
      ∀ p, ∃ W : M.Opens, m p ∈ W ∧
        ∀ x ∈ W, Order.coheight x = 1 → Scheme.ord (X := M) (f p) x = K x := by
  let G := fun x : M => (Scheme.ord (X := M) (e (d (p₀ x))) x : ℝ) +
    ℓ * ∑ i, Set.indicator {z i} (fun _ => α i) x
  have ho (j : X) (x : M) (hx : p₀ x ∈ U j) :
      Scheme.ord (X := M) (e (d j)) x = Scheme.ord (X := M) (e (d (p₀ x))) x := by
    by_cases hc : Order.coheight x = 1
    · obtain ⟨u, h₁, h₂⟩ := ht j _ hx
      exact transition_order p₀ e.toRingHom he x hc _ _ (hu _).2 u h₁ h₂
    rw [Scheme.ord_eq_zero_of_coheight_neq_one hc, Scheme.ord_eq_zero_of_coheight_neq_one hc]
  refine orders_cycle m hm f hf ℓ hℓ G ?_ ?_
  · intro y
    let j := p₀ y
    let W := p₀ ⁻¹ᵁ U j
    have hw : y ∈ W := (hu j).1
    refine ⟨W, W.isOpen.mem_nhds hw, ?_⟩
    have hn := (map_ne_zero_iff e e.injective).mpr (hu j).2
    refine ((orders_finite _ hn).union (Set.finite_range z)).subset ?_
    rintro x ⟨hx, hne⟩
    by_cases hz : x ∈ Set.range z
    · exact Or.inr hz
    refine Or.inl ?_
    intro hzero
    have ha (i : δ) : x ∉ ({z i} : Set M) := fun he => hz ⟨i, (mem_singleton_iff.mp he).symm⟩
    apply hne
    dsimp only [G]
    rw [← ho j x hx, hzero, Finset.sum_eq_zero (fun i _ => indicator_of_notMem (ha i) _)]
    simp
  · intro p x hx hc
    have hw := hx.mem_open (p₀ ⁻¹ᵁ U (p₀ (m p))).isOpen
      (show m p ∈ p₀ ⁻¹ᵁ U (p₀ (m p)) from (hu _).1)
    rw [h p x hx hc, ho _ _ hw]

/-- Choose the cycle once on the scheme. Shrink only after the coefficients
are fixed, then realize the same stalk parameters by sections. -/
theorem native_disc_marking_pointorders : nativeDiscMarkingPointordersContract := by
  classical
  intro M _ _ _ X _ p₀ F _ _ _ Y P δ _ z α sX V _ _ _ rV χ D hm h
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars sX)).toAlgebra
  let I := Fin (Module.finrank ℂ F)
  let m := fun y => P y (IsLocalRing.closedPoint ℂ)
  obtain ⟨Q, a, e, E, ℓ, U, d, C, N, b, B, hc, hB, ha, hℓ, hu, ht, he, hreg, hloc⟩ := h
  let R := fun t : I → X.functionField =>
    a / Q.det (fun i => KaehlerDifferential.D ℂ X.functionField (t i))
  choose t hpar hn hord using hloc
  let w := fun p i => e.symm (algebraMap (M.presheaf.stalk (m p)) M.functionField (t p i))
  let f := fun p => e (R (w p))
  have hf (p : Y) : f p ≠ 0 := (map_ne_zero_iff e e.injective).mpr (hn p)
  obtain ⟨K, hK, hW⟩ := orders_cartier p₀ e U d hu ht he z α m hm f hf ℓ hℓ hord
  refine ⟨Q, a, e, E, ℓ, K, U, d, C, N, b, B, hc, hB, ha, hℓ, hu, ht, he, hK, hreg, ?_⟩
  intro p
  choose T ht' c hrep using fun i => M.presheaf.exists_germ_eq (t p i)
  obtain ⟨W, hw, hw'⟩ := hW p
  let j := p₀ (m p)
  let L := (p₀ ⁻¹ᵁ U j) ⊓ (W ⊓ ⨅ i, T i)
  have hl : m p ∈ L := ⟨(hu j).1, hw, center_inter T ht'⟩
  have hT (i) : L ≤ T i := inf_le_right.trans (inf_le_right.trans (iInf_le T i))
  let b' := fun i => M.presheaf.map (homOfLE (hT i)).op (c i)
  have hg (i) : M.presheaf.germ L (m p) hl (b' i) = t p i :=
    (M.presheaf.germ_res_apply (homOfLE (hT i)) _ hl (c i)).trans (hrep i)
  let w' := fun i => e.symm (algebraMap (M.presheaf.stalk (m p)) M.functionField
    (M.presheaf.germ L (m p) hl (b' i)))
  have heq : w' = w p := by
    funext i
    dsimp only [w', w]
    rw [hg]
  refine ⟨L, j, b', hl, inf_le_left, ?_, ?_, ?_⟩
  · change R w' ≠ 0
    rw [heq]
    exact hn p
  · rw [show (fun i => M.presheaf.germ L (m p) hl (b' i)) = t p from funext hg]
    exact hpar p
  · intro x hx hcod
    change Scheme.ord (X := M) (e (R w')) x = K x
    rw [heq]
    exact hw' x hx.2.1 hcod

end DifferentialGeometry.PDE.RicciFlow
end
