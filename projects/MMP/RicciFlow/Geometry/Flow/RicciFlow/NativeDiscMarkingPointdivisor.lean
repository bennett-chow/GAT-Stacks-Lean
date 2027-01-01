/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcartier
import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic

/-! # The global discrepancy equation and Cartier pullback -/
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

/-- The resolution divisor K and local equations d of the Cartier multiple on the source.
The same field pullback acts on the order equation and the formula for the density. -/
def nativeDiscPointDivisor {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (n : ℕ) {δ : Type*} [Fintype δ] (D₀ : δ → M.Opens) (r : Y → δ → ℝ) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y) (W : Ω → ℝ) : Prop :=
  ∃ (ℓ : ℕ) (z : δ → M) (K : AlgebraicCycle M ℤ) (U : X → X.Opens) (d : X → X.functionField),
    0 < ℓ ∧ Function.Injective z ∧
    (∀ i, Order.coheight (z i) = 1 ∧ (D₀ i : Set M) = (closure {z i})ᶜ) ∧
    (∀ j, j ∈ U j ∧ d j ≠ 0) ∧
    (∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x) ∧
  ∀ e : X.functionField →+* M.functionField,
    (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
      e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
        algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) →
    (∀ x : M, Order.coheight x = 1 →
      (ℓ : ℝ) * K x = (Scheme.ord (X := M) (e (d (p₀ x))) x : ℝ) +
        ℓ * ∑ i, Set.indicator {z i} (fun _ => α i) x) ∧
  ∀ p : Y, ∃ (V : M.Opens) (I : Finset δ) (s : δ → Γ(M, V))
      (A C : Y → ℝ) (H : δ → Y → ℝ),
    ∃ (hv : m p ∈ V) (t : Fin n → Γ(M, V)) (k : δ → Fin n),
    Set.InjOn k (I : Set δ) ∧ (∀ i ∈ I, s i = t (k i)) ∧
    RingHom.ker (ε p) = Ideal.span (Set.range fun i => M.presheaf.germ V (m p) hv (t i)) ∧
    ∃ (hV : IsAffineOpen V) (hI : ∀ i, z i ∈ V ↔ i ∈ I),
    (∀ i : I, s i ≠ 0 ∧
      (hV.primeIdealOf ⟨z i, (hI i).mpr i.property⟩).asIdeal = Ideal.span {s i}) ∧
    (∀ i ∉ I, s i = 1) ∧
    ∃ (f : M.functionField) (j : X), f ≠ 0 ∧ V ≤ p₀ ⁻¹ᵁ U j ∧
      (∀ x ∈ V, Order.coheight x = 1 → Scheme.ord (X := M) f x = K x) ∧
      (∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ A y ∧ 0 < A y ∧
        ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ C y ∧ 0 < C y ∧
        ∀ i, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (H i) y ∧ 0 < H i y) ∧
      ∀ᶠ y in 𝓝 p, ∀ hy : m y ∈ V,
        let ev := (ε y).comp (M.presheaf.germ V (m y) hy).hom
        (∀ i, r y i = H i y * ‖ev (s i)‖ ^ 2) ∧
        ∀ hy' : y ∈ Ω, ∀ a : M.presheaf.stalk (m y),
          algebraMap (M.presheaf.stalk (m y)) M.functionField a = f ^ ℓ / e (d j) →
          W ⟨y, hy'⟩ = A y * (‖ε y a‖ ^ 2 / C y) ^ (1 / (ℓ : ℝ))

/-- Pullback of transition units preserves the orders, also over the exceptional locus. -/
def nativeDiscMarkingPointdivisorContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) (n : ℕ) {δ : Type*} [Fintype δ]
    (D₀ : δ → M.Opens) (r : Y → δ → ℝ) (α : δ → ℝ) (Ω : TopologicalSpace.Opens Y)
    (W : Ω → ℝ) {X : Scheme.{0}} [IsIntegral X] (p : M ⟶ X),
    ∀ O : X.Opens, Nonempty O → IsIso (p ∣_ O) →
    nativeDiscPointDivisor p F m ε n D₀ r α Ω W →
      nativeDiscPointCartier F m ε n D₀ r α Ω W

variable {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]

private lemma field_on_stalks (p : M ⟶ X) (O : X.Opens) (hO : Nonempty O)
    (hi : IsIso (p ∣_ O)) :
    ∃ e : X.functionField →+* M.functionField,
      ∀ x : M, ∀ a : X.presheaf.stalk (p x),
        e (algebraMap (X.presheaf.stalk (p x)) X.functionField a) =
          algebraMap (M.presheaf.stalk x) M.functionField (p.stalkMap x a) := by
  obtain ⟨e, he⟩ := native_disc_graph_field p O hO hi
  refine ⟨e.symm.toRingHom, ?_⟩
  intro x a
  obtain ⟨U, hx, t, rfl⟩ := X.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨p x, hx⟩⟩
  have : Nonempty (p ⁻¹ᵁ U) := ⟨⟨x, hx⟩⟩
  rw [X.algebraMap_germ_eq_germToFunctionField, p.germ_stalkMap_apply]
  refine Eq.trans ?_ (M.algebraMap_germ_eq_germToFunctionField
    (U := p ⁻¹ᵁ U) (x := x) hx (p.app U t)).symm
  apply e.injective
  change e (e.symm _) = _
  rw [RingEquiv.apply_symm_apply]
  simpa [Scheme.Hom.appLE] using (he U (p ⁻¹ᵁ U) le_rfl t).symm

private lemma transition_order [IsLocallyNoetherian M] (p : M ⟶ X)
    (e : X.functionField →+* M.functionField)
    (he : ∀ x : M, ∀ a : X.presheaf.stalk (p x),
      e (algebraMap (X.presheaf.stalk (p x)) X.functionField a) =
        algebraMap (M.presheaf.stalk x) M.functionField (p.stalkMap x a))
    (x : M) (hx : Order.coheight x = 1) (d g : X.functionField) (hg : g ≠ 0)
    (a : X.presheaf.stalk (p x)) (ha : IsUnit a)
    (hd : d = algebraMap (X.presheaf.stalk (p x)) X.functionField a * g) :
    Scheme.ord (X := M) (e d) x = Scheme.ord (X := M) (e g) x := by
  have : Ring.KrullDimLE 1 (M.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  have hu := ha.map (p.stalkMap x).hom
  have hn := (hu.map (algebraMap (M.presheaf.stalk x) M.functionField)).ne_zero
  have ho := (Scheme.ord_eq_iff (X := M) hx hn (n := 0)).mpr (Ring.ordFrac_of_isUnit hu)
  rw [hd, map_mul, he, Scheme.ord_mul hn ((map_ne_zero_iff e e.injective).mpr hg), ho, zero_add]

/-- Pull back one Cartier equation on the whole chart. Evaluate the exceptional divisor at
every codimension one point before taking the associated real orders. -/
theorem native_disc_marking_pointdivisor : nativeDiscMarkingPointdivisorContract := by
  intro M _ _ F _ _ Y _ _ m ε n δ _ D₀ r α Ω W X _ p O hO hi h
  obtain ⟨ℓ, z, K, U, d, hℓ, hz, hd, hu, ht, H⟩ := h
  obtain ⟨e, he⟩ := field_on_stalks p O hO hi
  obtain ⟨hdisc, hl⟩ := H e he
  refine ⟨ℓ, z, hℓ, hz, hd, ?_⟩
  intro y
  obtain ⟨V, I, s, A, C, B, hv, t, k, hk, hst, hgen, hV, hI, hs, h₁,
    f, j, hf, hj, hK, hsm, hw⟩ := hl y
  have hloc (x : M) (hx : x ∈ V) (hc : Order.coheight x = 1) :
      (ℓ : ℝ) * Scheme.ord (X := M) f x = (Scheme.ord (X := M) (e (d j)) x : ℝ) +
        ℓ * ∑ i, Set.indicator {z i} (fun _ => α i) x := by
    obtain ⟨a, ha, had⟩ := ht j (p x) (hj hx)
    rw [hK x hx hc, transition_order p e he x hc _ _ (hu (p x)).2 a ha had]
    exact hdisc x hc
  refine ⟨V, I, s, A, C, B, hv, t, k, hk, hst, hgen, hV, hI, hs, h₁, f, e (d j), hf,
    (map_ne_zero_iff e e.injective).mpr (hu j).2, ?_, ?_, hsm, hw⟩
  · intro x hx hc hne
    have h := hloc x hx hc
    have hs₀ : ∑ i, Set.indicator {z i} (fun _ => α i) x = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact Set.indicator_of_notMem (show x ∉ ({z i} : Set M) from hne i) _
    rw [hs₀, mul_zero, add_zero] at h
    exact_mod_cast h
  intro i
  have h := hloc (z i) ((hI i).mpr i.property) (hd i).1
  rw [Finset.sum_eq_single i.val] at h
  · simpa using h
  · intro j _ hj
    exact Set.indicator_of_notMem (show z i ∉ ({z j} : Set M) from
      fun h => hj (hz (Set.mem_singleton_iff.mp h).symm)) _
  · simp

end DifferentialGeometry.PDE.RicciFlow
end
