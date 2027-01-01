/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointshrink

/-! # Normal crossings in the local ring of each center -/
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

/-- Use only the parameter system of the local ring, with component ideals contracted
from the generic points. The local radii may use separate representatives. -/
def nativeDiscPointSNC {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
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
  ∀ p : Y, ∃ (t : Fin n → M.presheaf.stalk (m p)) (k : δ → Fin n),
    IsLocalRing.maximalIdeal (M.presheaf.stalk (m p)) = Ideal.span (Set.range t) ∧
    Set.InjOn k {i | z i ⤳ m p} ∧
    (∀ i, ∀ hi : z i ⤳ m p, Ideal.comap (M.presheaf.stalkSpecializes hi).hom
      (IsLocalRing.maximalIdeal (M.presheaf.stalk (z i))) = Ideal.span {t (k i)}) ∧
    (∀ i, ∃ (R : M.Opens) (hp : m p ∈ R) (s : Γ(M, R)) (H : Y → ℝ),
      (z i ⤳ m p → M.presheaf.germ R (m p) hp s = t (k i)) ∧
      (¬ z i ⤳ m p → s = 1) ∧
      ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ H y ∧ 0 < H y ∧
        ∀ hy : m y ∈ R, r y i = H y * ‖ε y (M.presheaf.germ R (m y) hy s)‖ ^ 2) ∧
    ∃ (L : M.Opens) (f : M.functionField) (j : X) (A C : Y → ℝ),
      m p ∈ L ∧ p₀ (m p) ∈ U j ∧ f ≠ 0 ∧
      (∀ x ∈ L, Order.coheight x = 1 → Scheme.ord (X := M) f x = K x) ∧
      ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ A y ∧ 0 < A y ∧
        ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ C y ∧ 0 < C y ∧
        ∀ hy' : y ∈ Ω, ∀ a : M.presheaf.stalk (m y),
          algebraMap (M.presheaf.stalk (m y)) M.functionField a = f ^ ℓ / e (d j) →
          W ⟨y, hy'⟩ = A y * (‖ε y a‖ ^ 2 / C y) ^ (1 / (ℓ : ℝ))

/-- Realize the stalk equations on one affine avoiding every absent component. -/
def nativeDiscMarkingPointparametersContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
    (n : ℕ) {δ : Type*} [Fintype δ]
    (D₀ : δ → M.Opens) (r : Y → δ → ℝ) (α : δ → ℝ) (Ω : TopologicalSpace.Opens Y)
    (W : Ω → ℝ) {X : Scheme.{0}} [IsIntegral X] (p : M ⟶ X),
    nativeDiscPointSNC p F m ε n D₀ r α Ω W →
      nativeDiscPointShrink p F m ε n D₀ r α Ω W

variable {M : Scheme.{0}} {V : M.Opens}

private lemma contracted_ideal (hV : IsAffineOpen V) (x y : V) (h : x.val ⤳ y.val) :
    Ideal.map (M.presheaf.germ V y.val y.property).hom (hV.primeIdealOf x).asIdeal =
      Ideal.comap (M.presheaf.stalkSpecializes h).hom
        (IsLocalRing.maximalIdeal (M.presheaf.stalk x.val)) := by
  let J := Ideal.comap (M.presheaf.stalkSpecializes h).hom
    (IsLocalRing.maximalIdeal (M.presheaf.stalk x.val))
  let := M.presheaf.algebra_section_stalk y
  have := hV.isLocalization_stalk y
  have he : J.under Γ(M, V) = (hV.primeIdealOf x).asIdeal := by
    ext a
    change M.presheaf.stalkSpecializes h (M.presheaf.germ V y.val y.property a) ∈
      IsLocalRing.maximalIdeal (M.presheaf.stalk x.val) ↔ _
    rw [← ConcreteCategory.comp_apply, M.presheaf.germ_stalkSpecializes,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← M.mem_basicOpen a _ x.property,
      (native_disc_scheme_graph (𝟙 M)).1 V hV x, not_not]
  rw [← he]
  exact IsLocalization.map_under (hV.primeIdealOf y).asIdeal.primeCompl
    (M.presheaf.stalk y.val) J

private lemma local_kernel {R : Type} [CommRing R] [IsLocalRing R]
    (e : R →+* ℂ) [IsLocalHom e] : RingHom.ker e = IsLocalRing.maximalIdeal R := by
  ext a
  rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    ← isUnit_map_iff e, isUnit_iff_ne_zero, not_not]

private lemma center_inter {x : M} {ι : Type*} [Finite ι] (f : ι → M.Opens)
    (h : ∀ i, x ∈ f i) : x ∈ (⨅ i, f i : M.Opens) := by
  change x ∈ ((⨅ i, f i : M.Opens) : Set M)
  rw [TopologicalSpace.Opens.coe_iInf]
  exact Set.mem_iInter.mpr h

private lemma common_open {δ : Type*} [Finite δ] (x : M) (z : δ → M)
    (D₀ : δ → M.Opens) (hd : ∀ i, (D₀ i : Set M) = (closure {z i})ᶜ)
    (R : δ → M.Opens) (hr : ∀ i, x ∈ R i)
    {n : ℕ} (T : Fin n → M.Opens) (ht : ∀ j, x ∈ T j)
    (L : M.Opens) (hl : x ∈ L) :
    ∃ V : M.Opens, IsAffineOpen V ∧ x ∈ V ∧ V ≤ L ∧
      (∀ i, V ≤ R i) ∧ (∀ j, V ≤ T j) ∧ ∀ i, z i ∈ V ↔ z i ⤳ x := by
  classical
  let B (i : δ) : M.Opens := if z i ⤳ x then ⊤ else D₀ i
  have hb (i) : x ∈ B i := by
    by_cases hi : z i ⤳ x
    · simp [B, hi]
    rw [show B i = D₀ i by simp [B, hi]]
    change x ∈ (D₀ i : Set M)
    rwa [hd, Set.mem_compl_iff, ← specializes_iff_mem_closure]
  let W := L ⊓ ((⨅ i, R i) ⊓ ((⨅ j, T j) ⊓ (⨅ i, B i)))
  have hx : x ∈ W := ⟨hl, center_inter R hr, center_inter T ht, center_inter B hb⟩
  obtain ⟨V, hV, hv, hvw⟩ := exists_isAffineOpen_mem_and_subset hx
  have hle : V ≤ W := hvw
  have hr' : V ≤ ⨅ i, R i := hle.trans (inf_le_right.trans inf_le_left)
  have ht' : V ≤ ⨅ i, T i := hle.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
  have hb' : V ≤ ⨅ i, B i := hle.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))
  refine ⟨V, hV, hv, hle.trans inf_le_left, fun i => hr'.trans (iInf_le R i),
    fun i => ht'.trans (iInf_le T i), ?_⟩
  intro i
  refine ⟨?_, fun h => h.mem_open V.isOpen hv⟩
  intro hi
  by_contra hn
  have hbi : z i ∈ B i := (hb'.trans (iInf_le B i)) hi
  rw [show B i = D₀ i by simp [B, hn]] at hbi
  change z i ∈ (D₀ i : Set M) at hbi
  rw [hd] at hbi
  exact hbi (subset_closure (Set.mem_singleton _))

/-- Represent arbitrary stalk parameters and the metric sections on one and the same
affine. Only the components specializing to the center are retained. -/
theorem native_disc_marking_pointparameters : nativeDiscMarkingPointparametersContract := by
  classical
  intro M _ _ F _ _ Y _ _ m ε _ n δ _ D₀ r α Ω W X _ p h
  obtain ⟨ℓ, z, K, U, d, hℓ, hz, hd, hu, ht, H⟩ := h
  refine ⟨ℓ, z, K, U, d, hℓ, hz, hd, hu, ht, ?_⟩
  intro e he
  obtain ⟨hdisc, hl⟩ := H e he
  refine ⟨hdisc, ?_⟩
  intro y
  obtain ⟨t, k, hgen, hk, hs, hr, L, f, j, A, C, hy, hj, hf, hK, hw⟩ := hl y
  choose R hp a B heq h₁ hb using hr
  choose T ht' b hrep using fun i => M.presheaf.exists_germ_eq (t i)
  obtain ⟨V, hV, hv, hL, hR, hT, hact⟩ := common_open (m y) z D₀ (fun i => (hd i).2)
    R hp T ht' (L ⊓ p ⁻¹ᵁ U j) ⟨hy, hj⟩
  let I := Finset.univ.filter (fun i => z i ⤳ m y)
  have hI (i) : z i ∈ V ↔ i ∈ I := by simp [I, hact]
  have hi (i) : i ∈ I ↔ z i ⤳ m y := by simp [I]
  let s (i) := M.presheaf.map (homOfLE (hR i)).op (a i)
  let t' (i) := M.presheaf.map (homOfLE (hT i)).op (b i)
  have hs' (i) (hx : i ∈ I) : M.presheaf.germ V (m y) hv (s i) = t (k i) :=
    (M.presheaf.germ_res_apply (homOfLE (hR i)) _ hv (a i)).trans (heq i ((hi i).mp hx))
  have ht'' (i) : M.presheaf.germ V (m y) hv (t' i) = t i :=
    (M.presheaf.germ_res_apply (homOfLE (hT i)) _ hv (b i)).trans (hrep i)
  refine ⟨V, I, s, A, C, B, hv, t', k,
    hk.mono (fun i hx => (hi i).mp hx), ?_, ?_, hV, hI, ?_, ?_, f, j, hf,
    hL.trans inf_le_right, fun x hx => hK x ((hL hx).1), ?_, ?_⟩
  · intro i hx
    exact germ_injective_of_isIntegral M _ hv ((hs' i hx).trans (ht'' (k i)).symm)
  · rw [local_kernel, hgen, show (fun i => M.presheaf.germ V (m y) hv (t' i)) = t from
      funext ht'']
  · intro i
    have hsp := (hi i).mp i.property
    constructor
    · change m y ∉ (D₀ i : Set M)
      rw [(hd i).2, Set.notMem_compl_iff]
      exact specializes_iff_mem_closure.mp hsp
    rw [contracted_ideal hV ⟨z i, (hI i).mpr i.property⟩ ⟨m y, hv⟩ hsp, hs' i i.property]
    exact hs i hsp
  · intro i hx
    dsimp only [s]
    rw [h₁ i (mt (hi i).mpr hx), map_one]
  · filter_upwards [hw, eventually_all.mpr hb] with x hx hB
    exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, fun i => ⟨(hB i).1, (hB i).2.1⟩⟩
  filter_upwards [hw, eventually_all.mpr hb] with x hx hB
  intro hxV
  refine ⟨?_, hx.2.2.2.2⟩
  intro i
  change r x i = B i x * ‖ε x (M.presheaf.germ V (m x) hxV (s i))‖ ^ 2
  dsimp only [s]
  rw [M.presheaf.germ_res_apply]
  exact (hB i).2.2 (hR i hxV)

end DifferentialGeometry.PDE.RicciFlow
end
