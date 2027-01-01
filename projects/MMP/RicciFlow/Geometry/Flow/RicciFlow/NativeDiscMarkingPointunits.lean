/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointparameters

/-! # Independent Hermitian frames of the reduced divisors -/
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

/-- The metric on each reduced component is given in its own frame. The crossing
parameters are chosen separately in the original local ring. -/
def nativeDiscPointUnits {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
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
    (∀ i, ∀ p : Y, ∃ (R : M.Opens) (hp : m p ∈ R) (s : Γ(M, R)) (H : Y → ℝ),
      (∀ hi : z i ⤳ m p, Ideal.comap (M.presheaf.stalkSpecializes hi).hom
        (IsLocalRing.maximalIdeal (M.presheaf.stalk (z i))) =
          Ideal.span {M.presheaf.germ R (m p) hp s}) ∧
      (¬ z i ⤳ m p → IsUnit (M.presheaf.germ R (m p) hp s)) ∧
      ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ H y ∧ 0 < H y ∧
        ∀ hy : m y ∈ R, r y i = H y * ‖ε y (M.presheaf.germ R (m y) hy s)‖ ^ 2) ∧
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
    ∃ (L : M.Opens) (f : M.functionField) (j : X) (A C : Y → ℝ),
      m p ∈ L ∧ p₀ (m p) ∈ U j ∧ f ≠ 0 ∧
      (∀ x ∈ L, Order.coheight x = 1 → Scheme.ord (X := M) f x = K x) ∧
      ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ A y ∧ 0 < A y ∧
        ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ C y ∧ 0 < C y ∧
        ∀ hy' : y ∈ Ω, ∀ a : M.presheaf.stalk (m y),
          algebraMap (M.presheaf.stalk (m y)) M.functionField a = f ^ ℓ / e (d j) →
          W ⟨y, hy'⟩ = A y * (‖ε y a‖ ^ 2 / C y) ^ (1 / (ℓ : ℝ))

/-- Absorb the units relating the given local frames to the crossing parameters. -/
def nativeDiscMarkingPointunitsContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (n : ℕ) {δ : Type*} [Fintype δ]
    (D₀ : δ → M.Opens) (r : Y → δ → ℝ) (α : δ → ℝ) (Ω : TopologicalSpace.Opens Y)
    (W : Ω → ℝ) {X : Scheme.{0}} [IsIntegral X] (p : M ⟶ X),
    nativeDiscPointSections F m ε →
    nativeDiscPointUnits p F m ε n D₀ r α Ω W →
      nativeDiscPointSNC p F m ε n D₀ r α Ω W

open private section_weight from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointprime

variable {M : Scheme.{0}} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
  {m : Y → M} {ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ}

private lemma unit_weight (hs : nativeDiscPointSections F m ε)
    (p : Y) (U : M.Opens) (hu : m p ∈ U) (w : Γ(M, U))
    (hw : IsUnit (M.presheaf.germ U (m p) hu w)) :
    ∃ B : Y → ℝ, ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ B y ∧ 0 < B y ∧
      ∀ hy : m y ∈ U, B y = ‖ε y (M.presheaf.germ U (m y) hy w)‖ ^ 2 := by
  obtain ⟨f, hf, he⟩ := hs.1.2 U p hu
  have hn : f p w ≠ 0 := by rw [he p hu]; exact (hw.map (ε p)).ne_zero
  refine ⟨fun y => ‖f y w‖ ^ 2, ?_⟩
  filter_upwards [hs.1.1.continuousAt (U.isOpen.mem_nhds hu), (hf w).eventually_ne hn]
    with y hy hy'
  have hd := hs.2 U y hy w (fun z => f z w) (Eventually.of_forall fun z hz => he z hz w)
  exact ⟨section_weight _ _ hd, pow_pos (norm_pos_iff.mpr hy') _, fun h => by rw [he y h]⟩

private lemma germ_product [IsIntegral M] {R V U : M.Opens} {x : M}
    (hr : x ∈ R) (hv : x ∈ V) (hu : x ∈ U) (s : Γ(M, R)) (a : Γ(M, V)) (w : Γ(M, U))
    (he : M.presheaf.germ R x hr s = M.presheaf.germ V x hv a * M.presheaf.germ U x hu w)
    (y : M) (hyr : y ∈ R) (hyv : y ∈ V) (hyu : y ∈ U) :
    M.presheaf.germ R y hyr s = M.presheaf.germ V y hyv a * M.presheaf.germ U y hyu w := by
  let L := R ⊓ V ⊓ U
  have lr : L ≤ R := inf_le_left.trans inf_le_left
  have lv : L ≤ V := inf_le_left.trans inf_le_right
  have lu : L ≤ U := inf_le_right
  have h : M.presheaf.map (homOfLE lr).op s =
      M.presheaf.map (homOfLE lv).op a * M.presheaf.map (homOfLE lu).op w := by
    have hx : x ∈ L := ⟨⟨hr, hv⟩, hu⟩
    apply germ_injective_of_isIntegral M x hx
    rw [map_mul, M.presheaf.germ_res_apply (homOfLE lr) x hx s,
      M.presheaf.germ_res_apply (homOfLE lv) x hx a, M.presheaf.germ_res_apply (homOfLE lu) x hx w]
    exact he
  have hy : y ∈ L := ⟨⟨hyr, hyv⟩, hyu⟩
  have h' := congrArg (M.presheaf.germ L y hy) h
  rw [map_mul, M.presheaf.germ_res_apply (homOfLE lr) y hy s,
    M.presheaf.germ_res_apply (homOfLE lv) y hy a,
    M.presheaf.germ_res_apply (homOfLE lu) y hy w] at h'
  exact h'

private lemma change_radius [IsIntegral M] (hs : nativeDiscPointSections F m ε)
    (p : Y) (R : M.Opens) (hp : m p ∈ R) (s : Γ(M, R)) (H r : Y → ℝ)
    (hr : ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ H y ∧ 0 < H y ∧
      ∀ hy : m y ∈ R, r y = H y * ‖ε y (M.presheaf.germ R (m y) hy s)‖ ^ 2)
    (V : M.Opens) (hv : m p ∈ V) (a : Γ(M, V))
    (ha : Associated (M.presheaf.germ V (m p) hv a) (M.presheaf.germ R (m p) hp s)) :
    ∃ B : Y → ℝ, ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ B y ∧ 0 < B y ∧
      ∀ hy : m y ∈ V, r y = B y * ‖ε y (M.presheaf.germ V (m y) hy a)‖ ^ 2 := by
  obtain ⟨u, he⟩ := ha
  obtain ⟨U, hu, w, hw⟩ := M.presheaf.exists_germ_eq (u : M.presheaf.stalk (m p))
  obtain ⟨B, hb⟩ := unit_weight hs p U hu w (by rw [hw]; exact u.isUnit)
  refine ⟨fun y => H y * B y, ?_⟩
  filter_upwards [hr, hb, hs.1.1.continuousAt (U.isOpen.mem_nhds hu),
    hs.1.1.continuousAt (R.isOpen.mem_nhds hp)] with y h₀ h₁ hyu hyr
  refine ⟨h₀.1.mul h₁.1, mul_pos h₀.2.1 h₁.2.1, ?_⟩
  intro hyv
  rw [h₀.2.2 hyr, h₁.2.2 hyu, germ_product hp hv hu s a w (by rw [hw, he]) _ hyr hyv hyu,
    map_mul, norm_mul, mul_pow, mul_left_comm, mul_comm]

/-- Compare the chosen parameters with the independently trivialized reduced sections.
On a missing branch use the constant section one as the new representative. -/
theorem native_disc_marking_pointunits : nativeDiscMarkingPointunitsContract := by
  intro M _ _ F _ _ Y _ _ m ε n δ _ D₀ r α Ω W X _ p hs h
  obtain ⟨ℓ, z, K, U, d, hℓ, hz, hd, hu, ht, hr, H⟩ := h
  refine ⟨ℓ, z, K, U, d, hℓ, hz, hd, hu, ht, ?_⟩
  intro e he
  obtain ⟨hdisc, hl⟩ := H e he
  refine ⟨hdisc, ?_⟩
  intro y
  obtain ⟨t, k, hgen, hk, hparam, hrest⟩ := hl y
  refine ⟨t, k, hgen, hk, hparam, ?_, hrest⟩
  intro i
  obtain ⟨R, hp, s, A, h₀, h₁, hA⟩ := hr i y
  by_cases hi : z i ⤳ m y
  · obtain ⟨V, hv, a, ha⟩ := M.presheaf.exists_germ_eq (t (k i))
    have hu := Ideal.span_singleton_eq_span_singleton.mp
      ((hparam i hi).symm.trans (h₀ hi))
    rw [← ha] at hu
    obtain ⟨B, hb⟩ := change_radius hs y R hp s A (fun x => r x i) hA V hv a hu
    exact ⟨V, hv, a, B, fun _ => ha, fun hn => (hn hi).elim, hb⟩
  have hu : Associated (M.presheaf.germ R (m y) hp 1) (M.presheaf.germ R (m y) hp s) := by
    rw [map_one]
    exact ⟨(h₁ hi).unit, by simp⟩
  obtain ⟨B, hb⟩ := change_radius hs y R hp s A (fun x => r x i) hA R hp 1 hu
  exact ⟨R, hp, 1, B, fun h => (hi h).elim, fun _ => rfl, hb⟩

end DifferentialGeometry.PDE.RicciFlow
end
