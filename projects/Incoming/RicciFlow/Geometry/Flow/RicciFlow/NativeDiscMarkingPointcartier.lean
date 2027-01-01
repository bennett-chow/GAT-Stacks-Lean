/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointrational
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! # Extending the rational quotient from codimension one -/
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

/-- The discrepancy equation on the affine opens and the physical value of the
adapted density evaluated on any germ representing the indicated rational function. -/
def nativeDiscPointCartier {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (n : ℕ) {δ : Type*} (D₀ : δ → M.Opens) (r : Y → δ → ℝ) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y) (W : Ω → ℝ) : Prop :=
  ∃ (ℓ : ℕ) (z : δ → M), 0 < ℓ ∧ Function.Injective z ∧
    (∀ i, Order.coheight (z i) = 1 ∧ (D₀ i : Set M) = (closure {z i})ᶜ) ∧
  ∀ p : Y, ∃ (V : M.Opens) (I : Finset δ) (s : δ → Γ(M, V))
      (A C : Y → ℝ) (H : δ → Y → ℝ),
    ∃ (hv : m p ∈ V) (t : Fin n → Γ(M, V)) (k : δ → Fin n),
    Set.InjOn k (I : Set δ) ∧ (∀ i ∈ I, s i = t (k i)) ∧
    RingHom.ker (ε p) = Ideal.span (Set.range fun i => M.presheaf.germ V (m p) hv (t i)) ∧
    ∃ (hV : IsAffineOpen V) (hI : ∀ i, z i ∈ V ↔ i ∈ I),
    (∀ i : I, s i ≠ 0 ∧
      (hV.primeIdealOf ⟨z i, (hI i).mpr i.property⟩).asIdeal = Ideal.span {s i}) ∧
    (∀ i ∉ I, s i = 1) ∧
    ∃ f h : M.functionField, f ≠ 0 ∧ h ≠ 0 ∧
      (∀ x ∈ V, Order.coheight x = 1 → (∀ i, x ≠ z i) →
        (ℓ : ℤ) * Scheme.ord (X := M) f x = Scheme.ord (X := M) h x) ∧
      (∀ i : I, (ℓ : ℝ) * Scheme.ord (X := M) f (z i) =
        (Scheme.ord (X := M) h (z i) : ℝ) + ℓ * α i) ∧
      (∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ A y ∧ 0 < A y ∧
        ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ C y ∧ 0 < C y ∧
        ∀ i, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (H i) y ∧ 0 < H i y) ∧
      ∀ᶠ y in 𝓝 p, ∀ hy : m y ∈ V,
        let ev := (ε y).comp (M.presheaf.germ V (m y) hy).hom
        (∀ i, r y i = H i y * ‖ev (s i)‖ ^ 2) ∧
        ∀ hy' : y ∈ Ω, ∀ a : M.presheaf.stalk (m y),
          algebraMap (M.presheaf.stalk (m y)) M.functionField a = f ^ ℓ / h →
          W ⟨y, hy'⟩ = A y * (‖ε y a‖ ^ 2 / C y) ^ (1 / (ℓ : ℝ))

/-- The isomorphism locus is normal. There the quotient with zero divisor is a unit. -/
def nativeDiscMarkingPointcartierContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) (n : ℕ) {δ : Type*}
    (D₀ : δ → M.Opens) (r : Y → δ → ℝ) (α : δ → ℝ) (Ω : TopologicalSpace.Opens Y)
    (W : Ω → ℝ) {X : Scheme.{0}} (p : M ⟶ X),
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    (∀ t : M, (∀ i, t ∈ D₀ i) ↔ ∃ O : X.Opens, p t ∈ O ∧ IsIso (p ∣_ O)) →
    nativeDiscPointCartier F m ε n D₀ r α Ω W →
      nativeDiscPointRational F m ε n D₀ r α Ω W

open private clear_row entry_outside from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRowIdeal
open private original_iso from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse
open private point_complement from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointrational

private lemma pole_prime (A K : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K] (u : K)
    (h : ¬ ∃ a : A, algebraMap A K a = u) :
    ∃ (P : Ideal A) (g d : A), P.IsPrime ∧ P.height = 1 ∧
      g ∈ P ∧ g ≠ 0 ∧ d ∉ P ∧ algebraMap A K d = algebraMap A K g * u := by
  let x : Unit → K := fun _ => u
  let J := nativeDiscDenominators A x
  have hn : J ≠ ⊤ := by
    intro ht
    have h₁ : (1 : A) ∈ J := ht.symm ▸ Submodule.mem_top
    obtain ⟨b, hb⟩ := Submodule.mem_colon.mp h₁ (x ()) (Set.mem_range_self ())
    have he : algebraMap A K b = (1 : A) • u := hb
    exact h ⟨b, he.trans (one_smul A u)⟩
  obtain ⟨⟨P, hP⟩⟩ := J.nonempty_minimalPrimes hn
  have hp : P.IsPrime := hP.1.1
  obtain ⟨a, ha, ha'⟩ := clear_row A x
  obtain ⟨t, ht, ht'⟩ := entry_outside A x P hP a (hP.1.2 ha) ha'
  have hex : ∃ g ∈ J, ∃ d ∉ P, algebraMap A K d = g • u := by
    by_contra hc
    have hle : nativeDiscEntryIdeal A x ≤ P := by
      apply Ideal.span_le.mpr
      rintro d ⟨g, hg, i, hd⟩
      by_contra hd'
      exact hc ⟨g, hg, d, hd', hd⟩
    exact ht' (hle ht)
  obtain ⟨g, hg, d, hd, he⟩ := hex
  rw [Algebra.smul_def] at he
  have hmin : P ∈ (Ideal.span {g}).minimalPrimes := by
    refine ⟨⟨hp, (Ideal.span_singleton_le_iff_mem P).mpr (hP.1.2 hg)⟩, ?_⟩
    intro Q hQ hQP
    refine hP.2 ⟨hQ.1, ?_⟩ hQP
    intro b hb
    obtain ⟨c, hc⟩ := Submodule.mem_colon.mp hb (x ()) (Set.mem_range_self ())
    have hc' : algebraMap A K c = b • u := hc
    have heq : b * d = g * c := by
      apply IsFractionRing.injective A K
      rw [map_mul, map_mul, he, hc', Algebra.smul_def, mul_left_comm]
    apply (hQ.1.mem_or_mem (show b * d ∈ Q from ?_)).resolve_right (fun e => hd (hQP e))
    rw [heq]
    exact Q.mul_mem_right c ((Ideal.span_singleton_le_iff_mem Q).mp hQ.2)
  have hg' : g ≠ 0 := by
    rintro rfl
    rw [_root_.map_zero, zero_mul] at he
    have hd₀ := (map_eq_zero_iff _ (IsFractionRing.injective A K)).mp he
    exact hd (hd₀.symm ▸ P.zero_mem)
  refine ⟨P, g, d, hp, le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin) ?_,
    hP.1.2 hg, hg', hd, he⟩
  rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
  exact fun hbot => ha' (Ideal.mem_bot.mp (hbot ▸ hP.1.2 ha))

variable {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M] {V : M.Opens}

private lemma ord_zero_test (R K : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Ring.KrullDimLE 1 R] [Field K] [Algebra R K] [IsFractionRing R K]
    (a : R) (ha : a ≠ 0) (ho : Ring.ordFrac R (algebraMap R K a) = 1) : IsUnit a := by
  have hn := mem_nonZeroDivisors_of_ne_zero ha
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hn)
  rw [Ring.ordFrac_eq_ord R ha, Ring.ordMonoidWithZeroHom_eq_coe R hn hm.symm] at ho
  change WithZero.exp (m : ℤ) = 1 at ho
  have he : m = 0 := by simpa using ho
  subst m
  rw [Nat.cast_zero] at hm
  exact Ideal.span_singleton_eq_top.mp
    (Ideal.Quotient.subsingleton_iff.mp (Module.length_eq_zero_iff.mp hm.symm))

private lemma vanishing_test [Nonempty V] (hV : IsAffineOpen V) (x : V)
    (hx : Order.coheight x.val = 1) (a : Γ(M, V)) (ha : a ≠ 0) :
    Scheme.ord (X := M) (M.germToFunctionField V a) x.val = 0 ↔
      a ∉ (hV.primeIdealOf x).asIdeal := by
  have hn : M.germToFunctionField V a ≠ 0 :=
    (map_ne_zero_iff (M.germToFunctionField V).hom (M.germToFunctionField_injective V)).mpr ha
  rw [Scheme.ord_eq_iff hx hn, ← M.algebraMap_germ_eq_germToFunctionField x.property,
    ← (native_disc_scheme_graph (𝟙 M)).1 V hV x a, M.mem_basicOpen a x.val x.property]
  let R := M.presheaf.stalk x.val
  have : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hx.le
  let f := (M.presheaf.germ V x.val x.property).hom
  have hi : Function.Injective f := germ_injective_of_isIntegral M _ x.property
  exact ⟨ord_zero_test R M.functionField (f a) ((map_ne_zero_iff f hi).mpr ha),
    fun h => Ring.ordFrac_of_isUnit h⟩

private lemma regular_of_no_divisor [Nonempty V] (hV : IsAffineOpen V)
    [IsIntegrallyClosed Γ(M, V)] (u : M.functionField) (hu : u ≠ 0)
    (ho : ∀ x ∈ V, Order.coheight x = 1 → Scheme.ord (X := M) u x = 0) :
    ∃ a : Γ(M, V), M.germToFunctionField V a = u := by
  have := functionField_isFractionRing_of_isAffineOpen M V hV
  have : IsNoetherianRing Γ(M, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  by_contra h
  obtain ⟨P, g, d, hP, hh, hg, hg', hd, he⟩ := pole_prime Γ(M, V) M.functionField u h
  let q : Spec Γ(M, V) := ⟨P, hP⟩
  let x : V := hV.isoSpec.inv q
  have hx : hV.primeIdealOf x = q :=
    (Scheme.Hom.comp_apply hV.isoSpec.inv hV.isoSpec.hom q).symm.trans
      (congrArg (fun f : Spec Γ(M, V) ⟶ Spec Γ(M, V) => f q) hV.isoSpec.inv_hom_id)
  have h₁ : Order.coheight x.val = 1 := by
    rw [← hV.fromSpec_primeIdealOf x, hx]
    exact (coheight_eq_of_isOpenImmersion (x := q) hV.fromSpec).trans
      ((idealHeight_eq_coheight _ q).symm.trans hh)
  have hd' : d ≠ 0 := by rintro rfl; exact hd P.zero_mem
  have hod := (vanishing_test hV x h₁ d hd').mpr (by rw [hx]; exact hd)
  have hne : M.germToFunctionField V g ≠ 0 :=
    (map_ne_zero_iff (M.germToFunctionField V).hom (M.germToFunctionField_injective V)).mpr hg'
  change M.germToFunctionField V d = M.germToFunctionField V g * u at he
  rw [he, Scheme.ord_mul hne hu, ho _ x.property h₁, add_zero] at hod
  exact (vanishing_test hV x h₁ g hg').mp hod (by rw [hx]; exact hg)

private lemma unit_of_no_divisor [Nonempty V] (hV : IsAffineOpen V)
    [IsIntegrallyClosed Γ(M, V)] (u : M.functionField) (hu : u ≠ 0)
    (ho : ∀ x ∈ V, Order.coheight x = 1 → Scheme.ord (X := M) u x = 0) :
    ∃ a : Γ(M, V), IsUnit a ∧ M.germToFunctionField V a = u := by
  obtain ⟨a, ha⟩ := regular_of_no_divisor hV u hu ho
  have h₁ (x : M) : Scheme.ord (X := M) 1 x = 0 := by
    have h := Scheme.ord_mul (X := M) (x := x) (one_ne_zero (α := M.functionField)) hu
    rw [one_mul] at h
    exact (add_right_cancel (h.symm.trans (zero_add _).symm))
  have hi (x : M) (hv : x ∈ V) (hx : Order.coheight x = 1) :
      Scheme.ord (X := M) u⁻¹ x = 0 := by
    have h := Scheme.ord_mul (X := M) (x := x) hu (inv_ne_zero hu)
    rwa [mul_inv_cancel₀ hu, h₁, ho x hv hx, zero_add, eq_comm] at h
  obtain ⟨b, hb⟩ := regular_of_no_divisor hV _ (inv_ne_zero hu) hi
  refine ⟨a, isUnit_iff_exists_inv.mpr ⟨b, ?_⟩, ha⟩
  apply M.germToFunctionField_injective V
  rw [map_mul, ha, hb, mul_inv_cancel₀ hu, map_one]

private lemma chart_normal (X : Scheme.{0}) [IsIntegral X]
    (V : X.Opens) (hv : IsAffineOpen V) [Nonempty V]
    (hn : ∀ x ∈ V, IsIntegrallyClosed (X.presheaf.stalk x)) :
    IsIntegrallyClosed Γ(X, V) := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro P _ hP
  let q : PrimeSpectrum Γ(X, V) := ⟨P, hP.isPrime⟩
  let y : V := hv.isoSpec.inv q
  have hy : hv.primeIdealOf y = q := by
    exact (Scheme.Hom.comp_apply hv.isoSpec.inv hv.isoSpec.hom q).symm.trans
      (congrArg (fun f : Spec Γ(X, V) ⟶ Spec Γ(X, V) => f q) hv.isoSpec.inv_hom_id)
  let := X.presheaf.algebra_section_stalk y
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk y.val) P := by
    have h := hv.isLocalization_stalk y
    rw [hy] at h
    exact h
  have := hn y.val y.property
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv P.primeCompl (X.presheaf.stalk y.val)
      (Localization.AtPrime P)).toRingEquiv

private lemma quotient_ord (f g : M.functionField) (hf : f ≠ 0) (hg : g ≠ 0) (x : M)
    (n : ℕ) (he : (n : ℤ) * Scheme.ord (X := M) f x = Scheme.ord (X := M) g x) :
    Scheme.ord (X := M) (f ^ n / g) x = 0 := by
  have hp (i : ℕ) : Scheme.ord (X := M) (f ^ i) x = (i : ℤ) * Scheme.ord (X := M) f x := by
    induction i with
    | zero =>
      have h := Scheme.ord_mul (X := M) (x := x) (one_ne_zero (α := M.functionField)) hf
      rw [one_mul] at h
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      exact add_right_cancel (h.symm.trans (zero_add _).symm)
    | succ i hi =>
      rw [pow_succ, Scheme.ord_mul (pow_ne_zero _ hf) hf, hi, Nat.cast_succ, add_mul, one_mul]
  have h := Scheme.ord_mul (X := M) (x := x) (div_ne_zero (pow_ne_zero n hf) hg) hg
  rw [div_mul_cancel₀ _ hg, hp, he] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

/-- Extend the rational coefficient on the affine open away from the exceptional divisors.
No normality hypothesis is used on the resolution outside that open. -/
theorem native_disc_marking_pointcartier : nativeDiscMarkingPointcartierContract := by
  intro M _ _ F _ _ Y _ _ m ε n δ D₀ r α Ω W X p hnorm hiso h
  obtain ⟨ℓ, z, hℓ, hz, hd, hl⟩ := h
  refine ⟨ℓ, z, hℓ, hz, hd, ?_⟩
  intro y
  obtain ⟨V, I, s, A, C, H, hv, t, k, hk, ht, hgen, hV, hI, he, h₁,
    f, g, hf, hg, ho, hα, hsm, hw⟩ := hl y
  have : Nonempty V := ⟨⟨m y, hv⟩⟩
  let D := ∏ i ∈ I, s i
  let P := M.basicOpen D
  have hP : IsAffineOpen P := hV.basicOpen D
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => (he ⟨i, hi⟩).1
  have hη : genericPoint M ∈ V :=
    ((genericPoint_spec M).mem_open_set_iff V.isOpen).mpr ⟨m y, Set.mem_univ _, hv⟩
  have : Nonempty P := by
    refine ⟨⟨genericPoint M, (M.mem_basicOpen D _ hη).mpr ?_⟩⟩
    exact (isUnit_iff_ne_zero (G₀ := M.functionField)).mpr
      ((map_ne_zero_iff (M.germToFunctionField V).hom
        (M.germToFunctionField_injective V)).mpr hD)
  have haway (x : M) (hx : x ∈ P) (i : δ) : x ∈ D₀ i := by
    have hvx := M.basicOpen_le D hx
    change x ∈ (D₀ i : Set M)
    rw [(hd i).2]
    by_cases hi : i ∈ I
    · let j : I := ⟨i, hi⟩
      apply (point_complement hV ⟨z i, (hI i).mpr hi⟩ ⟨x, hvx⟩ (s i) (he j).2).mpr
      have hu := (M.mem_basicOpen D x hvx).mp hx
      rw [show D = ∏ i ∈ I, s i from rfl, map_prod, IsUnit.prod_iff] at hu
      exact (M.mem_basicOpen _ x hvx).mpr (hu i hi)
    intro hc
    exact hi ((hI i).mp ((specializes_iff_mem_closure.mpr hc).mem_open V.isOpen hvx))
  have : IsIntegrallyClosed Γ(M, P) := by
    apply chart_normal M P hP
    intro x hx
    obtain ⟨O, hxO, hi⟩ := (hiso x).mp (haway x hx)
    have : IsIso (p.stalkMap x) := original_iso p O ⟨x, hxO⟩
    have := hnorm (p x)
    exact IsIntegrallyClosed.of_equiv (asIso (p.stalkMap x)).commRingCatIsoToRingEquiv
  have hord (x : M) (hx : x ∈ P) (hcod : Order.coheight x = 1) :
      Scheme.ord (X := M) (f ^ ℓ / g) x = 0 := by
    apply quotient_ord f g hf hg x ℓ
    apply ho x (M.basicOpen_le D hx) hcod
    intro i heq
    have hh : x ∈ (D₀ i : Set M) := haway x hx i
    rw [(hd i).2, heq] at hh
    exact hh (subset_closure (Set.mem_singleton _))
  obtain ⟨u, hu, heq⟩ := unit_of_no_divisor hP _ (div_ne_zero (pow_ne_zero ℓ hf) hg) hord
  refine ⟨V, I, s, A, C, H, hv, t, k, hk, ht, hgen, hV, hI, he, h₁, f, g, u, hf, hg,
    fun x hx => hu.map (M.presheaf.germ P x hx).hom, fun _ => heq, hα, hsm, ?_⟩
  filter_upwards [hw] with x hval
  intro hx
  refine ⟨(hval hx).1, fun hΩ hxP => (hval hx).2 hΩ _ ?_⟩
  exact (M.algebraMap_germ_eq_germToFunctionField hxP u).trans heq

end DifferentialGeometry.PDE.RicciFlow
end
