/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointframe

/-! # Scheme orders of the compatible rational frames -/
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

/-- The discrepancy relation at the distinct generic points of the exceptional components.
Each prime ideal on the original affine is cut out by its reduced equation. -/
def nativeDiscPointValuation {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (n : ℕ) {δ : Type*} (D₀ : δ → M.Opens) (r : Y → δ → ℝ) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y) (W : Ω → ℝ) : Prop :=
  ∀ p : Y, ∃ (V : M.Opens) (I : Finset δ) (s : δ → Γ(M, V)) (ℓ : ℕ)
      (A C : Y → ℝ) (H : δ → Y → ℝ),
    let D := ∏ i ∈ I, s i
    let P := M.basicOpen D
    ∃ (hv : m p ∈ V) (t : Fin n → Γ(M, V)) (k : δ → Fin n),
    (∀ i, ∀ z ∈ V, z ∈ D₀ i ↔ z ∈ M.basicOpen (s i)) ∧
    Set.InjOn k (I : Set δ) ∧ (∀ i ∈ I, s i = t (k i)) ∧
    RingHom.ker (ε p) = Ideal.span (Set.range fun i => M.presheaf.germ V (m p) hv (t i)) ∧
    ∃ (hV : IsAffineOpen V) (z : I → V),
    letI : Nonempty V := ⟨⟨m p, hv⟩⟩
    let g := (M.germToFunctionField V).hom
    0 < ℓ ∧ Function.Injective z ∧
    (∀ i, Order.coheight (z i).val = 1 ∧ s i ≠ 0 ∧
      (hV.primeIdealOf (z i)).asIdeal = Ideal.span {s i}) ∧
    (∀ i ∉ I, s i = 1) ∧
    ∃ (u : Γ(M, P)) (a b c d : Γ(M, V)), a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      (∀ z, ∀ hz : z ∈ P, IsUnit (M.presheaf.germ P z hz u)) ∧
      (∀ hz : genericPoint M ∈ P,
        let g : Γ(M, V) →+* M.functionField :=
          (M.presheaf.germ V _ (M.basicOpen_le D hz)).hom
        M.presheaf.germ P _ hz u = (g a / g b) ^ ℓ / (g c / g d)) ∧
      (∀ i : I, (ℓ : ℝ) * Scheme.ord (X := M) (g a / g b) (z i).val =
        (Scheme.ord (X := M) (g c / g d) (z i).val : ℝ) + ℓ * α i) ∧
      (∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ A y ∧ 0 < A y ∧
        ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ C y ∧ 0 < C y ∧
        ∀ i, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (H i) y ∧ 0 < H i y) ∧
      ∀ᶠ y in 𝓝 p, ∀ hy : m y ∈ V,
        let ev := (ε y).comp (M.presheaf.germ V (m y) hy).hom
        (∀ i, r y i = H i y * ‖ev (s i)‖ ^ 2) ∧
        ∀ h : y ∈ Ω, ∀ hz : m y ∈ P,
          W ⟨y, h⟩ = A y * (‖ε y (M.presheaf.germ P (m y) hz u)‖ ^ 2 / C y) ^ (1 / (ℓ : ℝ))

/-- In the actual affine ring the scheme orders give the signed differences of multiplicities. -/
def nativeDiscMarkingPointvaluationContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) (n : ℕ) {δ : Type*}
    (D₀ : δ → M.Opens) (r : Y → δ → ℝ) (α : δ → ℝ) (Ω : TopologicalSpace.Opens Y)
    (W : Ω → ℝ), nativeDiscPointValuation F m ε n D₀ r α Ω W →
      nativeDiscPointFrame F m ε n D₀ r α Ω W

private lemma parameter_order (R K : Type*) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [Field K] [Algebra R K] [IsFractionRing R K]
    (t : R) (ht : t ≠ 0) (hm : (Ideal.span {t}).IsMaximal) :
    Ring.ordFrac R (algebraMap R K t) = WithZero.exp 1 := by
  have ho : Ring.ord R t = 1 := by
    rw [Ring.ord, Module.length_eq_one_iff]
    rw [isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective (S := R ⧸ Ideal.span {t})
      Ideal.Quotient.mk_surjective]
    let := Ideal.Quotient.field (Ideal.span {t})
    exact instIsSimpleModule _
  rw [Ring.ordFrac_eq_ord R ht, Ring.ordMonoidWithZeroHom_eq_coe R
    (mem_nonZeroDivisors_of_ne_zero ht) (n := 1) (by simpa using ho)]
  simp [WithZero.exp]

variable {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M] {V : M.Opens}

private lemma affine_ord (hV : IsAffineOpen V) [Nonempty V] (x : V)
    (hx : Order.coheight x.val = 1) (s : Γ(M, V)) (hp : Prime s)
    (he : (hV.primeIdealOf x).asIdeal = Ideal.span {s}) (a : Γ(M, V)) (ha : a ≠ 0) :
    Scheme.ord (X := M) (M.germToFunctionField V a) x.val = multiplicity s a := by
  have : IsNoetherianRing Γ(M, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let R := M.presheaf.stalk x.val
  let := M.presheaf.algebra_section_stalk x
  have := hV.isLocalization_stalk x
  have : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hx.le
  let f := algebraMap Γ(M, V) R
  have hi : Function.Injective f := germ_injective_of_isIntegral M _ x.property
  have hm := IsLocalization.AtPrime.map_eq_maximalIdeal (hV.primeIdealOf x).asIdeal R
  rw [he, Ideal.map_span, Set.image_singleton] at hm
  have hmax : (Ideal.span {f s}).IsMaximal := by
    rw [hm]
    exact IsLocalRing.maximalIdeal.isMaximal R
  have h₁ := parameter_order R M.functionField (f s) ((map_ne_zero_iff f hi).mpr hp.ne_zero) hmax
  obtain ⟨b, hb, hnd⟩ := (FiniteMultiplicity.of_prime_left hp ha).exists_eq_pow_mul_and_not_dvd
  have hu : IsUnit (f b) := by
    apply (IsLocalization.AtPrime.isUnit_to_map_iff R (hV.primeIdealOf x).asIdeal b).mpr
    change b ∉ (hV.primeIdealOf x).asIdeal
    rwa [he, Ideal.mem_span_singleton]
  have hn : M.germToFunctionField V a ≠ 0 :=
    (map_ne_zero_iff (M.germToFunctionField V).hom (M.germToFunctionField_injective V)).mpr ha
  rw [Scheme.ord_eq_iff hx hn, ← M.algebraMap_germ_eq_germToFunctionField x.property]
  change Ring.ordFrac R (algebraMap R M.functionField (f a)) = _
  let n := multiplicity s a
  have hf : f a = f s ^ n * f b := by
    exact (congrArg f hb).trans (by rw [map_mul, map_pow])
  rw [hf, map_mul, map_pow, map_mul, map_pow, h₁, Ring.ordFrac_of_isUnit hu, mul_one]
  rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
  rfl

private lemma frame_ord (hV : IsAffineOpen V) [Nonempty V] (x : V)
    (hx : Order.coheight x.val = 1) (s : Γ(M, V)) (hp : Prime s)
    (he : (hV.primeIdealOf x).asIdeal = Ideal.span {s}) (a b : Γ(M, V))
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (Scheme.ord (X := M) (M.germToFunctionField V a / M.germToFunctionField V b) x.val : ℝ) =
      (multiplicity s a : ℝ) - multiplicity s b := by
  have hi {a : Γ(M, V)} : M.germToFunctionField V a ≠ 0 ↔ a ≠ 0 :=
    map_ne_zero_iff (M.germToFunctionField V).hom (M.germToFunctionField_injective V)
  have h₁ : M.germToFunctionField V a ≠ 0 := hi.mpr ha
  have h₂ : M.germToFunctionField V b ≠ 0 := hi.mpr hb
  have h := Scheme.ord_mul (X := M) (x := x.val) (div_ne_zero h₁ h₂) h₂
  rw [div_mul_cancel₀ _ h₂, affine_ord hV x hx s hp he a ha, affine_ord hV x hx s hp he b hb] at h
  have hr := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at hr
  exact eq_sub_of_add_eq hr.symm

/-- Compare the geometric orders with the affine ones at each actual component point. -/
theorem native_disc_marking_pointvaluation : nativeDiscMarkingPointvaluationContract := by
  intro M _ _ F _ _ Y _ _ m ε n δ D₀ r α Ω W h p
  obtain ⟨V, I, s, ℓ, A, C, H, hv, t, k, hV, hk, ht, hgen, haff, z, hℓ, hz, he,
    h₁, u, a, b, c, d, ha, hb, hc, hd, hu, heq, hα, hsm, hw⟩ := h p
  have : Nonempty V := ⟨⟨m p, hv⟩⟩
  have hp (i : I) : Prime (s i) := by
    apply (Ideal.span_singleton_prime (he i).2.1).mp
    rw [← (he i).2.2]
    exact (haff.primeIdealOf (z i)).isPrime
  refine ⟨V, I, s, ℓ, A, C, H, hv, t, k, hV, hk, ht, hgen, haff, hℓ,
    fun i hi => hp ⟨i, hi⟩, ?_, h₁, u, a, b, c, d, ha, hb, hc, hd, hu, heq, ?_, hsm, hw⟩
  · intro i hi j hj hij hdiv
    let x : I := ⟨i, hi⟩
    let y : I := ⟨j, hj⟩
    have hass := ((hp x).irreducible.dvd_irreducible_iff_associated
      (hp y).irreducible).mp hdiv
    have he' : haff.primeIdealOf (z x) = haff.primeIdealOf (z y) := by
      apply PrimeSpectrum.ext
      rw [(he x).2.2, (he y).2.2]
      exact Ideal.span_singleton_eq_span_singleton.mpr hass
    have hxy : z x = z y := Subtype.ext (by
      rw [← haff.fromSpec_primeIdealOf (z x), ← haff.fromSpec_primeIdealOf (z y), he'])
    exact hij (congrArg Subtype.val (hz hxy))
  intro j hj
  let i : I := ⟨j, hj⟩
  have h := hα i
  rw [frame_ord haff (z i) (he i).1 (s i) (hp i) (he i).2.2 a b ha hb,
    frame_ord haff (z i) (he i).1 (s i) (hp i) (he i).2.2 c d hc hd] at h
  exact h

end DifferentialGeometry.PDE.RicciFlow
end
