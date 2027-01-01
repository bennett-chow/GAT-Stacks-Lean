/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalk

/-! # Rational frames and the signed discrepancy calculation -/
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

/-- The rational top form has coefficient a/b on the resolution and the pulled back
Cartier multiple has local equation c/d, chosen compatibly with the generator.
The signed discrepancy relation is the one for ℓ times the canonical divisors. -/
def nativeDiscPointOrder {M : Scheme.{0}} (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (n : ℕ) {δ : Type*} (D₀ : δ → M.Opens) (r : Y → δ → ℝ) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y) (W : Ω → ℝ) : Prop :=
  ∀ p : Y, ∃ (V : M.Opens) (I : Finset δ) (s : δ → Γ(M, V)) (ℓ : ℕ)
      (A C : Y → ℝ) (H : δ → Y → ℝ),
    let D := ∏ i ∈ I, s i
    let L := Localization.Away D
    ∃ (hv : m p ∈ V) (t : Fin n → Γ(M, V)) (k : δ → Fin n),
    (∀ i, ∀ z ∈ V, z ∈ D₀ i ↔ z ∈ M.basicOpen (s i)) ∧
    Set.InjOn k (I : Set δ) ∧ (∀ i ∈ I, s i = t (k i)) ∧
    RingHom.ker (ε p) = Ideal.span (Set.range fun i => M.presheaf.germ V (m p) hv (t i)) ∧
    IsAffineOpen V ∧ 0 < ℓ ∧
    (∀ i ∈ I, Prime (s i)) ∧ (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ s i ∣ s j) ∧
    (∀ i ∉ I, s i = 1) ∧
    ∃ (u : Lˣ) (a b c d : Γ(M, V)), a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      ↑u * algebraMap Γ(M, V) L (b ^ ℓ * c) = algebraMap Γ(M, V) L (a ^ ℓ * d) ∧
      (∀ i ∈ I, let ord := fun z => (multiplicity (s i) z : ℝ)
        (ℓ : ℝ) * (ord a - ord b) = ord c - ord d + ℓ * α i) ∧
      (∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ A y ∧ 0 < A y ∧
        ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ C y ∧ 0 < C y ∧
        ∀ i, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (H i) y ∧ 0 < H i y) ∧
      ∀ᶠ y in 𝓝 p, ∀ hy : m y ∈ V,
        let ev := (ε y).comp (M.presheaf.germ V (m y) hy).hom
        (∀ i, r y i = H i y * ‖ev (s i)‖ ^ 2) ∧
        ∀ h : y ∈ Ω, ∀ he : IsUnit (ev D),
          let φ : L →+* ℂ := IsLocalization.Away.lift D he
          W ⟨y, h⟩ = A y * (‖φ u‖ ^ 2 / C y) ^ (1 / (ℓ : ℝ))

/-- Obtain the cleared orders and the actual complex evaluation from the same data. -/
def nativeDiscMarkingPointorderContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) (n : ℕ) {δ : Type*}
    (D₀ : δ → M.Opens) (r : Y → δ → ℝ) (α : δ → ℝ) (Ω : TopologicalSpace.Opens Y)
    (W : Ω → ℝ), (∀ y ∈ Ω, ∀ i, m y ∈ D₀ i) →
    nativeDiscPointOrder F m ε n D₀ r α Ω W → nativeDiscPointStalk F m ε n D₀ r α Ω W

variable {R : Type*} [CommRing R] [IsDomain R]

private lemma order_one {δ : Type*} (I : Finset δ) (s : δ → R)
    (hp : ∀ i ∈ I, Prime (s i)) (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ s i ∣ s j)
    (i : δ) (hi : i ∈ I) : multiplicity (s i) (∏ j ∈ I, s j) = 1 := by
  have h := hp i hi
  apply multiplicity_eq_of_emultiplicity_eq_some
  rw [Finset.emultiplicity_prod h, Finset.sum_eq_single_of_mem i hi]
  · simpa using (emultiplicity_pow_self_of_prime h 1)
  · exact fun j hj hji => emultiplicity_eq_zero.mpr (hd i hi j hj hji.symm)

private lemma clear_frame (D : R) (hD : D ≠ 0) (L : Type*) [CommRing L]
    [Algebra R L] [IsLocalization.Away D L] (u : L) (B A C : R) (q : ℕ)
    (hc : u * algebraMap R L D ^ q = algebraMap R L B)
    (hu : u * algebraMap R L C = algebraMap R L A) : B * C = D ^ q * A := by
  apply IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hD)
  rw [map_mul, map_mul, map_pow, ← hc, ← hu, mul_assoc, mul_left_comm]

private lemma order_compare [IsNoetherianRing R] (z D a b c d B : R)
    (hp : Prime z) (hD : D ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h₁ : multiplicity z D = 1) (ℓ q : ℕ) (α : ℝ)
    (h : B * (b ^ ℓ * c) = D ^ q * (a ^ ℓ * d))
    (hα : let ord := fun t => (multiplicity z t : ℝ)
      (ℓ : ℝ) * (ord a - ord b) = ord c - ord d + ℓ * α) :
    ∃ m : ℕ, emultiplicity z B = m ∧ (m : ℝ) - q = ℓ * α := by
  have hA := mul_ne_zero (pow_ne_zero ℓ ha) hd
  have hC := mul_ne_zero (pow_ne_zero ℓ hb) hc
  have hR := mul_ne_zero (pow_ne_zero q hD) hA
  have hL : B * (b ^ ℓ * c) ≠ 0 := h.symm ▸ hR
  have hf {t : R} (ht : t ≠ 0) := FiniteMultiplicity.of_prime_left hp ht
  refine ⟨_, (hf (left_ne_zero_of_mul hL)).emultiplicity_eq_multiplicity, ?_⟩
  have he := congrArg (multiplicity z) h
  rw [multiplicity_mul hp (hf hL), multiplicity_mul hp (hf hR), multiplicity_mul hp (hf hC),
    multiplicity_mul hp (hf hA), (hf hb).multiplicity_pow hp, (hf ha).multiplicity_pow hp,
    (hf hD).multiplicity_pow hp, h₁, mul_one] at he
  have he' := congrArg (Nat.cast : ℕ → ℝ) he
  push_cast at he'
  dsimp only at hα
  linarith

/-- Recover the orders with the sign for the pullback of the canonical density.
The localization is evaluated only on the given isomorphism open. -/
theorem native_disc_marking_pointorder : nativeDiscMarkingPointorderContract := by
  intro M _ _ F _ _ Y _ _ m ε n δ D₀ r α Ω W hopen h p
  obtain ⟨V, I, s, ℓ, A, C, H, hv, t, k, hV, hk, ht, hgen, haff, hℓ, hp, hd, h₁,
    u, a, b, c, d, ha, hb, hc, hd', he, hα, hsm, hw⟩ := h p
  have : Nonempty V := ⟨⟨m p, hv⟩⟩
  have : IsNoetherianRing Γ(M, V) := IsLocallyNoetherian.component_noetherian ⟨V, haff⟩
  let D := ∏ i ∈ I, s i
  let L := Localization.Away D
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => (hp i hi).ne_zero
  obtain ⟨q, B, hq⟩ := IsLocalization.Away.surj D (u : L)
  have hB := clear_frame D hD L u B (a ^ ℓ * d) (b ^ ℓ * c) q hq he
  refine ⟨V, I, s, ℓ, A, C, H, hv, t, k, hV, hk, ht, hgen, haff, hℓ, hp, hd, h₁,
    u, q, B, u.isUnit, hq, ?_, hsm, ?_⟩
  · intro i hi
    exact order_compare (s i) D a b c d B (hp i hi) hD ha hb hc hd'
      (order_one I s hp hd i hi) ℓ q (α i) hB (hα i hi)
  filter_upwards [hw] with y hy hm
  let ev := (ε y).comp (M.presheaf.germ V (m y) hm).hom
  refine ⟨(hy hm).1, ?_⟩
  intro hyΩ
  have hu : IsUnit (ev D) := by
    unfold D
    rw [map_prod, IsUnit.prod_iff]
    intro i _
    have hh := (hV i (m y) hm).mp (hopen y hyΩ i)
    rw [M.mem_basicOpen _ _ hm] at hh
    exact hh.map (ε y)
  exact ⟨IsLocalization.Away.lift D hu, IsLocalization.Away.lift_eq D hu, (hy hm).2 hyΩ hu⟩

end DifferentialGeometry.PDE.RicciFlow
end
