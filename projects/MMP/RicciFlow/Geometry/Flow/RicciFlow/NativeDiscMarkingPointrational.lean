/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointvaluation

/-! # Rational frames on the single resolution -/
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

/-- One indexed family of exceptional divisors, one Cartier index and the rational functions
of the two frames. The active equations generate the corresponding reduced primes. -/
def nativeDiscPointRational {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (n : ℕ) {δ : Type*} (D₀ : δ → M.Opens) (r : Y → δ → ℝ) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y) (W : Ω → ℝ) : Prop :=
  ∃ (ℓ : ℕ) (z : δ → M), 0 < ℓ ∧ Function.Injective z ∧
    (∀ i, Order.coheight (z i) = 1 ∧ (D₀ i : Set M) = (closure {z i})ᶜ) ∧
  ∀ p : Y, ∃ (V : M.Opens) (I : Finset δ) (s : δ → Γ(M, V))
      (A C : Y → ℝ) (H : δ → Y → ℝ),
    let D := ∏ i ∈ I, s i
    let P := M.basicOpen D
    ∃ (hv : m p ∈ V) (t : Fin n → Γ(M, V)) (k : δ → Fin n),
    Set.InjOn k (I : Set δ) ∧ (∀ i ∈ I, s i = t (k i)) ∧
    RingHom.ker (ε p) = Ideal.span (Set.range fun i => M.presheaf.germ V (m p) hv (t i)) ∧
    ∃ (hV : IsAffineOpen V) (hI : ∀ i, z i ∈ V ↔ i ∈ I),
    (∀ i : I, s i ≠ 0 ∧
      (hV.primeIdealOf ⟨z i, (hI i).mpr i.property⟩).asIdeal = Ideal.span {s i}) ∧
    (∀ i ∉ I, s i = 1) ∧
    ∃ (f h : M.functionField) (u : Γ(M, P)), f ≠ 0 ∧ h ≠ 0 ∧
      (∀ x, ∀ hx : x ∈ P, IsUnit (M.presheaf.germ P x hx u)) ∧
      (∀ hx : genericPoint M ∈ P, M.presheaf.germ P _ hx u = f ^ ℓ / h) ∧
      (∀ i : I, (ℓ : ℝ) * Scheme.ord (X := M) f (z i) =
        (Scheme.ord (X := M) h (z i) : ℝ) + ℓ * α i) ∧
      (∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ A y ∧ 0 < A y ∧
        ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ C y ∧ 0 < C y ∧
        ∀ i, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (H i) y ∧ 0 < H i y) ∧
      ∀ᶠ y in 𝓝 p, ∀ hy : m y ∈ V,
        let ev := (ε y).comp (M.presheaf.germ V (m y) hy).hom
        (∀ i, r y i = H i y * ‖ev (s i)‖ ^ 2) ∧
        ∀ h : y ∈ Ω, ∀ hz : m y ∈ P,
          W ⟨y, h⟩ = A y * (‖ε y (M.presheaf.germ P (m y) hz u)‖ ^ 2 / C y) ^ (1 / (ℓ : ℝ))

/-- Recover the affine presentations and the underlying open complements. -/
def nativeDiscMarkingPointrationalContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) (n : ℕ) {δ : Type*}
    (D₀ : δ → M.Opens) (r : Y → δ → ℝ) (α : δ → ℝ) (Ω : TopologicalSpace.Opens Y)
    (W : Ω → ℝ), nativeDiscPointRational F m ε n D₀ r α Ω W →
      nativeDiscPointValuation F m ε n D₀ r α Ω W

variable {M : Scheme.{0}} {V : M.Opens}

private lemma point_complement (hV : IsAffineOpen V) (x y : V) (s : Γ(M, V))
    (he : (hV.primeIdealOf x).asIdeal = Ideal.span {s}) :
    y.val ∈ (closure {x.val})ᶜ ↔ y.val ∈ M.basicOpen s := by
  have hs : x.val ⤳ y.val ↔ hV.primeIdealOf x ⤳ hV.primeIdealOf y := by
    constructor
    · intro h
      exact ((subtype_specializes_iff x y).mpr h).map hV.isoSpec.hom.continuous
    intro h
    simpa only [hV.fromSpec_primeIdealOf] using h.map hV.fromSpec.continuous
  rw [Set.mem_compl_iff, ← specializes_iff_mem_closure, hs,
    ← PrimeSpectrum.le_iff_specializes, ← PrimeSpectrum.asIdeal_le_asIdeal, he,
    Ideal.span_singleton_le_iff_mem]
  exact ((native_disc_scheme_graph (𝟙 M)).1 V hV y s).symm

private lemma present_frame [IsIntegral M] [Nonempty V] (hV : IsAffineOpen V)
    (f : M.functionField) (hf : f ≠ 0) :
    ∃ a b : Γ(M, V), a ≠ 0 ∧ b ≠ 0 ∧
      M.germToFunctionField V a / M.germToFunctionField V b = f := by
  have := functionField_isFractionRing_of_isAffineOpen M V hV
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective Γ(M, V) f
  refine ⟨a, b, ?_, nonZeroDivisors.ne_zero hb, rfl⟩
  rintro rfl
  simp at hf

/-- Recover all complements, including absent branches, before presenting the two frames. -/
theorem native_disc_marking_pointrational : nativeDiscMarkingPointrationalContract := by
  intro M _ _ F _ _ Y _ _ m ε n δ D₀ r α Ω W h
  obtain ⟨ℓ, z, hℓ, hz, hd, hl⟩ := h
  intro p
  obtain ⟨V, I, s, A, C, H, hv, t, k, hk, ht, hgen, hV, hI, he, h₁,
    f, g, u, hf, hg, hu, heq, hα, hsm, hw⟩ := hl p
  have : Nonempty V := ⟨⟨m p, hv⟩⟩
  let x : I → V := fun i => ⟨z i, (hI i).mpr i.property⟩
  obtain ⟨a, b, ha, hb, hab⟩ := present_frame hV f hf
  obtain ⟨c, d, hc, hdd, hcd⟩ := present_frame hV g hg
  subst f g
  refine ⟨V, I, s, ℓ, A, C, H, hv, t, k, ?_, hk, ht, hgen, hV, x, hℓ,
    fun i j e => Subtype.ext (hz (congrArg Subtype.val e)), fun i => ⟨(hd i).1, he i⟩,
    h₁, u, a, b, c, d, ha, hb, hc, hdd, hu, heq, hα, hsm, hw⟩
  intro i y hy
  change y ∈ (D₀ i : Set M) ↔ _
  rw [(hd i).2]
  by_cases hi : i ∈ I
  · exact point_complement hV (x ⟨i, hi⟩) ⟨y, hy⟩ (s i) (he ⟨i, hi⟩).2
  rw [h₁ i hi, Scheme.basicOpen_of_isUnit M isUnit_one]
  refine iff_of_true ?_ hy
  intro hcl
  exact hi ((hI i).mp ((specializes_iff_mem_closure.mpr hcl).mem_open V.isOpen hy))

end DifferentialGeometry.PDE.RicciFlow
end
