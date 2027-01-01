/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointorder

/-! # The actual pluricanonical frame on the basic open -/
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

/-- The ratio of the top frames is a section on the divisor complement.
Its germs are units and its generic value uses the same rational top form. -/
def nativeDiscPointFrame {M : Scheme.{0}} [IsIntegral M]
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
    IsAffineOpen V ∧ 0 < ℓ ∧
    (∀ i ∈ I, Prime (s i)) ∧ (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ s i ∣ s j) ∧
    (∀ i ∉ I, s i = 1) ∧
    ∃ (u : Γ(M, P)) (a b c d : Γ(M, V)), a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      (∀ z, ∀ hz : z ∈ P, IsUnit (M.presheaf.germ P z hz u)) ∧
      (∀ hz : genericPoint M ∈ P,
        let g : Γ(M, V) →+* M.functionField :=
          (M.presheaf.germ V _ (M.basicOpen_le D hz)).hom
        M.presheaf.germ P _ hz u = (g a / g b) ^ ℓ / (g c / g d)) ∧
      (∀ i ∈ I, let ord := fun z => (multiplicity (s i) z : ℝ)
        (ℓ : ℝ) * (ord a - ord b) = ord c - ord d + ℓ * α i) ∧
      (∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ A y ∧ 0 < A y ∧
        ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ C y ∧ 0 < C y ∧
        ∀ i, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (H i) y ∧ 0 < H i y) ∧
      ∀ᶠ y in 𝓝 p, ∀ hy : m y ∈ V,
        let ev := (ε y).comp (M.presheaf.germ V (m y) hy).hom
        (∀ i, r y i = H i y * ‖ev (s i)‖ ^ 2) ∧
        ∀ h : y ∈ Ω, ∀ hz : m y ∈ P,
          W ⟨y, h⟩ = A y * (‖ε y (M.presheaf.germ P (m y) hz u)‖ ^ 2 / C y) ^ (1 / (ℓ : ℝ))

/-- Transfer the actual section, including its values in the local rings at complex points. -/
def nativeDiscMarkingPointframeContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
    (n : ℕ) {δ : Type*} (D₀ : δ → M.Opens) (r : Y → δ → ℝ) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y) (W : Ω → ℝ),
    nativeDiscPointFrame F m ε n D₀ r α Ω W → nativeDiscPointOrder F m ε n D₀ r α Ω W

variable {M : Scheme.{0}} {V : M.Opens}

private lemma basic_restriction (D a : Γ(M, V)) (x : M) (hx : x ∈ M.basicOpen D) :
    M.presheaf.germ (M.basicOpen D) x hx (algebraMap Γ(M, V) Γ(M, M.basicOpen D) a) =
      M.presheaf.germ V x (M.basicOpen_le D hx) a :=
  M.presheaf.germ_res_apply (homOfLE (M.basicOpen_le D)) x hx a

private lemma frame_identity [IsIntegral M] (hv : Nonempty V) (D a b c d : Γ(M, V))
    (u : Γ(M, M.basicOpen D)) (ℓ : ℕ) (hD : D ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (he : ∀ hz : genericPoint M ∈ M.basicOpen D,
      let g : Γ(M, V) →+* M.functionField := (M.presheaf.germ V _ (M.basicOpen_le D hz)).hom
      M.presheaf.germ (M.basicOpen D) _ hz u = (g a / g b) ^ ℓ / (g c / g d)) :
    u * algebraMap Γ(M, V) Γ(M, M.basicOpen D) (b ^ ℓ * c) =
      algebraMap Γ(M, V) Γ(M, M.basicOpen D) (a ^ ℓ * d) := by
  have ht : genericPoint M ∈ V :=
    ((genericPoint_spec M).mem_open_set_iff V.isOpen).mpr (by simpa using hv)
  let g : Γ(M, V) →+* M.functionField := (M.presheaf.germ V _ ht).hom
  have hi : Function.Injective g := germ_injective_of_isIntegral M _ ht
  have hn (z) (h : z ≠ 0) : g z ≠ 0 := (map_ne_zero_iff g hi).mpr h
  have hx : genericPoint M ∈ M.basicOpen D := by
    rw [M.mem_basicOpen _ _ ht]
    exact (isUnit_iff_ne_zero (G₀ := M.functionField)).mpr (hn _ hD)
  apply germ_injective_of_isIntegral M _ hx
  rw [map_mul, basic_restriction D, basic_restriction D, he hx]
  change (g a / g b) ^ ℓ / (g c / g d) * g (b ^ ℓ * c) = g (a ^ ℓ * d)
  rw [map_mul, map_mul, map_pow, map_pow, div_pow]
  have hb' := hn _ hb
  have hc' := hn _ hc
  have hd' := hn _ hd
  field_simp

private lemma actual_evaluation (D : Γ(M, V)) (x : M) (hx : x ∈ M.basicOpen D)
    (ε : M.presheaf.stalk x →+* ℂ) (he : IsUnit (ε (M.presheaf.germ V x (M.basicOpen_le D hx) D)))
    (e : Γ(M, M.basicOpen D) ≃ₐ[Γ(M, V)] Localization.Away D) (u : Γ(M, M.basicOpen D))
    [IsLocalization.Away D Γ(M, M.basicOpen D)] :
    IsLocalization.Away.lift D (g := ε.comp (M.presheaf.germ V x (M.basicOpen_le D hx)).hom)
        he (e u) = ε (M.presheaf.germ (M.basicOpen D) x hx u) := by
  let φ : Localization.Away D →+* ℂ :=
    IsLocalization.Away.lift D (g := ε.comp (M.presheaf.germ V x (M.basicOpen_le D hx)).hom) he
  have h : φ.comp e.toRingEquiv.toRingHom =
      ε.comp (M.presheaf.germ (M.basicOpen D) x hx).hom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers D)
    ext z
    change φ (e (algebraMap Γ(M, V) Γ(M, M.basicOpen D) z)) =
      ε (M.presheaf.germ (M.basicOpen D) x hx (algebraMap Γ(M, V) Γ(M, M.basicOpen D) z))
    rw [e.commutes, basic_restriction D]
    exact IsLocalization.Away.lift_eq D _ z
  exact DFunLike.congr_fun h u

/-- Use the local section on the actual affine open. Generic comparison is made
in the rational function field, and evaluation is then made in the prescribed stalks. -/
theorem native_disc_marking_pointframe : nativeDiscMarkingPointframeContract := by
  intro M _ F _ _ Y _ _ m ε _ n δ D₀ r α Ω W h p
  obtain ⟨V, I, s, ℓ, A, C, H, hv, t, k, hV, hk, ht, hgen, haff, hℓ, hp, hd, h₁,
    u, a, b, c, d, ha, hb, hc, hd', hu, he, hα, hsm, hw⟩ := h p
  let D := ∏ i ∈ I, s i
  let P := M.basicOpen D
  have hne : Nonempty V := ⟨⟨m p, hv⟩⟩
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => (hp i hi).ne_zero
  have hc₀ := frame_identity hne D a b c d u ℓ hD hb hc hd' he
  have hunit : IsUnit u := M.toRingedSpace.isUnit_of_isUnit_germ P u hu
  have := haff.isLocalization_basicOpen D
  let e := IsLocalization.algEquiv (Submonoid.powers D) Γ(M, P) (Localization.Away D)
  have h' := hunit.map e
  refine ⟨V, I, s, ℓ, A, C, H, hv, t, k, hV, hk, ht, hgen, haff, hℓ, hp, hd, h₁,
    h'.unit, a, b, c, d, ha, hb, hc, hd', ?_, hα, hsm, ?_⟩
  · have eq := congrArg e hc₀
    rw [map_mul, e.commutes, e.commutes] at eq
    exact eq
  filter_upwards [hw] with y hy hmem
  refine ⟨(hy hmem).1, ?_⟩
  intro hyΩ hD' φ
  have hz : m y ∈ P := (M.mem_basicOpen D _ hmem).mpr
    ((isUnit_map_iff (ε y) _).mp hD')
  have hv' : φ h'.unit = ε y (M.presheaf.germ P (m y) hz u) :=
    actual_evaluation D (m y) hz (ε y) hD' e u
  rw [hv']
  exact (hy hmem).2 hyΩ hz

end DifferentialGeometry.PDE.RicciFlow
end
