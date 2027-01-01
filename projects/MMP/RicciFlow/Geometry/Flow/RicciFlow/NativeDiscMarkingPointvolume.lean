/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointunits

/-! # Adapted volume in a holomorphic top frame -/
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

/-- The adapted volume in the preferred chart at each center. The top frame has
coefficient b relative to the chart volume convention. The gauge multiplier is A. -/
def nativeDiscPointVolume {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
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
    ∃ (L : M.Opens) (f : M.functionField) (j : X) (A C : Y → ℝ) (b : Y → ℂ),
      m p ∈ L ∧ p₀ (m p) ∈ U j ∧ f ≠ 0 ∧
      (∀ x ∈ L, Order.coheight x = 1 → Scheme.ord (X := M) f x = K x) ∧
      ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ A y ∧ 0 < A y ∧
        ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ C y ∧ 0 < C y ∧
        ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ b y ∧ b y ≠ 0 ∧
        ∀ hy' : y ∈ Ω, ∀ a : M.presheaf.stalk (m y),
          algebraMap (M.presheaf.stalk (m y)) M.functionField a = f ^ ℓ / e (d j) →
          W ⟨y, hy'⟩ * ((n.factorial : ℝ) * chartDensity h p y) =
            A y * (‖ε y a * b y ^ ℓ‖ ^ 2 / C y) ^ (1 / (ℓ : ℝ))

/-- Divide by the physical chart volume and separate the top frame from the coefficient. -/
def nativeDiscMarkingPointvolumeContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (n : ℕ) {δ : Type*} [Fintype δ]
    (D₀ : δ → M.Opens) (r : Y → δ → ℝ) (α : δ → ℝ) (Ω : TopologicalSpace.Opens Y)
    (W : Ω → ℝ) {X : Scheme.{0}} [IsIntegral X] (p : M ⟶ X),
    nativeDiscPointVolume p F h m ε n D₀ r α Ω W →
      nativeDiscPointUnits p F m ε n D₀ r α Ω W

open private section_weight from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointprime

private lemma root_split (ℓ : ℕ) (hℓ : 0 < ℓ) (a b : ℂ) (C : ℝ) (hC : 0 < C) :
    (‖a * b ^ ℓ‖ ^ 2 / C) ^ (1 / (ℓ : ℝ)) =
      ‖b‖ ^ 2 * (‖a‖ ^ 2 / C) ^ (1 / (ℓ : ℝ)) := by
  rw [norm_mul, norm_pow, mul_pow, pow_right_comm ‖b‖, mul_comm, mul_div_assoc, one_div,
    Real.mul_rpow (by positivity) (by positivity),
    Real.pow_rpow_inv_natCast (sq_nonneg _) hℓ.ne']

private lemma chart_power {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) (p : Y) (n : ℕ) :
    ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞
      (fun x => (n.factorial : ℝ) * chartDensity h p x) y ∧
      0 < (n.factorial : ℝ) * chartDensity h p y := by
  let E := trivializationAt F (TangentSpace 𝓘(ℝ, F)) p
  have hp : p ∈ E.baseSet := by simp [E, TangentBundle.trivializationAt_baseSet]
  filter_upwards [E.open_baseSet.mem_nhds hp] with y hy
  have hc := (chartDensity_contMDiffOn h p).contMDiffAt (E.open_baseSet.mem_nhds hy)
  exact ⟨contMDiffAt_const.mul hc, mul_pos (by positivity) (chartDensity_pos h p hy)⟩

/-- Separate the chart density and the top coefficient. Only the latter is raised to the
Cartier power. The gauge multiplier acts on the rooted density. -/
theorem native_disc_marking_pointvolume : nativeDiscMarkingPointvolumeContract := by
  intro M _ _ F _ _ _ Y _ _ _ h m ε n δ _ D₀ r α Ω W X _ p hv
  obtain ⟨ℓ, z, K, U, d, hℓ, hz, hd, hu, ht, hr, H⟩ := hv
  refine ⟨ℓ, z, K, U, d, hℓ, hz, hd, hu, ht, hr, ?_⟩
  intro e he
  obtain ⟨hdisc, hl⟩ := H e he
  refine ⟨hdisc, ?_⟩
  intro y
  obtain ⟨t, k, hgen, hk, hparam, L, f, j, A, C, b, hy, hj, hf, hK, hw⟩ := hl y
  let D := fun x => (n.factorial : ℝ) * chartDensity h y x
  refine ⟨t, k, hgen, hk, hparam, L, f, j, (fun x => A x * ‖b x‖ ^ 2 / D x), C, hy, hj, hf,
    hK, ?_⟩
  filter_upwards [hw, chart_power h y n] with x hx hx'
  obtain ⟨hA, ha, hC, hc, hb, hne, hval⟩ := hx
  have hn : 0 < D x := hx'.2
  refine ⟨(hA.mul (section_weight b x hb)).div₀ hx'.1 hn.ne',
    div_pos (mul_pos ha (pow_pos (norm_pos_iff.mpr hne) _)) hn, hC, hc, ?_⟩
  intro hxΩ a heq
  have hv' := hval hxΩ a heq
  rw [root_split ℓ hℓ _ _ _ hc, ← mul_assoc (A x)] at hv'
  rw [div_mul_eq_mul_div, eq_div_iff hn.ne']
  exact hv'

end DifferentialGeometry.PDE.RicciFlow
end
