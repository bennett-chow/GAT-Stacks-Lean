/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdensity

/-! # Prime cancellation in the adapted frame coefficient -/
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

/-- A local pluricanonical coefficient on the complement of the prime equations.
The signed orders are specified on one cleared numerator. Absent equations are one. -/
def nativeDiscPointPrime {M : Scheme.{0}} (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    {δ : Type*} (r : Y → δ → ℝ) (α : δ → ℝ) (Ω : TopologicalSpace.Opens Y) (W : Ω → ℝ) : Prop :=
  ∀ p : Y, ∃ (V : M.Opens) (I : Finset δ) (s : δ → Γ(M, V)) (ℓ : ℕ)
      (A C : Y → ℝ) (H : δ → Y → ℝ),
    let D := ∏ i ∈ I, s i
    let L := Localization.Away D
    m p ∈ V ∧ IsAffineOpen V ∧ 0 < ℓ ∧
    (∀ i ∈ I, Prime (s i)) ∧ (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ s i ∣ s j) ∧
    (∀ i ∉ I, s i = 1) ∧
    ∃ (u : L) (d : ℕ) (B : Γ(M, V)), IsUnit u ∧
      u * algebraMap Γ(M, V) L D ^ d = algebraMap Γ(M, V) L B ∧
      (∀ i ∈ I, ∃ b : ℕ, emultiplicity (s i) B = b ∧ (b : ℝ) - d = ℓ * α i) ∧
      (∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ A y ∧ 0 < A y ∧
        ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ C y ∧ 0 < C y ∧
        ∀ i, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (H i) y ∧ 0 < H i y) ∧
      ∀ᶠ y in 𝓝 p, ∀ hy : m y ∈ V,
        let ev := (ε y).comp (M.presheaf.germ V (m y) hy).hom
        (∀ i, r y i = H i y * ‖ev (s i)‖ ^ 2) ∧
        ∀ h : y ∈ Ω, ∃ φ : L →+* ℂ, (∀ a, φ (algebraMap Γ(M, V) L a) = ev a) ∧
          W ⟨y, h⟩ = A y * (‖φ u‖ ^ 2 / C y) ^ (1 / (ℓ : ℝ))

/-- Recover the local positive frame expressions using only the listed prime equations. -/
def nativeDiscMarkingPointprimeContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    {δ : Type*} [Fintype δ] (r : Y → δ → ℝ) (α : δ → ℝ) (Ω : TopologicalSpace.Opens Y)
    (W : Ω → ℝ), nativeDiscPointSections F m ε → nativeDiscPointPrime F m ε r α Ω W →
      nativeDiscPointDensity F r α Ω W

variable {R : Type*} [CommRing R] [IsDomain R] {δ : Type*}

private lemma divisor_decompose (I : Finset δ) (s : δ → R) (hp : ∀ i ∈ I, Prime (s i))
    (N : ℕ) (B : R) (hb : B ∣ (∏ i ∈ I, s i) ^ N) :
    ∃ (e : R) (m : δ → ℕ), IsUnit e ∧ B = e * ∏ i ∈ I, s i ^ m i := by
  classical
  let good (z : R) := ∀ a : R, a ∣ z →
    ∃ (e : R) (m : δ → ℕ), IsUnit e ∧ a = e * ∏ i ∈ I, s i ^ m i
  have step (z : R) (hz : good z) (i) (hi : i ∈ I) : good (s i * z) := by
    rintro a ⟨b, hab⟩
    have h := hp i hi
    rcases h.dvd_or_dvd (show s i ∣ a * b from ⟨z, hab.symm⟩) with ha | hb'
    · obtain ⟨a', rfl⟩ := ha
      rw [mul_assoc] at hab
      obtain ⟨e, m, he, ha'⟩ := hz a' ⟨b, mul_left_cancel₀ h.ne_zero hab⟩
      refine ⟨e, fun j => m j + if i = j then 1 else 0, he, ?_⟩
      have hs : (∏ j ∈ I, s j ^ (if i = j then 1 else 0 : ℕ)) = s i := by
        rw [Finset.prod_pow_boole, ite_eq_left hi]
      simp only [pow_add, Finset.prod_mul_distrib, hs]
      rw [ha']
      ac_rfl
    · obtain ⟨b', rfl⟩ := hb'
      rw [mul_left_comm a] at hab
      exact hz a ⟨b', mul_left_cancel₀ h.ne_zero hab⟩
  have all (n : ℕ) : good ((∏ i ∈ I, s i) ^ n) := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact fun a ha => ⟨a, fun _ => 0, isUnit_of_dvd_one ha, by simp⟩
    | succ n ih =>
      have aux (J : Finset δ) (hj : J ⊆ I) :
          good ((∏ j ∈ J, s j) * (∏ i ∈ I, s i) ^ n) := by
        induction J using Finset.induction with
        | empty => simpa only [Finset.prod_empty, one_mul] using ih
        | insert i J hi hJ =>
          rw [Finset.prod_insert hi, mul_assoc]
          exact step _ (hJ (Finset.subset_insert _ _ |>.trans hj)) i
            (hj (Finset.mem_insert_self _ _))
      rw [pow_succ']
      exact aux I (Finset.Subset.refl _)
  exact all N B hb

private lemma divisor_exponent (I : Finset δ) (s : δ → R) (hp : ∀ i ∈ I, Prime (s i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ s i ∣ s j) (e : R) (he : IsUnit e)
    (m : δ → ℕ) (i) (hi : i ∈ I) :
    emultiplicity (s i) (e * ∏ j ∈ I, s j ^ m j) = m i := by
  have h := hp i hi
  rw [emultiplicity_mul h, emultiplicity_of_isUnit_right h.not_isUnit he, zero_add,
    Finset.emultiplicity_prod h, Finset.sum_eq_single_of_mem i hi]
  · exact emultiplicity_pow_self_of_prime h _
  · intro j hj hji
    rw [emultiplicity_pow h, emultiplicity_eq_zero.mpr (hd i hi j hj hji.symm), mul_zero]

private lemma order_readback (I : Finset δ) (s : δ → R) (hp : ∀ i ∈ I, Prime (s i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ s i ∣ s j)
    (z : R) (L : Type*) [CommRing L] [Algebra R L] [IsLocalization.Away z L]
    (hz : z = ∏ i ∈ I, s i) (u : L) (d : ℕ) (B : R) (a : δ → ℝ) (hu : IsUnit u)
    (heq : u * algebraMap R L z ^ d = algebraMap R L B)
    (ho : ∀ i ∈ I, ∃ b : ℕ, emultiplicity (s i) B = b ∧ (b : ℝ) - d = a i) :
    ∃ (e : R) (m : δ → ℕ), IsUnit e ∧ B = e * (∏ i ∈ I, s i ^ m i) ∧
      ∀ i ∈ I, (m i : ℝ) - d = a i := by
  have hb : IsUnit (algebraMap R L B) :=
    heq ▸ hu.mul (IsLocalization.Away.algebraMap_pow_isUnit z d)
  obtain ⟨N, hN⟩ := (IsLocalization.Away.algebraMap_isUnit_iff z).mp hb
  rw [hz] at hN
  obtain ⟨e, m, he, hm⟩ := divisor_decompose I s hp N B hN
  refine ⟨e, m, he, hm, ?_⟩
  intro i hi
  obtain ⟨b, hbi, ha⟩ := ho i hi
  rw [hm, divisor_exponent I s hp hd e he m i hi] at hbi
  rw [Nat.cast_injective hbi, ha]

omit [IsDomain R] in
private lemma value_factors [Fintype δ] (I : Finset δ) (s : δ → R)
    (h₁ : ∀ i ∉ I, s i = 1) (ev : R →+* ℂ) (e : R) (m : δ → ℕ)
    (a : δ → ℝ) (d : ℕ) (hu : ∀ i ∈ I, (m i : ℝ) - d = a i)
    (v : ℂ) (hv : v * ev (∏ i ∈ I, s i) ^ d = ev (e * ∏ i ∈ I, s i ^ m i))
    (hn : ev (∏ i ∈ I, s i) ≠ 0) :
    (∀ i, 0 < ‖ev (s i)‖ ^ 2) ∧
      ‖v‖ ^ 2 = ‖ev e‖ ^ 2 * ∏ i, (‖ev (s i)‖ ^ 2) ^ (a i) := by
  have hp (i) : 0 < ‖ev (s i)‖ ^ 2 := by
    by_cases hi : i ∈ I
    · rw [map_prod] at hn
      exact pow_pos (norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mp hn i hi)) _
    · simp [h₁ i hi]
  refine ⟨hp, ?_⟩
  have hprod : (∏ i, (‖ev (s i)‖ ^ 2) ^ (a i)) =
      (∏ i ∈ I, (‖ev (s i)‖ ^ m i) ^ 2) / (∏ i ∈ I, (‖ev (s i)‖ ^ d) ^ 2) := by
    rw [← Finset.prod_div_distrib]
    refine (Finset.prod_subset (Finset.subset_univ I) ?_).symm.trans ?_
    · exact fun i _ hi => by simp [h₁ i hi]
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [← hu i hi, Real.rpow_sub (hp i), Real.rpow_natCast, Real.rpow_natCast,
        pow_right_comm _ 2 (m i), pow_right_comm _ 2 d]
  rw [hprod, (eq_div_iff (pow_ne_zero d hn)).mpr hv, norm_div, div_pow,
    map_mul, map_prod, map_prod, norm_mul, norm_pow, norm_prod, norm_prod,
    mul_pow, Finset.prod_pow, Finset.prod_pow, Finset.prod_pow]
  simp only [map_pow, norm_pow, mul_div_assoc]

private lemma section_weight {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (v : Y → ℂ) (y : Y) (h : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ v y) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun z => ‖v z‖ ^ 2) y := by
  have h' : ContDiffAt ℂ ∞ (v ∘ (chartAt F y).symm) (chartAt F y y) := by
    rw [contMDiffAt_iff_source] at h
    simpa [contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt] using h
  apply contMDiffAt_iff_source.mpr
  exact ((h'.restrict_scalars ℝ).norm_sq ℂ).contMDiffAt.contMDiffWithinAt

/-- Local algebraic cancellation and smoothness of the remaining unit weight. -/
theorem native_disc_marking_pointprime : nativeDiscMarkingPointprimeContract := by
  intro M _ F _ _ Y _ _ _ m ε δ _ r α Ω W hs h p
  obtain ⟨V, I, s, ℓ, A, C, H, hp, _, hℓ, hi, hd, h₁, u, d, B, hu, heq, ho,
    hw, hframe⟩ := h p
  let D := ∏ i ∈ I, s i
  let L := Localization.Away D
  have : Nonempty V := ⟨⟨m p, hp⟩⟩
  obtain ⟨e, b, he, hb, ha⟩ :=
    order_readback I s hi hd D L rfl u d B (fun i => ℓ * α i) hu heq ho
  obtain ⟨f, _, hf⟩ := hs.1.2 V p hp
  have hv : ∀ᶠ y in 𝓝 p, m y ∈ V := hs.1.1.continuousAt (V.isOpen.mem_nhds hp)
  refine ⟨ℓ, A, (fun y => ‖f y e‖ ^ 2 / C y), H, (fun i y => ‖f y (s i)‖ ^ 2), hℓ, ?_, ?_⟩
  · filter_upwards [hv, hw] with y hy hy'
    have hm := hs.2 V y hy e (fun z => f z e) (Eventually.of_forall fun z hz => hf z hz e)
    have hpos := norm_pos_iff.mpr (he.map (f y)).ne_zero
    obtain ⟨hA, hA', hC, hC', hH⟩ := hy'
    exact ⟨hA, hA', (section_weight _ _ hm).div₀ hC hC'.ne', div_pos (pow_pos hpos _) hC', hH⟩
  · filter_upwards [hv, hframe] with y hy hy' hyΩ
    obtain ⟨hr, hW⟩ := hy' hy
    obtain ⟨φ, hφ, hval⟩ := hW hyΩ
    have hmap (a) : φ (algebraMap Γ(M, V) L a) = f y a := (hφ a).trans (hf y hy a).symm
    have hn : f y D ≠ 0 := by
      rw [← hmap]
      exact ((IsLocalization.Away.algebraMap_isUnit D).map φ).ne_zero
    have heq' := congrArg φ heq
    rw [map_mul, map_pow, hmap, hmap, hb] at heq'
    obtain ⟨hpos, hscale⟩ := value_factors I s h₁ (f y) e b (fun i => ℓ * α i) d ha
      (φ u) heq' hn
    refine ⟨fun i => ⟨hpos i, ?_⟩, ?_⟩
    · rw [hf y hy]
      exact hr i
    · rw [hval, hscale, mul_div_right_comm]

end DifferentialGeometry.PDE.RicciFlow
end
