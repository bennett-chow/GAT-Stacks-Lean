/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.LocalPotentialVolumeConvergence

/-! # Mixed mass on the regular set by compact Stokes -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
variable [MeasurableSpace E] [BorelSpace E]
local notation "Sc" => C^∞⟮𝓘(ℝ, E), M; ℝ⟯

/-- Bound all compact scalar tests, without integrating an unsupported top form. -/
def nativeMassCeiling {N : ℕ} (b : Module.Basis (Fin N) ℝ E) (F : Form E M N) (C : ℝ) : Prop :=
  ∀ f : Sc, HasCompactSupport (⇑f) → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
    topIntegral b (f • F) ≤ C

/-- The cutoff is chosen after the compact set and the requested Levi tolerance. -/
def nativeSmallLeviCutoffs (η : Form E M 2) : Prop :=
  ∀ K : Set M, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ χ : Sc, HasCompactSupport (⇑χ) ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ K, χ x = 1) ∧ IsSemipositive11 (manifoldDdc J χ χ.contMDiff + ε • η)

/-- A bounded potential on the open set suffices. The fixed closed tail is arbitrary. -/
def nativeOpenMassContract (α η : Form E M 2) : Prop :=
  IsClosedReal11 α → (∀ x v, v ≠ 0 → 0 < α x ![v, J x v]) →
  IsClosedReal11 η → (∀ x v, v ≠ 0 → 0 < η x ![v, J x v]) →
  nativeSmallLeviCutoffs η →
  ∀ (H B : ℝ) (u : Sc), 0 ≤ H → 0 ≤ B → (∀ x, u x ∈ Icc (-B) 0) →
    IsSemipositive11 (H • η + manifoldDdc J u u.contMDiff - α) →
    ∀ (n k p : ℕ) (d : 2 * k + 2 * p = n * 2)
      (b : Module.Basis (Fin (n * 2)) ℝ E), IsComplexOriented b →
      ∀ T : Form E M (2 * p), exteriorDerivative T = 0 →
        jPullback jPullbackSmooth T = T → IsStronglyPositive T →
        ∀ C : ℝ, nativeMassCeiling b (castForm d (wedge (formWedgePow η k) T)) C →
          nativeMassCeiling b (castForm d (wedge (formWedgePow α k) T)) (H ^ k * C)

open private wedge_scalar_left wedge_weight_right strong_cast cast_assoc even_comm
  from RicciFlow.Analysis.Complex.LocalPotentialVolumeConvergence

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
private lemma scalar_support (f : Sc) :
    VanishesOff (ofFunction f f.contMDiff) (tsupport (⇑f)) := by
  intro x hx
  ext v
  change f x = 0
  exact image_eq_zero_of_notMem_tsupport hx

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
private lemma compact_weight {N : ℕ} (f : Sc) (F : Form E M N) :
    VanishesOff (f • F) (tsupport (⇑f)) := by
  intro x hx
  change f x • F x = 0
  rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
private lemma weak_positive (A : Form E M 2) (ha : IsClosedReal11 A)
    (hp : ∀ x v, v ≠ 0 → 0 < A x ![v, J x v]) : IsSemipositive11 A := by
  refine ⟨ha.2, fun x v => ?_⟩
  by_cases hv : v = 0
  · subst v
    exact le_of_eq ((A x).map_coord_zero 0 rfl).symm
  · exact (hp x v hv).le

omit [MeasurableSpace E] [BorelSpace E] in
private lemma eval_nonneg {n p : ℕ} (d : 2 + 2 * p = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hb : IsComplexOriented b)
    {A : Form E M 2} (ha : IsSemipositive11 A)
    {T : Form E M (2 * p)} (ht : IsStronglyPositive T) (x : M) :
    0 ≤ castForm d (wedge A T) x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) :=
  PositiveCone.wedge_apply_nonneg_of_isSemipositive11 (m := 2 * p) (by omega)
    b hb ha (by omega) (strong_cast (by omega : p = n - 1) T ht) x

variable [T2Space M] [SecondCountableTopology M]

private lemma compare_top {N : ℕ} (b : Module.Basis (Fin N) ℝ E)
    (F G : Form E M N) {K L : Set M} (hk : IsCompact K) (hl : IsCompact L)
    (hf : VanishesOff F K) (hg : VanishesOff G L)
    (hle : ∀ x, F x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) ≤
      G x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x))) :
    topIntegral b F ≤ topIntegral b G := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  have hp := PositiveIntegral.topIntegral_nonneg_of_apply_nonneg b (G + -F)
    (fun x => by
      change 0 ≤ G x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) +
        (-1) * F x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x))
      linarith only [hle x])
  rw [topIntegral_add b _ _ hl hk hg hf.neg, topIntegral_neg_form] at hp
  linarith only [hp]

private lemma scalar_transfer {n p : ℕ} (d : 2 + 2 * p = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E) (u χ : Sc) (hc : HasCompactSupport (⇑χ))
    (T : Form E M (2 * p)) (hd : exteriorDerivative T = 0)
    (hj : jPullback jPullbackSmooth T = T) :
    topIntegral b (χ • castForm d (wedge (manifoldDdc J u u.contMDiff) T)) =
      topIntegral b (u • castForm d (wedge (manifoldDdc J χ χ.contMDiff) T)) := by
  have e := ClosedMixedDdcTransfer.topIntegral_ddc_wedge_test
    (by omega : 2 + (0 + 2 * p) = n * 2) b u (ofFunction χ χ.contMDiff)
    ⟨_, hc, scalar_support χ⟩ T hd hj
  rw [wedge_scalar_left, castForm_wedge_right, castForm_castForm, wedge_weight_right,
    castForm_fun_smul, formDdc_ofFunction] at e
  exact e

private lemma first_bound {n p : ℕ} (d : 2 + 2 * p = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hb : IsComplexOriented b)
    (α η : Form E M 2) (ha : IsSemipositive11 α)
    (T : Form E M (2 * p)) (ht : IsStronglyPositive T)
    (f χ u : Sc) (hf : HasCompactSupport (⇑f)) (hc : HasCompactSupport (⇑χ))
    (hf1 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hc0 : ∀ x, 0 ≤ χ x)
    (hc1 : ∀ x ∈ tsupport (⇑f), χ x = 1) (H : ℝ)
    (hu : IsSemipositive11 (H • η + manifoldDdc J u u.contMDiff - α)) :
    topIntegral b (f • castForm d (wedge α T)) ≤
      H * topIntegral b (χ • castForm d (wedge η T)) +
        topIntegral b (χ • castForm d (wedge (manifoldDdc J u u.contMDiff) T)) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  let D := manifoldDdc J u u.contMDiff
  let A := castForm d (wedge α T)
  let Y := castForm d (wedge η T)
  let U := castForm d (wedge D T)
  have hs := (compact_weight χ Y).smul H
  have ht' := compact_weight χ U
  rw [← topIntegral_smul, ← topIntegral_add b _ _ hc hc hs ht']
  apply compare_top b _ _ hf hc (compact_weight f A) (hs.add ht')
  intro x
  let v := fun i => (b i : TangentSpace 𝓘(ℝ, E) x)
  have hle : f x ≤ χ x := by
    by_cases hx : x ∈ tsupport (⇑f)
    · rw [hc1 x hx]
      exact (hf1 x).2
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact hc0 x
  have hq := eval_nonneg d b hb hu ht x
  rw [sub_eq_add_neg] at hq
  change 0 ≤ castForm d (wedge (H • η + D + (-1 : ℝ) • α) T) x v at hq
  rw [add_wedge, add_wedge, smul_wedge, smul_wedge, castForm_add, castForm_add,
    castForm_smul, castForm_smul] at hq
  change 0 ≤ H * Y x v + U x v + (-1) * A x v at hq
  change f x * A x v ≤ H * (χ x * Y x v) + χ x * U x v
  apply (mul_le_mul_of_nonneg_right hle (eval_nonneg d b hb ha ht x)).trans
  linarith only [mul_nonneg (hc0 x) hq]

private lemma error_bound {n p : ℕ} (d : 2 + 2 * p = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hb : IsComplexOriented b)
    (η : Form E M 2) (he : IsSemipositive11 η)
    (T : Form E M (2 * p)) (ht : IsStronglyPositive T)
    (χ w u : Sc) (hc : HasCompactSupport (⇑χ)) (hw : HasCompactSupport (⇑w))
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x ∈ tsupport (⇑χ), w x = 1)
    (B ε : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) (hu : ∀ x, u x ∈ Icc (-B) 0)
    (hd : IsSemipositive11 (manifoldDdc J χ χ.contMDiff + ε • η)) :
    topIntegral b (u • castForm d (wedge (manifoldDdc J χ χ.contMDiff) T)) ≤
      B * ε * topIntegral b (w • castForm d (wedge η T)) := by
  let D := manifoldDdc J χ χ.contMDiff
  let L := castForm d (wedge D T)
  let Y := castForm d (wedge η T)
  have hD := vanishesOff_castForm_formDdc jPullbackSmooth (rfl : 0 + 2 = 2) hc
    (scalar_support χ)
  rw [castForm_rfl, formDdc_ofFunction] at hD
  have hL : VanishesOff L (tsupport (⇑χ)) :=
    vanishesOff_castForm _ (vanishesOff_wedge_left hD T)
  have hs : VanishesOff (u • L) (tsupport (⇑χ)) := by
    intro x hx
    change u x • L x = 0
    rw [hL x hx, smul_zero]
  rw [← topIntegral_smul]
  apply compare_top b _ _ hc hw hs ((compact_weight w Y).smul _)
  intro x
  let v := fun i => (b i : TangentSpace 𝓘(ℝ, E) x)
  have hy : 0 ≤ Y x v := eval_nonneg d b hb he ht x
  change u x * L x v ≤ B * ε * (w x * Y x v)
  by_cases hx : x ∈ tsupport (⇑χ)
  · rw [hw1 x hx, one_mul]
    have hq := eval_nonneg d b hb hd ht x
    rw [add_wedge, smul_wedge, castForm_add, castForm_smul] at hq
    change 0 ≤ L x v + ε * Y x v at hq
    linarith only [mul_nonpos_of_nonpos_of_nonneg (hu x).2 hq,
      mul_le_mul_of_nonneg_right (hu x).1 (mul_nonneg hε.le hy)]
  · rw [hL x hx]
    change u x * 0 ≤ _
    rw [mul_zero]
    exact mul_nonneg (mul_nonneg hB hε.le) (mul_nonneg (hw0 x) hy)

private lemma remove_factor {n p : ℕ} (d : 2 + 2 * p = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hb : IsComplexOriented b)
    (α η : Form E M 2) (ha : IsSemipositive11 α) (he : IsSemipositive11 η)
    (cut : nativeSmallLeviCutoffs η)
    (H B : ℝ) (u : Sc) (hh : 0 ≤ H) (hB : 0 ≤ B) (hu : ∀ x, u x ∈ Icc (-B) 0)
    (hd : IsSemipositive11 (H • η + manifoldDdc J u u.contMDiff - α))
    (T : Form E M (2 * p)) (ht : exteriorDerivative T = 0)
    (hj : jPullback jPullbackSmooth T = T) (hp : IsStronglyPositive T)
    (C : ℝ) (hc : nativeMassCeiling b (castForm d (wedge η T)) C) :
    nativeMassCeiling b (castForm d (wedge α T)) (H * C) := by
  intro f hf h1
  have hl : Tendsto (fun ε : ℝ => H * C + B * ε * C) (𝓝[>] 0) (𝓝 (H * C)) := by
    have id' : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (((id'.const_mul B).mul_const C).const_add (H * C))
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  obtain ⟨χ, hχ, hχ1, ho, hlevi⟩ := cut _ hf ε hε
  obtain ⟨w, hw, hw1, hwo, _⟩ := cut _ hχ 1 one_pos
  refine (first_bound d b hb α η ha T hp f χ u hf hχ h1 (fun x => (hχ1 x).1) ho H hd).trans ?_
  rw [scalar_transfer d b u χ hχ T ht hj]
  exact add_le_add (mul_le_mul_of_nonneg_left (hc χ hχ hχ1) hh)
    ((error_bound d b hb η he T hp χ w u hχ hw (fun x => (hw1 x).1) hwo B ε hB hε hu
      hlevi).trans (mul_le_mul_of_nonneg_left (hc w hw hw1) (mul_nonneg hB hε.le)))

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private lemma move_factor {p k N : ℕ} (d : 2 * (k + 1) + 2 * p = N)
    (A : Form E M 2) (T : Form E M (2 * p)) :
    castForm d (wedge (formWedgePow A (k + 1)) T) =
      castForm (by omega) (wedge A (castForm (by omega : 2 * k + 2 * p = 2 * (k + p))
        (wedge (formWedgePow A k) T))) := by
  rw [formWedgePow, castForm_wedge_left, castForm_castForm, cast_assoc,
    castForm_wedge_right, castForm_castForm]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private lemma place_factor {p k N : ℕ} (d : 2 * k + 2 * (p + 1) = N)
    (A η : Form E M 2) (T : Form E M (2 * p)) :
    castForm d (wedge (formWedgePow A k)
      (castForm (by omega : 2 + 2 * p = 2 * (p + 1)) (wedge η T))) =
      castForm (by omega) (wedge η (castForm (by omega : 2 * k + 2 * p = 2 * (k + p))
        (wedge (formWedgePow A k) T))) := by
  rw [castForm_wedge_right, castForm_castForm, ← cast_assoc (by omega),
    even_comm (formWedgePow A k) η, castForm_wedge_left, castForm_castForm, cast_assoc,
    castForm_wedge_right, castForm_castForm]

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [SecondCountableTopology M] in
private lemma extend_tail {p : ℕ}
    (A : Form E M 2) (ha : IsClosedReal11 A) (hp : ∀ x v, v ≠ 0 → 0 < A x ![v, J x v])
    (T : Form E M (2 * p)) (ht : exteriorDerivative T = 0)
    (hj : jPullback jPullbackSmooth T = T) (hs : IsStronglyPositive T) :
    let R := castForm (by omega : 2 + 2 * p = 2 * (p + 1)) (wedge A T)
    And (exteriorDerivative R = 0)
      (And (jPullback jPullbackSmooth R = R) (IsStronglyPositive R)) := by
  dsimp only
  refine ⟨?_, ?_, NativeMixedPositivity.isStronglyPositive_wedge A ha.2 hp T hs⟩
  · rw [exteriorDerivative_castForm, exteriorDerivative_wedge_eq_zero ha.1 ht, castForm_zero]
  · rw [jPullback_castForm, jPullback_wedge, jPullback_eq_self_of_isClosedReal11
      jPullbackSmooth ha, hj]

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [SecondCountableTopology M] in
private lemma power_tail {p : ℕ}
    (A : Form E M 2) (ha : IsClosedReal11 A) (hp : ∀ x v, v ≠ 0 → 0 < A x ![v, J x v])
    (T : Form E M (2 * p)) (ht : exteriorDerivative T = 0)
    (hj : jPullback jPullbackSmooth T = T) (hs : IsStronglyPositive T) (k : ℕ) :
    let R := castForm (by omega : 2 * k + 2 * p = 2 * (k + p)) (wedge (formWedgePow A k) T)
    And (exteriorDerivative R = 0)
      (And (jPullback jPullbackSmooth R = R) (IsStronglyPositive R)) := by
  dsimp only
  induction k with
  | zero =>
    rw [formWedgePow, castForm_wedge_left, castForm_castForm]
    have he := wedge_comm (oneForm E M) T
    simp only [Nat.zero_mul, pow_zero, one_smul, wedge_oneForm] at he
    change wedge (oneForm E M) T = castForm (by omega : 2 * p = 0 + 2 * p) T at he
    rw [he, castForm_castForm]
    refine ⟨?_, ?_, strong_cast (by omega : p = 0 + p) T hs⟩
    · rw [exteriorDerivative_castForm, ht, castForm_zero]
    · rw [jPullback_castForm, hj]
  | succ k ih =>
    have h := extend_tail A ha hp _ ih.1 ih.2.1 ih.2.2
    dsimp only at h
    rw [move_factor]
    refine ⟨?_, ?_, ?_⟩
    · rw [exteriorDerivative_castForm, exteriorDerivative_wedge_eq_zero ha.1 ih.1, castForm_zero]
    · rw [jPullback_castForm, jPullback_wedge, jPullback_eq_self_of_isClosedReal11
        jPullbackSmooth ha, ih.2.1]
    · simpa only [castForm_castForm] using
        strong_cast (by omega : k + p + 1 = k + 1 + p) _ h.2.2

/-- Remove each potential factor before the next cutoff is chosen.
All integrals in the induction are compact scalar tests. -/
theorem native_open_mass (α η : Form E M 2) : nativeOpenMassContract α η := by
  intro ha hap he hep cut H B u hh hB hu hd n k p d b hb T ht hj hp C hc
  induction k generalizing p with
  | zero =>
    rw [pow_zero, one_mul, formWedgePow]
    rw [formWedgePow] at hc
    exact hc
  | succ k ih =>
    have hw := extend_tail η he hep T ht hj hp
    have hc' := ih (p + 1) (by omega) _ hw.1 hw.2.1 hw.2.2 (by
      rw [place_factor]
      rw [move_factor] at hc
      exact hc)
    rw [place_factor] at hc'
    have ht' := power_tail α ha hap T ht hj hp k
    rw [move_factor, pow_succ', mul_assoc]
    exact remove_factor (by omega) b hb α η (weak_positive α ha hap)
      (weak_positive η he hep) cut H B u hh hB hu hd _ ht'.1 ht'.2.1 ht'.2.2 _ hc'

end DifferentialGeometry.PDE.RicciFlow
end
