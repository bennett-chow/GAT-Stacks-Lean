/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.OpenPositiveMassComparison
import RicciFlow.Analysis.Complex.UniformComplementaryMass
import RicciFlow.Analysis.Complex.NativeMixedPowerExpansion
import RicciFlow.Analysis.Complex.HolomorphicPullbackHarmonic

/-!
# Uniform original mixed-tail masses

Actual local mixed tails are controlled by original ambient cohomological
masses, preserving compact cutoffs and the restricted metric and measure.
-/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold.PotentialCurrent
open scoped Manifold ContDiff Topology
open ComplexManifold.MixedPowerTranspose ComplexManifold.NativeMixedPowerExpansion
namespace ComplexManifold.UniformMixedTailMass
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SecondCountableTopology M]
attribute [local instance] ComplexManifold.realIsManifold

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem weighted_support {q N : ℕ} (h : q = N)
    (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (T : Form E M q) {K : Set M}
    (hχK : tsupport (χ : M → ℝ) ⊆ K) : VanishesOff (castForm h (χ • T)) K := by
  intro x hx
  apply ContinuousAlternatingMap.ext
  intro v
  change χ x * T x (v ∘ finCongr h) = 0
  rw [image_eq_zero_of_notMem_tsupport (fun hx' => hx (hχK hx')), zero_mul]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem cast_assoc {a b c N : ℕ} (h : a + b + c = N)
    (A : Form E M a) (B : Form E M b) (T : Form E M c) :
    castForm h (wedge (wedge A B) T) =
      castForm (by omega) (wedge A (wedge B T)) := by
  have he := wedge_assoc A B T
  change castForm (by omega : a + (b + c) = a + b + c)
    (wedge A (wedge B T)) = wedge (wedge A B) T at he
  rw [← he, castForm_castForm]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem even_comm {p q : ℕ} (A : Form E M (2 * p)) (B : Form E M q) :
    wedge A B = castForm (by omega) (wedge B A) := by
  have he := wedge_comm A B
  have hs : (-1 : ℝ) ^ (2 * p * q) = 1 := by
    rw [Nat.mul_assoc, pow_mul]
    norm_num
  rw [hs, one_smul] at he
  exact he

private def weightedPairing {n p k : ℕ} (hdeg : 2 * p + 2 * k = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E) (η : Form E M (2 * p))
    (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hχ : HasCompactSupport (χ : M → ℝ)) :
    Form E M (2 * k) →ₗ[ℝ] ℝ := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  refine { toFun := fun T => topIntegral b (castForm hdeg (χ • wedge η T))
           map_add' := ?_, map_smul' := ?_ }
  · intro A B
    rw [wedge_add, smul_add, castForm_add]
    exact topIntegral_add b _ _ hχ hχ
      (weighted_support hdeg χ _ (Subset.refl _))
      (weighted_support hdeg χ _ (Subset.refl _))
  · intro c A
    change topIntegral b (castForm hdeg (χ • wedge η (c • A))) =
      c * topIntegral b (castForm hdeg (χ • wedge η A))
    have hs : χ • (c • wedge η A) = c • (χ • wedge η A) := by
      apply ContMDiffSection.ext
      intro x
      apply ContinuousAlternatingMap.ext
      intro v
      change χ x * (c * (wedge η A) x v) = c * (χ x * (wedge η A) x v)
      ring
    rw [wedge_smul, hs, castForm_smul, topIntegral_smul]

/-- Compact support justifies the finite expansion inside the original integral. -/
theorem topIntegral_weighted_mixed_sum {n p k : ℕ}
    (hdeg : 2 * p + 2 * k = n * 2) (b : Module.Basis (Fin (n * 2)) ℝ E)
    (η : Form E M (2 * p)) (S W : Form E M 2)
    (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hχ : HasCompactSupport (χ : M → ℝ)) :
    topIntegral b (castForm hdeg (χ • wedge η (mixedPowerSum S W k))) =
      ∑ l : Fin (k + 1), topIntegral b (castForm (by have := l.isLt; omega)
        (χ • wedge η (wedge (formWedgePow S l.val) (formWedgePow W (k - l.val))))) := by
  change weightedPairing hdeg b η χ hχ (mixedPowerSum S W k) = _
  rw [mixedPowerSum_eq_sum, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  change topIntegral b (castForm hdeg (χ • wedge η (castForm _
    (wedge (formWedgePow S l.val) (formWedgePow W (k - l.val)))))) = _
  rw [castForm_wedge_right, ← castForm_fun_smul, castForm_castForm]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem rotate {p l q N : ℕ} (h : 2 * p + (2 * l + 2 * q) = N)
    (A : Form E M (2 * p)) (T : Form E M (2 * l)) (R : Form E M (2 * q)) :
    castForm h (wedge A (wedge T R)) =
      castForm (by omega) (wedge R (castForm (by omega : 2 * p + 2 * l = 2 * (p + l))
        (wedge A T))) := by
  rw [castForm_wedge_right, castForm_castForm]
  rw [even_comm T R, castForm_wedge_right, castForm_castForm,
    ← cast_assoc (by omega), even_comm A R, castForm_wedge_left,
    castForm_castForm, cast_assoc]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem join_powers {q p l N : ℕ} (h : 2 * q + 2 * (p + l) = N)
    (B : Form E M 2) (T : Form E M (2 * l)) :
    castForm h (wedge (formWedgePow B q)
      (castForm (by omega : 2 * p + 2 * l = 2 * (p + l)) (wedge (formWedgePow B p) T))) =
      castForm (by omega) (wedge (formWedgePow B (q + p)) T) := by
  rw [castForm_wedge_right, castForm_castForm, ← cast_assoc (by omega)]
  have hp := formWedgePow_add B q p
  have he := congrArg (fun A => castForm (by omega : 2 * (q + p) + 2 * l = N)
    (wedge A T)) hp
  simpa only [castForm_wedge_left, castForm_castForm] using he

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem strong_cast {p q : ℕ} (h : p = q) (T : Form E M (2 * p))
    (hT : IsStronglyPositive T) :
    IsStronglyPositive (castForm (congrArg (fun r => 2 * r) h) T) := by
  subst q
  simpa only [castForm_rfl] using hT

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [SecondCountableTopology M] in
private theorem positive_monomial {r l n : ℕ} (h : 2 * (r + 1) + 2 * l = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hb : IsComplexOriented b)
    (B S : Form E M 2)
    (hB : ∀ x v w, B x ![J x v, J x w] = B x ![v, w])
    (hBp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < B x ![v, J x v])
    (hS : ∀ x v w, S x ![J x v, J x w] = S x ![v, w])
    (hSp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < S x ![v, J x v]) (x : M) :
    0 ≤ castForm h (wedge (formWedgePow B (r + 1)) (formWedgePow S l)) x
      (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) := by
  have htail := LocalPositivePowerComparison.isStronglyPositive_power_wedge B hB hBp
    (formWedgePow S l) (PositiveCone.isStronglyPositive_formWedgePow S hS hSp l) r
  have hsemi : IsSemipositive11 B := ⟨hB, fun x v => by
    by_cases hv : v = 0
    · subst v
      rw [(B x).map_coord_zero 0 (by simp)]
    · exact (hBp x v hv).le⟩
  have htail' := strong_cast (by omega : r + l = n - 1) _ htail
  have hp := PositiveCone.wedge_apply_nonneg_of_isSemipositive11
    (m := 2 * (r + l)) (by omega) b hb hsemi (by omega) htail' x
  simpa only [formWedgePow.eq_2, castForm_wedge_left, castForm_wedge_right,
    castForm_castForm, cast_assoc] using hp

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem pullback_two (U : TopologicalSpace.Opens M) (S : Form E M 2)
    (x : U) (v w : TangentSpace 𝓘(ℝ, E) x) :
    pullback (Subtype.val : U → M) contMDiff_subtype_val S x ![v, w] =
      S (x : M) ![v, w] := by
  simp only [pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def, mfderiv_subtype_val_apply]
  rfl

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem left_power_cast_congr {q r l N : ℕ} (hq : q = r)
    (h : 2 * q + 2 * l = N) (h' : 2 * r + 2 * l = N)
    (B S : Form E M 2) :
    castForm h (wedge (formWedgePow B q) (formWedgePow S l)) =
      castForm h' (wedge (formWedgePow B r) (formWedgePow S l)) := by
  subst r
  rfl

set_option maxHeartbeats 800000 in
-- The assembly elaborates several dependent degree casts and restricted-manifold instances.
/-- One produced bound controls the actual open mixed tail over all affine sources. -/
theorem exists_uniform_affine_mixed_tail_mass [CompactSpace M] (k : ℕ)
    (b : Module.Basis (Fin ((k + 2) * 2)) ℝ E) (hb : IsComplexOriented b)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (hB : exteriorDerivative (canonicalFundamentalForm g) = 0)
    (A₀ A₁ : Form E M 2) (hA₀ : exteriorDerivative A₀ = 0)
    (hA₁ : exteriorDerivative A₁ = 0) (τ : ℝ)
    (U : TopologicalSpace.Opens M) (W : Form E U 2)
    (hW : ∀ x v w, W x ![J x v, J x w] = W x ![v, w])
    (hWp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < W x ![v, J x v])
    {K : Set U} (hK : IsCompact K) :
    ∃ C : ℝ, And (0 < C) (∀ t ∈ Icc 0 τ, ∀ ε ∈ Icc (0 : ℝ) 1,
      ∀ φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ∀ S : Form E M 2,
      S = (1 - t / τ) • A₀ + (t / τ) • A₁ + ε • canonicalFundamentalForm g +
        manifoldDdc J φ φ.contMDiff →
      (∀ x v w, S x ![J x v, J x w] = S x ![v, w]) →
      (∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < S x ![v, J x v]) →
      ∀ χ : C^∞⟮𝓘(ℝ, E), U; ℝ⟯, (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
      tsupport (χ : U → ℝ) ⊆ K →
      topIntegral (M := U) b (castForm (by omega)
        (χ • wedge (formWedgePow
          (pullback (Subtype.val : U → M) contMDiff_subtype_val (canonicalFundamentalForm g)) 2)
          (mixedPowerSum (pullback (Subtype.val : U → M) contMDiff_subtype_val S) W k))) ≤ C) := by
  let B := canonicalFundamentalForm g
  let BU := canonicalFundamentalForm (g.restrictOpen U)
  have hgU := HolomorphicPullbackHarmonic.hermitian_restrictOpen g hg U
  have hBJ : ∀ x v w, B x ![J x v, J x w] = B x ![v, w] := by
    intro x v w
    simp only [B, canonicalFundamentalForm_apply g hg]
    exact hg x (J x v) w
  have hBp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < B x ![v, J x v] := by
    intro x v hv
    rw [show B = canonicalFundamentalForm g from rfl, canonicalFundamentalForm_apply g hg, hg]
    exact g.pos x v hv
  have hBUJ : ∀ x v w, BU x ![J x v, J x w] = BU x ![v, w] := by
    intro x v w
    simp only [BU, canonicalFundamentalForm_apply (g.restrictOpen U) hgU]
    exact hgU x (J x v) w
  have hBUp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < BU x ![v, J x v] := by
    intro x v hv
    rw [show BU = canonicalFundamentalForm (g.restrictOpen U) from rfl,
      canonicalFundamentalForm_apply (g.restrictOpen U) hgU, hgU]
    exact (g.restrictOpen U).pos x v hv
  obtain ⟨c, hc, hlocal⟩ := OpenPositiveMassComparison.exists_weighted_power_domination
    (g.restrictOpen U) hgU W hW hWp hK
  obtain ⟨C, hC, hmass⟩ := UniformComplementaryMass.exists_uniform_affine_complementary_masses
    b B A₀ A₁ hB hA₀ hA₁ τ
  refine ⟨∑ l : Fin (k + 1), c^(k - l.val) * C, ?_, ?_⟩
  · exact Finset.sum_pos (fun l _ => mul_pos (pow_pos hc _) hC) Finset.univ_nonempty
  · intro t ht ε hε φ S hdef hS hSp χ hχ hχK
    let SU := pullback (Subtype.val : U → M) contMDiff_subtype_val S
    have hSU : ∀ x v w, SU x ![J x v, J x w] = SU x ![v, w] := by
      intro x v w
      dsimp only [SU]
      rw [pullback_two U S x (J x v) (J x w), pullback_two U S x v w]
      simp only [J, HolomorphicPullbackHarmonic.canonicalJ_restrictOpen]
      exact hS (x : M) v w
    have hSUp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < SU x ![v, J x v] := by
      intro x v hv
      dsimp only [SU]
      rw [pullback_two U S x v (J x v)]
      simp only [J, HolomorphicPullbackHarmonic.canonicalJ_restrictOpen]
      exact hSp (x : M) v hv
    have hχc : HasCompactSupport (χ : U → ℝ) := hK.of_isClosed_subset (isClosed_tsupport _) hχK
    rw [HolomorphicPullbackHarmonic.fundamentalForm_restrictOpen,
      topIntegral_weighted_mixed_sum (by omega) b _ _ _ χ hχc]
    apply Finset.sum_le_sum
    intro l _
    have hl : l.val ≤ k := Nat.le_of_lt_succ l.isLt
    let T : Form E U (2 * (2 + l.val)) := castForm (by omega)
      (wedge (formWedgePow BU 2) (formWedgePow SU l.val))
    have hT : IsStronglyPositive T :=
      LocalPositivePowerComparison.isStronglyPositive_power_wedge BU hBUJ hBUp
        (formWedgePow SU l.val) (PositiveCone.isStronglyPositive_formWedgePow SU hSU hSUp _) 2
    have hbound := hlocal (k + 2) (k - l.val) (2 + l.val) (by omega) b hb T hT
      χ (fun x => (hχ x).1) hχK
    have hrot : castForm (by omega : 4 + (2 * l.val + 2 * (k - l.val)) = (k + 2) * 2)
        (χ • wedge (formWedgePow BU 2) (wedge (formWedgePow SU l.val)
          (formWedgePow W (k - l.val)))) =
        castForm (by omega) (χ • wedge (formWedgePow W (k - l.val)) T) := by
      rw [castForm_fun_smul, rotate (p := 2) (l := l.val) (q := k - l.val),
        ← castForm_fun_smul]
    rw [hrot]
    apply hbound.trans
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc.le _)
    let σ : Form E M ((k + 2) * 2) := castForm (by omega)
      (wedge (formWedgePow B (k - l.val + 2)) (formWedgePow S l.val))
    have hσ : ∀ x, 0 ≤ σ x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) := by
      intro x
      exact positive_monomial (r := k - l.val + 1) (by omega) b hb B S hBJ hBp hS hSp x
    have hrestriction : castForm (by omega)
        (χ • wedge (formWedgePow BU (k - l.val)) T) =
        χ • pullback (Subtype.val : U → M) contMDiff_subtype_val σ := by
      dsimp only [T]
      rw [castForm_fun_smul, join_powers]
      have hBU := HolomorphicPullbackHarmonic.fundamentalForm_restrictOpen g U
      change pullback (Subtype.val : U → M) contMDiff_subtype_val B = BU at hBU
      rw [← hBU, formWedgePow_pullback_subtypeVal, show SU =
        pullback (Subtype.val : U → M) contMDiff_subtype_val S from rfl,
        formWedgePow_pullback_subtypeVal, ← pullback_wedge, castForm_pullback_subtypeVal]
    change topIntegral (M := U) b (castForm _
      (χ • wedge (formWedgePow BU (k - l.val)) T)) ≤ C
    rw [hrestriction]
    apply (OpenPositiveMassComparison.topIntegral_cutoff_pullback_le g U b σ hσ χ hχ hχc).trans
    apply (le_abs_self _).trans
    have he : k - l.val + 2 = k + 2 - l.val := by omega
    change |topIntegral b (castForm _ (wedge (formWedgePow B (k - l.val + 2))
      (formWedgePow S l.val)))| ≤ C
    rw [left_power_cast_congr he _ (by omega), hdef]
    exact hmass t ht ε hε φ ⟨l.val, by omega⟩

end ComplexManifold.UniformMixedTailMass
