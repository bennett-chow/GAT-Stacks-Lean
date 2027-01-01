/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence

/-!
# Original volume powers from locally uniform potentials

Native compact tests and cohomological masses control the actual open
mixed tails. No convergence of metric derivatives or volume densities is assumed.
-/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold.PotentialCurrent ComplexManifold.PotentialCurrent.PositivityStokes
open ComplexManifold.CompactMixedLinearBound
open scoped Manifold ContDiff Topology
open ComplexManifold.MixedPowerTranspose ComplexManifold.NativeMixedPowerExpansion
namespace ComplexManifold.LocalPotentialVolumeConvergence
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SecondCountableTopology M]
attribute [local instance] ComplexManifold.realIsManifold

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
private theorem one_tail_mass [CompactSpace M] (k : ℕ)
    (b : Module.Basis (Fin ((k + 1) * 2)) ℝ E) (hb : IsComplexOriented b)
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
          (pullback (Subtype.val : U → M) contMDiff_subtype_val (canonicalFundamentalForm g)) 1)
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
      UniformMixedTailMass.topIntegral_weighted_mixed_sum (by omega) b _ _ _ χ hχc]
    apply Finset.sum_le_sum
    intro l _
    have hl : l.val ≤ k := Nat.le_of_lt_succ l.isLt
    let T : Form E U (2 * (1 + l.val)) := castForm (by omega)
      (wedge (formWedgePow BU 1) (formWedgePow SU l.val))
    have hT : IsStronglyPositive T :=
      LocalPositivePowerComparison.isStronglyPositive_power_wedge BU hBUJ hBUp
        (formWedgePow SU l.val) (PositiveCone.isStronglyPositive_formWedgePow SU hSU hSUp _) 1
    have hbound := hlocal (k + 1) (k - l.val) (1 + l.val) (by omega) b hb T hT
      χ (fun x => (hχ x).1) hχK
    have hrot : castForm (by omega : 2 + (2 * l.val + 2 * (k - l.val)) = (k + 1) * 2)
        (χ • wedge (formWedgePow BU 1) (wedge (formWedgePow SU l.val)
          (formWedgePow W (k - l.val)))) =
        castForm (by omega) (χ • wedge (formWedgePow W (k - l.val)) T) := by
      rw [castForm_fun_smul, rotate (p := 1) (l := l.val) (q := k - l.val),
        ← castForm_fun_smul]
    rw [hrot]
    apply hbound.trans
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc.le _)
    let σ : Form E M ((k + 1) * 2) := castForm (by omega)
      (wedge (formWedgePow B (k - l.val + 1)) (formWedgePow S l.val))
    have hσ : ∀ x, 0 ≤ σ x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) := by
      intro x
      exact positive_monomial (r := k - l.val) (by omega) b hb B S hBJ hBp hS hSp x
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
    have he : k - l.val + 1 = k + 1 - l.val := by omega
    change |topIntegral b (castForm _ (wedge (formWedgePow B (k - l.val + 1))
      (formWedgePow S l.val)))| ≤ C
    rw [left_power_cast_congr he _ (by omega), hdef]
    exact hmass t ht ε hε φ ⟨l.val, by omega⟩

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [SecondCountableTopology M] in
private theorem ddc_closed (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    IsClosedReal11 (manifoldDdc J φ φ.contMDiff) := by
  constructor
  · exact exteriorDerivative_sq _
  · intro x v w
    have h := congrArg (fun A : Form E M 2 => A x ![v, w])
      (jPullback_manifoldDdc jPullbackSmooth φ φ.contMDiff)
    change manifoldDdc J φ φ.contMDiff x (fun i => J x (![v, w] i)) = _ at h
    have he : (fun i => J x (![v, w] i)) = ![J x v, J x w] := by
      ext i
      fin_cases i <;> rfl
    rw [he] at h
    exact h

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [SecondCountableTopology M] in
private theorem ddc_sub (φ ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    manifoldDdc J (φ - ψ) (φ - ψ).contMDiff =
      manifoldDdc J φ φ.contMDiff - manifoldDdc J ψ ψ.contMDiff := by
  have he : ofFunction (φ - ψ) (φ - ψ).contMDiff =
      ofFunction φ φ.contMDiff + (-1 : ℝ) • ofFunction ψ ψ.contMDiff := by
    apply ContMDiffSection.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro v
    change φ x - ψ x = φ x + (-1) * ψ x
    ring
  rw [← formDdc_ofFunction jPullbackSmooth (φ - ψ) (φ - ψ).contMDiff,
    he, formDdc_add, formDdc_smul, formDdc_ofFunction, formDdc_ofFunction, neg_one_smul]
  rfl

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SecondCountableTopology M] in
private theorem compact_error_sequence (u : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    {K : Set M} (hK : IsCompact K)
    (hu : TendstoUniformlyOn (fun j x => u j x) (fun _ => (0 : ℝ)) atTop K) :
    ∃ a : ℕ → ℝ, And (∀ j, 0 ≤ a j)
      (And (Tendsto a atTop (𝓝 0)) (∀ j x, x ∈ K → |u j x| ≤ a j)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F (j : ℕ) : C(K, ℝ) :=
    ⟨fun x => u j x, (u j).contMDiff.continuous.comp continuous_subtype_val⟩
  have hF : Tendsto F atTop (𝓝 0) := by
    apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    exact (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe).mp hu
  refine ⟨fun j => ‖F j‖, fun j => norm_nonneg _, ?_, ?_⟩
  · simpa only [norm_zero] using hF.norm
  · intro j x hx
    simpa only [Real.norm_eq_abs, F, ContinuousMap.coe_mk] using (F j).norm_coe_le_norm ⟨x, hx⟩

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem closed_add (A B : Form E M 2) (hA : IsClosedReal11 A)
    (hB : IsClosedReal11 B) : IsClosedReal11 (A + B) := by
  constructor
  · rw [exteriorDerivative_add, hA.1, hB.1, zero_add]
  · intro x v w
    change A x ![J x v, J x w] + B x ![J x v, J x w] = A x ![v, w] + B x ![v, w]
    rw [hA.2, hB.2]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem closed_smul (c : ℝ) (A : Form E M 2) (hA : IsClosedReal11 A) :
    IsClosedReal11 (c • A) := by
  constructor
  · rw [exteriorDerivative_smul, hA.1, smul_zero]
  · intro x v w
    change c * A x ![J x v, J x w] = c * A x ![v, w]
    rw [hA.2]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem closed_restrict (U : TopologicalSpace.Opens M) (A : Form E M 2)
    (hA : IsClosedReal11 A) :
    IsClosedReal11 (pullback (Subtype.val : U → M) contMDiff_subtype_val A) := by
  constructor
  · rw [← exteriorDerivative_pullback, hA.1]
    apply ContMDiffSection.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  · intro x v w
    have he (v w : TangentSpace 𝓘(ℝ, E) x) :
        pullback (Subtype.val : U → M) contMDiff_subtype_val A x ![v, w] = A (x : M) ![v, w] := by
      simp only [pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        Function.comp_def, mfderiv_subtype_val_apply]
      rfl
    rw [he, he]
    simp only [J, HolomorphicPullbackHarmonic.canonicalJ_restrictOpen]
    exact hA.2 (x : M) v w

set_option maxHeartbeats 800000 in
-- Original pullbacks and the mixed-degree pairing require explicit dependent transports.
private theorem linear_error_limit [CompactSpace M] (k : ℕ)
    (b : Module.Basis (Fin ((k + 1) * 2)) ℝ E) (hb : IsComplexOriented b)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (hB : exteriorDerivative (canonicalFundamentalForm g) = 0)
    (A₀ A₁ : Form E M 2) (hA₀ : exteriorDerivative A₀ = 0)
    (hA₁ : exteriorDerivative A₁ = 0) (τ : ℝ)
    (U : TopologicalSpace.Opens M) (W : Form E U 2)
    (hW : ∀ x v w, W x ![J x v, J x w] = W x ![v, w])
    (hWp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < W x ![v, J x v])
    {K : Set U} (hK : IsCompact K)
    (t ε : ℕ → ℝ) (ht : ∀ j, t j ∈ Icc 0 τ) (hε : ∀ j, ε j ∈ Icc (0 : ℝ) 1)
    (φ : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (S : ℕ → Form E M 2)
    (hdef : ∀ j, S j = (1 - t j / τ) • A₀ + (t j / τ) • A₁ +
      ε j • canonicalFundamentalForm g + manifoldDdc J (φ j) (φ j).contMDiff)
    (hS : ∀ j x v w, S j x ![J x v, J x w] = S j x ![v, w])
    (hSp : ∀ j x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < S j x ![v, J x v])
    (R : Form E U 2) (hRJ : ∀ x v w, R x ![J x v, J x w] = R x ![v, w])
    {L : Set U} (hL : IsCompact L) (hRL : VanishesOff R L)
    (χ : C^∞⟮𝓘(ℝ, E), U; ℝ⟯)
    (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hχK : tsupport (χ : U → ℝ) ⊆ K)
    (u : ℕ → C^∞⟮𝓘(ℝ, E), U; ℝ⟯) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hu : ∀ j x, x ∈ L → |u j x| ≤ a j * χ x)
    (halim : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun j => topIntegral (M := U) b (castForm (by omega)
      (u j • wedge R
        (mixedPowerSum (pullback (Subtype.val : U → M) contMDiff_subtype_val (S j)) W k))))
      atTop (𝓝 0) := by
  let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  let BU := canonicalFundamentalForm (g.restrictOpen U)
  let SU (j : ℕ) := pullback (Subtype.val : U → M) contMDiff_subtype_val (S j)
  have hgU := HolomorphicPullbackHarmonic.hermitian_restrictOpen g hg U
  have hχc : HasCompactSupport (χ : U → ℝ) := hK.of_isClosed_subset (isClosed_tsupport _) hχK
  obtain ⟨Q, hQ, hmass⟩ := one_tail_mass
    k b hb g hg hB A₀ A₁ hA₀ hA₁ τ U W hW hWp hK
  obtain ⟨C, hC, hbound⟩ := exists_uniform_weighted_linear_bound (g.restrictOpen U) hgU R hRJ hL hRL
  have hSU (j : ℕ) : ∀ x v w, SU j x ![J x v, J x w] = SU j x ![v, w] := by
    intro x v w
    have he (v w : TangentSpace 𝓘(ℝ, E) x) : SU j x ![v, w] = S j (x : M) ![v, w] := by
      simp only [SU, pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        Function.comp_def, mfderiv_subtype_val_apply]
      rfl
    rw [he, he]
    simp only [J, HolomorphicPullbackHarmonic.canonicalJ_restrictOpen]
    exact hS j (x : M) v w
  have hSUp (j : ℕ) : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < SU j x ![v, J x v] := by
    intro x v hv
    have he (w : TangentSpace 𝓘(ℝ, E) x) : SU j x ![v, w] = S j (x : M) ![v, w] := by
      simp only [SU, pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        Function.comp_def, mfderiv_subtype_val_apply]
      rfl
    rw [he]
    simp only [J, HolomorphicPullbackHarmonic.canonicalJ_restrictOpen]
    exact hSp j (x : M) v hv
  have hmass' (j : ℕ) : topIntegral (M := U) b (castForm (by omega)
      (χ • wedge BU (mixedPowerSum (SU j) W k))) ≤ Q := by
    have h := hmass (t j) (ht j) (ε j) (hε j) (φ j) (S j) (hdef j)
      (hS j) (hSp j) χ hχ hχK
    rw [HolomorphicPullbackHarmonic.fundamentalForm_restrictOpen] at h
    simpa only [formWedgePow, castForm_rfl, wedge_oneForm] using h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (g := fun j => a j * C * Q) (fun _ => norm_nonneg _)
  · intro j
    rw [Real.norm_eq_abs]
    exact (hbound (k + 1) k (by omega) b hb _
      (NativeMixedPositivity.isStronglyPositive_mixedPowerSum (SU j) W
        (hSU j) hW (hSUp j) hWp k) (u j) χ (a j) (ha j)
      (fun x => (hχ x).1) hχc (hu j)).trans
        (mul_le_mul_of_nonneg_left (hmass' j) (mul_nonneg (ha j) hC.le))
  · simpa only [zero_mul] using (halim.mul_const C).mul_const Q


omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem wedge_weight_right {p q : ℕ} (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (A : Form E M p) (B : Form E M q) : wedge A (f • B) = f • wedge A B := by
  apply ContMDiffSection.ext
  intro x
  exact ContinuousAlternatingMap.wedge_smul (f x) (A x) (B x) (ContinuousLinearMap.mul ℝ ℝ)

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem wedge_weight_left {p q : ℕ} (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (A : Form E M p) (B : Form E M q) : wedge (f • A) B = f • wedge A B := by
  apply ContMDiffSection.ext
  intro x
  exact ContinuousAlternatingMap.smul_wedge (f x) (A x) (B x) (ContinuousLinearMap.mul ℝ ℝ)

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem wedge_scalar_right {p : ℕ} (A : Form E M p)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : wedge A (ofFunction f f.contMDiff) = f • A := by
  have he : ofFunction f f.contMDiff = f • oneForm E M := by
    ext x v
    change f x = f x * 1
    ring
  rw [he, wedge_weight_right, wedge_oneForm]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem wedge_scalar_left {p : ℕ} (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (A : Form E M p) : wedge (ofFunction f f.contMDiff) A =
      castForm (by omega : p = 0 + p) (f • A) := by
  have he := wedge_comm (ofFunction f f.contMDiff) A
  simp only [Nat.zero_mul, pow_zero, one_smul, wedge_scalar_right] at he
  exact he

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem weighted_support {p N : ℕ} (h : p = N)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (A : Form E M p) :
    VanishesOff (castForm h (f • A)) (tsupport (f : M → ℝ)) := by
  intro x hx
  ext v
  change f x * A x (v ∘ finCongr h) = 0
  rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

set_option maxHeartbeats 1600000 in
-- Native open pullbacks and all dependent degree casts are elaborated together.
/-- Original positive affine regularizations converge against every compact scalar volume test. -/
theorem tendsto_volume_of_locally_uniform_potentials [CompactSpace M]
    (k : ℕ) (b : Module.Basis (Fin ((k + 1) * 2)) ℝ E) (hb : IsComplexOriented b)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (hB : exteriorDerivative (canonicalFundamentalForm g) = 0)
    (A₀ A₁ : Form E M 2) (hA₀ : IsClosedReal11 A₀) (hA₁ : IsClosedReal11 A₁)
    (τ t : ℝ) (ht : t ∈ Icc 0 τ)
    (U : TopologicalSpace.Opens M) (Φ : C^∞⟮𝓘(ℝ, E), U; ℝ⟯) (W : Form E U 2)
    (hWdef : W = (1 - t / τ) • pullback (Subtype.val : U → M) contMDiff_subtype_val A₀ +
      (t / τ) • pullback (Subtype.val : U → M) contMDiff_subtype_val A₁ +
      manifoldDdc J Φ Φ.contMDiff)
    (hWp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < W x ![v, J x v])
    (ε : ℕ → ℝ) (hε : ∀ j, ε j ∈ Icc (0 : ℝ) 1) (hεlim : Tendsto ε atTop (𝓝 0))
    (φ : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (S : ℕ → Form E M 2)
    (hSdef : ∀ j, S j = (1 - t / τ) • A₀ + (t / τ) • A₁ +
      ε j • canonicalFundamentalForm g + manifoldDdc J (φ j) (φ j).contMDiff)
    (hSp : ∀ j x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < S j x ![v, J x v])
    (hconv : ∀ K : Set U, IsCompact K →
      TendstoUniformlyOn (fun j (x : U) => φ j (x : M)) (Φ : U → ℝ) atTop K)
    (f : C^∞⟮𝓘(ℝ, E), U; ℝ⟯) (hf : HasCompactSupport (f : U → ℝ)) :
    Tendsto (fun j => topIntegral (M := U) b (castForm (by omega)
      (f • formWedgePow (pullback (Subtype.val : U → M) contMDiff_subtype_val (S j)) (k + 1))))
      atTop (𝓝 (topIntegral (M := U) b (castForm (by omega)
        (f • formWedgePow W (k + 1))))) := by
  let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  let BU := canonicalFundamentalForm (g.restrictOpen U)
  let SU (j : ℕ) := pullback (Subtype.val : U → M) contMDiff_subtype_val (S j)
  let ρ (j : ℕ) : C^∞⟮𝓘(ℝ, E), U; ℝ⟯ :=
    ⟨(φ j : M → ℝ) ∘ (Subtype.val : U → M), (φ j).contMDiff.comp contMDiff_subtype_val⟩
  let u (j : ℕ) : C^∞⟮𝓘(ℝ, E), U; ℝ⟯ := ρ j - Φ
  have hBJ : IsClosedReal11 (canonicalFundamentalForm g) := ⟨hB, fun x v w => by
    simp only [canonicalFundamentalForm_apply g hg]
    exact hg x (J x v) w⟩
  have hθ := closed_add _ _ (closed_smul (1 - t / τ) A₀ hA₀) (closed_smul (t / τ) A₁ hA₁)
  have hS (j : ℕ) : IsClosedReal11 (S j) := by
    rw [hSdef j]
    exact closed_add _ _ (closed_add _ _ hθ (closed_smul (ε j) _ hBJ)) (ddc_closed (φ j))
  have hW : IsClosedReal11 W := by
    rw [hWdef]
    exact closed_add _ _ (closed_add _ _
      (closed_smul _ _ (closed_restrict U A₀ hA₀))
      (closed_smul _ _ (closed_restrict U A₁ hA₁))) (ddc_closed Φ)
  have hSW (j : ℕ) : SU j - W = ε j • BU + manifoldDdc J (u j) (u j).contMDiff := by
    dsimp only [SU, u]
    rw [hSdef j, hWdef, pullback_add, pullback_add, pullback_add,
      pullback_smul, pullback_smul, pullback_smul,
      LocalPotentialEnergyConvergence.manifoldDdc_pullback_subtypeVal,
      HolomorphicPullbackHarmonic.fundamentalForm_restrictOpen,
      ddc_sub]
    change (_ + _ + ε j • BU + manifoldDdc J (ρ j) (ρ j).contMDiff) -
      (_ + _ + manifoldDdc J Φ Φ.contMDiff) = _
    abel
  have huconv : TendstoUniformlyOn (fun j x => u j x) (fun _ => (0 : ℝ)) atTop
      (tsupport (f : U → ℝ)) := by
    have hconst : TendstoUniformlyOn (fun _ : ℕ => (Φ : U → ℝ)) Φ atTop
        (tsupport (f : U → ℝ)) := by
      intro V hV
      exact Eventually.of_forall fun _ x _ => refl_mem_uniformity hV
    have h := (hconv _ hf).sub hconst
    change TendstoUniformlyOn (fun j (x : U) => φ j (x : M) - Φ x)
      (fun x => Φ x - Φ x) atTop (tsupport (f : U → ℝ)) at h
    have hu_eq (j : ℕ) : (u j : U → ℝ) = fun (x : U) => φ j (x : M) - Φ x := rfl
    simp_rw [hu_eq]
    simpa only [sub_self] using h
  obtain ⟨a, ha, halim, hau⟩ := compact_error_sequence u hf huconv
  obtain ⟨χ, hχc, hχ, hχone⟩ := CompactMixedLinearBound.exists_compact_cutoff (E := E) hf
  have hlocal (j : ℕ) (x : U) (hx : x ∈ tsupport (f : U → ℝ)) :
      |u j x| ≤ a j * χ x := by rw [hχone hx, mul_one]; exact hau j x hx
  have hBUJ : ∀ x v w, BU x ![J x v, J x w] = BU x ![v, w] := by
    intro x v w
    have hgU := HolomorphicPullbackHarmonic.hermitian_restrictOpen g hg U
    simp only [BU, canonicalFundamentalForm_apply (g.restrictOpen U) hgU]
    exact hgU x (J x v) w
  let R := f • BU
  have hRJ : ∀ x v w, R x ![J x v, J x w] = R x ![v, w] := by
    intro x v w
    change f x * BU x ![J x v, J x w] = f x * BU x ![v, w]
    rw [hBUJ]
  have hRK : VanishesOff R (tsupport (f : U → ℝ)) := weighted_support rfl f BU
  let e (j : ℕ) : C^∞⟮𝓘(ℝ, E), U; ℝ⟯ := ⟨fun _ => ε j, contMDiff_const⟩
  have heK (j : ℕ) (x : U) (hx : x ∈ tsupport (f : U → ℝ)) :
      |e j x| ≤ |ε j| * χ x := by
    change |ε j| ≤ |ε j| * χ x
    rw [hχone hx, mul_one]
  have hεerror := linear_error_limit k b hb g hg hB A₀ A₁ hA₀.1 hA₁.1 τ U W hW.2 hWp
    hχc (fun _ => t) ε (fun _ => ht) hε φ S hSdef (fun j => (hS j).2) hSp
    R hRJ hf hRK χ hχ (Subset.refl _) e (fun j => |ε j|) (fun j => abs_nonneg _) heK
    (by simpa only [abs_zero] using hεlim.abs)
  have h0 : VanishesOff (ofFunction f f.contMDiff) (tsupport (f : U → ℝ)) := by
    intro x hx
    ext v
    change f x = 0
    exact image_eq_zero_of_notMem_tsupport hx
  have hD := vanishesOff_castForm_formDdc jPullbackSmooth (rfl : 0 + 2 = 2) hf h0
  rw [castForm_rfl, formDdc_ofFunction] at hD
  have hpotential := linear_error_limit k b hb g hg hB A₀ A₁ hA₀.1 hA₁.1 τ U W hW.2 hWp
    hχc (fun _ => t) ε (fun _ => ht) hε φ S hSdef (fun j => (hS j).2) hSp
    (manifoldDdc J f f.contMDiff) (ddc_closed f).2 hf hD
    χ hχ (Subset.refl _) u a ha hlocal halim
  let Q (j : ℕ) := topIntegral (M := U) b (castForm (by omega)
    (f • (formWedgePow (SU j) (k + 1) - formWedgePow W (k + 1))))
  have hQ : Tendsto Q atTop (𝓝 0) := by
    have hl := hεerror.add hpotential
    simp only [add_zero] at hl
    apply hl.congr'
    apply Eventually.of_forall
    intro j
    have he := MixedPowerTranspose.topIntegral_pow_sub
      (by omega : 2 * (k + 1) + 0 = (k + 1) * 2) b (SU j) W BU
      (closed_restrict U (S j) (hS j)) hW (ε j) (u j) (hSW j)
      (ofFunction f f.contMDiff) ⟨_, hf, h0⟩
    rw [wedge_scalar_right, wedge_scalar_left, castForm_wedge_right, castForm_castForm,
      wedge_weight_right, ← wedge_weight_left, formDdc_ofFunction,
      ← castForm_fun_smul] at he
    have heconst : e j • wedge R (mixedPowerSum (SU j) W k) =
        ε j • wedge R (mixedPowerSum (SU j) W k) := by
      apply ContMDiffSection.ext
      intro x
      rfl
    change topIntegral (M := U) b (castForm (by omega)
      (e j • wedge R (mixedPowerSum (SU j) W k))) +
      topIntegral (M := U) b (castForm (by omega)
        (u j • wedge (manifoldDdc J f f.contMDiff) (mixedPowerSum (SU j) W k))) = Q j
    rw [heconst, castForm_smul, topIntegral_smul]
    exact he.symm
  let V := topIntegral (M := U) b (castForm (by omega)
    (f • formWedgePow W (k + 1)))
  have hlim := hQ.add_const V
  simp only [zero_add] at hlim
  apply hlim.congr'
  apply Eventually.of_forall
  intro j
  have he : Q j = topIntegral (M := U) b (castForm (by omega)
      (f • formWedgePow (SU j) (k + 1))) - V := by
    dsimp only [Q]
    rw [sub_eq_add_neg]
    change topIntegral (M := U) b (castForm _
      (f • (formWedgePow (SU j) (k + 1) + (-1 : ℝ) • formWedgePow W (k + 1)))) = _
    have hs : f • ((-1 : ℝ) • formWedgePow W (k + 1)) =
        (-1 : ℝ) • (f • formWedgePow W (k + 1)) := by
      ext x v
      change f x * ((-1) * _) = (-1) * (f x * _)
      ring
    rw [smul_add, hs, castForm_add, castForm_smul,
      topIntegral_add b _ _ hf hf (weighted_support _ f _) ((weighted_support _ f _).smul (-1)),
      topIntegral_smul]
    change _ + (-1) * V = _ - V
    ring
  change Q j + V = _
  rw [he, sub_add_cancel]

end ComplexManifold.LocalPotentialVolumeConvergence
