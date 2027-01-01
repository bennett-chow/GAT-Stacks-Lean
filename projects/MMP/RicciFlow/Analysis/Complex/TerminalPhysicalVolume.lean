/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.LocalPotentialVolumeConvergence

/-! # Uniform finite original terminal volume from local potential limits -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry ComplexManifold
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure
open ComplexManifold.PotentialCurrent ComplexManifold.PotentialCurrent.PositivityStokes
open scoped Manifold ContDiff Topology
namespace ComplexManifold.TerminalPhysicalVolume
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SecondCountableTopology M]
attribute [local instance] ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Exact original physical-volume normalization for a compact smooth scalar test. -/
theorem integral_compact_support_volume {n N : ℕ} (hd : Module.finrank ℂ E = n + 1)
    (hN : N = 2 * (n + 1)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (b : Module.Basis (Fin N) ℝ E)
    (hb : MixedTrace.IsComplexPairedBasis (b.reindex (finCongr hN)))
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hf : HasCompactSupport (f : M → ℝ)) :
    let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
    And (Integrable (f : M → ℝ) (riemannianVolumeMeasure 𝓘(ℝ, E) M g))
      ((∫ x, f x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) =
        ((n + 1).factorial : ℝ)⁻¹ * topIntegral b (castForm (by omega)
          (f • formWedgePow (canonicalFundamentalForm g) (n + 1)))) := by
  subst N
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hi : Integrable (f : M → ℝ) μ :=
    f.contMDiff.continuous.integrable_of_hasCompactSupport hf
  have hb' : MixedTrace.IsComplexPairedBasis b := by simpa using hb
  have hJ : ∀ x v w, canonicalFundamentalForm g x ![J x v, J x w] =
      canonicalFundamentalForm g x ![v, w] := by
    intro x v w
    simp only [canonicalFundamentalForm_apply g hg]
    exact hg x (J x v) w
  have he := (NativePhysicalEnergyIntegral.integral_mul_complexTrace hd g
    (canonicalFundamentalForm g) hg hJ b hb' f hf).2
  simp_rw [MixedTrace.complexTrace_fundamentalForm hd g hg] at he
  rw [integral_mul_const] at he
  change (∫ x, f x ∂μ) * ((n : ℝ) + 1) = (n.factorial : ℝ)⁻¹ *
    topIntegral b (f • formWedgePow (canonicalFundamentalForm g) (n + 1)) at he
  refine ⟨hi, ?_⟩
  simp only [castForm_rfl]
  rw [inv_mul_eq_div, eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero (n + 1))]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc
    _ = ((∫ x, f x ∂μ) * ((n : ℝ) + 1)) * (n.factorial : ℝ) := by ring
    _ = ((n.factorial : ℝ)⁻¹ *
        topIntegral b (f • formWedgePow (canonicalFundamentalForm g) (n + 1))) *
        (n.factorial : ℝ) := by rw [he]
    _ = _ := by field_simp

omit [MeasurableSpace E] [BorelSpace E] in
private theorem volume_bound_of_compact_tests [LocallyCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (C : ℝ) (hC : ∀ f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      HasCompactSupport (f : M → ℝ) → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      (∫ x, f x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) ≤ C) :
    let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
    (riemannianVolumeMeasure 𝓘(ℝ, E) M g) Set.univ ≤ ENNReal.ofReal C := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : Measure.Regular μ := riemannianVolumeMeasure_regular g
  change μ Set.univ ≤ ENNReal.ofReal C
  rw [isOpen_univ.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun _ => iSup_le fun hK => ?_
  obtain ⟨f, hf, hrange, hone⟩ := CompactMixedLinearBound.exists_compact_cutoff (E := E) hK
  have hi : Integrable (f : M → ℝ) μ :=
    f.contMDiff.continuous.integrable_of_hasCompactSupport hf
  have hreal : (μ K).toReal ≤ ∫ x, f x ∂μ := by
    calc
      _ = ∫ _x in K, (1 : ℝ) ∂μ := by simp [Measure.real]
      _ = ∫ x in K, f x ∂μ := setIntegral_congr_fun hK.isClosed.measurableSet
        (fun x hx => (hone hx).symm)
      _ ≤ ∫ x, f x ∂μ := setIntegral_le_integral hi (ae_of_all _ fun x => (hrange x).1)
  calc
    μ K = ENNReal.ofReal (μ K).toReal := (ENNReal.ofReal_toReal hK.measure_lt_top.ne).symm
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hreal.trans (hC f hf hrange))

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


omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [SecondCountableTopology M] in
private theorem positive_top_power (k : ℕ)
    (b : Module.Basis (Fin ((k + 1) * 2)) ℝ E) (hb : IsComplexOriented b)
    (S : Form E M 2) (hS : IsClosedReal11 S)
    (hSp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < S x ![v, J x v]) (x : M) :
    0 ≤ castForm (by omega : 2 * (k + 1) = (k + 1) * 2)
      (formWedgePow S (k + 1)) x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) := by
  have hsemi : IsSemipositive11 S := ⟨hS.2, fun y v => by
    by_cases hv : v = 0
    · subst v
      rw [(S y).map_coord_zero 0 (by simp)]
    · exact (hSp y v hv).le⟩
  have htail := PositiveCone.isStronglyPositive_formWedgePow S hS.2 hSp k
  have h := PositiveCone.wedge_apply_nonneg_of_isSemipositive11
    (m := 2 * k) (by omega) b hb hsemi (by omega)
    (by simpa only [Nat.add_sub_cancel, castForm_rfl] using htail) x
  simpa only [formWedgePow.eq_2, castForm_castForm] using h

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] in
private theorem left_power_cast_congr {q r l N : ℕ} (hq : q = r)
    (h : 2 * q + 2 * l = N) (h' : 2 * r + 2 * l = N)
    (B S : Form E M 2) :
    castForm h (wedge (formWedgePow B q) (formWedgePow S l)) =
      castForm h' (wedge (formWedgePow B r) (formWedgePow S l)) := by
  subst r
  rfl

set_option maxHeartbeats 1200000 in
-- The proof combines native degree casts, original open metrics and measure instances.
/-- One cohomological constant bounds the actual terminal physical volume uniformly in time. -/
theorem exists_uniform_terminal_volume [CompactSpace M]
    {k : ℕ} (hd : Module.finrank ℂ E = k + 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (hB : exteriorDerivative (canonicalFundamentalForm g) = 0)
    (A₀ A₁ : Form E M 2) (hA₀ : IsClosedReal11 A₀) (hA₁ : IsClosedReal11 A₁)
    (τ : ℝ) :
    ∃ K : ℝ, And (0 < K) (∀ t ∈ Icc 0 τ,
      ∀ U : TopologicalSpace.Opens M, ∀ Φ : C^∞⟮𝓘(ℝ, E), U; ℝ⟯,
      ∀ G₀ : SmoothRiemannianMetric 𝓘(ℝ, E) U,
      (∀ x v w, G₀.inner x (J x v) (J x w) = G₀.inner x v w) →
      canonicalFundamentalForm G₀ =
        (1 - t / τ) • pullback (Subtype.val : U → M) contMDiff_subtype_val A₀ +
        (t / τ) • pullback (Subtype.val : U → M) contMDiff_subtype_val A₁ +
        manifoldDdc J Φ Φ.contMDiff →
      ∀ ε : ℕ → ℝ, (∀ j, ε j ∈ Icc (0 : ℝ) 1) → Tendsto ε atTop (𝓝 0) →
      ∀ φ : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ∀ S : ℕ → Form E M 2,
      (∀ j, S j = (1 - t / τ) • A₀ + (t / τ) • A₁ +
        ε j • canonicalFundamentalForm g + manifoldDdc J (φ j) (φ j).contMDiff) →
      (∀ j x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < S j x ![v, J x v]) →
      (∀ L : Set U, IsCompact L →
        TendstoUniformlyOn (fun j (x : U) => φ j (x : M)) (Φ : U → ℝ) atTop L) →
      let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
      And ((riemannianVolumeMeasure 𝓘(ℝ, E) U G₀) Set.univ ≤ ENNReal.ofReal K)
        (IsFiniteMeasure (riemannianVolumeMeasure 𝓘(ℝ, E) U G₀))) := by
  let e : Module.Basis (Fin (k + 1)) ℂ E := Module.finBasisOfFinrankEq ℂ E hd
  let b := complexRealBasis e
  have hbo : IsComplexOriented b := isComplexOriented_complexRealBasis e
  have hbp : MixedTrace.IsComplexPairedBasis
      (b.reindex (finCongr (by omega : (k + 1) * 2 = 2 * (k + 1)))) := by
    intro i
    change (complexRealBasis e).reindex (finCongr (by omega))
        ⟨2 * i.val + 1, by omega⟩ =
      Complex.I • (complexRealBasis e).reindex (finCongr (by omega))
        ⟨2 * i.val, by omega⟩
    rw [PositiveCone.reindex_complexRealBasis_apply_val e (by omega) _ i 1
      (by change 2 * i.val + 1 = 1 + 2 * i.val; omega),
      PositiveCone.reindex_complexRealBasis_apply_val e (by omega) _ i 0
      (by change 2 * i.val = 0 + 2 * i.val; omega)]
    simp
  have hBJ : IsClosedReal11 (canonicalFundamentalForm g) := ⟨hB, fun x v w => by
    simp only [canonicalFundamentalForm_apply g hg]
    exact hg x (J x v) w⟩
  obtain ⟨C, hC, hmass⟩ := UniformComplementaryMass.exists_uniform_affine_complementary_masses
    b (canonicalFundamentalForm g) A₀ A₁ hB hA₀.1 hA₁.1 τ
  have hfac : (0 : ℝ) < (k + 1).factorial := by exact_mod_cast Nat.factorial_pos (k + 1)
  refine ⟨((k + 1).factorial : ℝ)⁻¹ * C, mul_pos (inv_pos.mpr hfac) hC, ?_⟩
  intro t ht U Φ G₀ hG₀ hform₀ ε hε hεlim φ S hSdef hSp hconv
  let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) U G₀
  have hθ := closed_add _ _ (closed_smul (1 - t / τ) A₀ hA₀) (closed_smul (t / τ) A₁ hA₁)
  have hS (j : ℕ) : IsClosedReal11 (S j) := by
    rw [hSdef j]
    exact closed_add _ _ (closed_add _ _ hθ (closed_smul (ε j) _ hBJ)) (ddc_closed (φ j))
  have hWp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 →
      0 < canonicalFundamentalForm G₀ x ![v, J x v] := by
    intro x v hv
    rw [canonicalFundamentalForm_apply G₀ hG₀, hG₀]
    exact G₀.pos x v hv
  have htests (f : C^∞⟮𝓘(ℝ, E), U; ℝ⟯) (hf : HasCompactSupport (f : U → ℝ))
      (hrange : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
      (∫ x, f x ∂μ) ≤ ((k + 1).factorial : ℝ)⁻¹ * C := by
    have hlim := LocalPotentialVolumeConvergence.tendsto_volume_of_locally_uniform_potentials
      k b hbo g hg hB A₀ A₁ hA₀ hA₁ τ t ht U Φ (canonicalFundamentalForm G₀)
      hform₀ hWp ε hε hεlim φ S hSdef hSp hconv f hf
    have hbound (j : ℕ) : topIntegral (M := U) b (castForm (by omega)
        (f • formWedgePow (pullback (Subtype.val : U → M) contMDiff_subtype_val (S j))
          (k + 1))) ≤ C := by
      let σ := castForm (by omega : 2 * (k + 1) = (k + 1) * 2)
        (formWedgePow (S j) (k + 1))
      have hpos := positive_top_power k b hbo (S j) (hS j) (hSp j)
      have hcmp := OpenPositiveMassComparison.topIntegral_cutoff_pullback_le
        g U b σ hpos f hrange hf
      rw [NativeMixedPowerExpansion.formWedgePow_pullback_subtypeVal,
        castForm_fun_smul, castForm_pullback_subtypeVal]
      apply hcmp.trans
      apply (le_abs_self _).trans
      have hm := hmass t ht (ε j) (hε j) (φ j) ⟨k + 1, by omega⟩
      dsimp only at hm
      rw [← hSdef j] at hm
      rw [left_power_cast_congr (l := k + 1) (N := (k + 1) * 2)
        (Nat.sub_self (k + 1)) _ (by omega)] at hm
      have hid : castForm (by omega : 2 * 0 + 2 * (k + 1) = (k + 1) * 2)
          (wedge (formWedgePow (canonicalFundamentalForm g) 0)
            (formWedgePow (S j) (k + 1))) = σ := by
        rw [formWedgePow.eq_1, castForm_rfl, wedge_comm]
        simp only [Nat.mul_zero, Nat.zero_mul, pow_zero, one_smul, wedge_oneForm]
        change castForm _ (castForm _ (formWedgePow (S j) (k + 1))) = σ
        exact castForm_castForm _ _ _
      rw [hid] at hm
      exact hm
    have hterminal := le_of_tendsto hlim (Eventually.of_forall hbound)
    rw [(integral_compact_support_volume hd (by omega) G₀ hG₀ b hbp f hf).2]
    exact mul_le_mul_of_nonneg_left hterminal (inv_nonneg.mpr hfac.le)
  have htotal : μ Set.univ ≤ ENNReal.ofReal (((k + 1).factorial : ℝ)⁻¹ * C) :=
    volume_bound_of_compact_tests G₀ _ htests
  exact ⟨htotal, ⟨htotal.trans_lt ENNReal.ofReal_lt_top⟩⟩

end ComplexManifold.TerminalPhysicalVolume
