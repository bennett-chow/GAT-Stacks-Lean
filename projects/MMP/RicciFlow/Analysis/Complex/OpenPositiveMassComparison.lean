/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.LocalPositivePowerComparison
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.ConvergenceRestriction

/-!
# Original open positive masses and compact cutoffs

The local comparison is integrated with genuine compact support. Pullback
masses are compared through the original restricted Riemannian measure.
-/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.DifferentialForm
open ComplexManifold.PotentialCurrent
open scoped Manifold ContDiff Topology
namespace ComplexManifold.OpenPositiveMassComparison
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

/-- One locally produced constant controls every cutoff-weighted power
pairing with an actual strongly positive tail. -/
theorem exists_weighted_power_domination (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (W : Form E M 2)
    (hW : ∀ x v w, W x ![J x v, J x w] = W x ![v, w])
    (hWp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < W x ![v, J x v])
    {K : Set M} (hK : IsCompact K) :
    ∃ c : ℝ, And (0 < c) (∀ (n k p : ℕ) (hdeg : 2 * k + 2 * p = n * 2)
      (b : Module.Basis (Fin (n * 2)) ℝ E) (_hb : IsComplexOriented b)
      (T : Form E M (2 * p)) (_hT : IsStronglyPositive T)
      (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (_hχ : ∀ x, 0 ≤ χ x)
      (_hχK : tsupport (χ : M → ℝ) ⊆ K),
      topIntegral b (castForm hdeg (χ • wedge (formWedgePow W k) T)) ≤
        c^k * topIntegral b (castForm hdeg
          (χ • wedge (formWedgePow (canonicalFundamentalForm g) k) T))) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  obtain ⟨c, hc, hbound⟩ := LocalPositivePowerComparison.exists_local_power_domination
    g hg W hW hWp hK
  refine ⟨c, hc, ?_⟩
  intro n k p hdeg b hb T hT χ hχ hχK
  let A := castForm hdeg (χ • wedge (formWedgePow W k) T)
  let H := castForm hdeg (χ • wedge (formWedgePow (canonicalFundamentalForm g) k) T)
  have hA : VanishesOff A K := weighted_support hdeg χ _ hχK
  have hH : VanishesOff H K := weighted_support hdeg χ _ hχK
  have hpoint (x : M) : A x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) ≤
      c^k * H x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) := by
    by_cases hx : x ∈ K
    · have h := mul_le_mul_of_nonneg_left (hbound n k p hdeg b hb T hT x hx) (hχ x)
      change χ x * castForm hdeg (wedge (formWedgePow W k) T) x
        (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) ≤
        c^k * (χ x * castForm hdeg (wedge (formWedgePow (canonicalFundamentalForm g) k) T) x
          (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)))
      simpa only [mul_left_comm (χ x) (c^k)] using h
    · rw [hA x hx, hH x hx]
      change (0 : ℝ) ≤ c^k * 0
      simp
  have hp := PositiveIntegral.topIntegral_nonneg_of_apply_nonneg b (c^k • H + -A)
    (fun x => by
      change 0 ≤ c^k * H x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) +
        (-1) * A x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x))
      linarith [hpoint x])
  rw [topIntegral_add b _ _ hK hK (hH.smul (c^k)) hA.neg,
    topIntegral_smul, topIntegral_neg_form] at hp
  change topIntegral b A ≤ c^k * topIntegral b H
  linarith

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (priority := high) (U : TopologicalSpace.Opens M) :
    MeasurableSpace U := borel U
private local instance (priority := high) (U : TopologicalSpace.Opens M) :
    BorelSpace U := ⟨rfl⟩

/-- A cutoff on the original open subtype is bounded by the whole positive
ambient mass; no extension of the cutoff or support of sigma inside U is needed. -/
theorem topIntegral_cutoff_pullback_le [CompactSpace M] {N : ℕ}
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : TopologicalSpace.Opens M) (b : Module.Basis (Fin N) ℝ E)
    (σ : Form E M N)
    (hσ : ∀ x, 0 ≤ σ x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)))
    (χ : C^∞⟮𝓘(ℝ, E), U; ℝ⟯) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hχc : HasCompactSupport (χ : U → ℝ)) :
    topIntegral (M := U) b
      (χ • pullback (Subtype.val : U → M) contMDiff_subtype_val σ) ≤
      topIntegral b σ := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  let d : M → ℝ := formDensity g b σ
  have hd (x : M) : 0 ≤ d x := div_nonneg (hσ x) (Real.sqrt_nonneg _)
  have hσK : VanishesOff σ univ := fun x hx => (hx (mem_univ x)).elim
  have hi : Integrable d (μ g) := integrable_formDensity_of_vanishesOff g b σ isCompact_univ hσK
  have hv : MeasurableEmbedding (Subtype.val : U → M) := U.isOpenEmbedding'.measurableEmbedding
  have hiU : Integrable (fun y : U => d y) (μ (M := U) (g.restrictOpen U)) := by
    apply (hv.integrable_map_iff (g := d) (μ := μ (M := U) (g.restrictOpen U))).mp
    rw [Integral.Measure.map_riemannianVolumeMeasure_restrictOpen g U]
    exact hi.restrict
  let A : Form E U N := χ • pullback (Subtype.val : U → M) contMDiff_subtype_val σ
  have hAK : VanishesOff A (tsupport (χ : U → ℝ)) := by
    have h := weighted_support (rfl : N = N) χ
      (pullback (Subtype.val : U → M) contMDiff_subtype_val σ) (Subset.refl _)
    simpa only [castForm_rfl] using h
  have he : formDensity (M := U) (g.restrictOpen U) b A = fun y : U => χ y * d y := by
    funext y
    rw [show A = χ • pullback (Subtype.val : U → M) contMDiff_subtype_val σ from rfl,
      formDensity_fun_smul, formDensity_pullback_subtypeVal]
  have hiA := integrable_formDensity_of_vanishesOff (M := U) (g.restrictOpen U) b A hχc hAK
  rw [he] at hiA
  change topIntegral (M := U) b A ≤ topIntegral b σ
  calc
    _ = ∫ y : U, χ y * d y ∂μ (M := U) (g.restrictOpen U) := by
      rw [topIntegral_eq_integral_formDensity (M := U) (g.restrictOpen U) b A ⟨_, hχc, hAK⟩, he]
    _ ≤ ∫ y : U, d y ∂μ (M := U) (g.restrictOpen U) :=
      integral_mono hiA hiU (fun y => mul_le_of_le_one_left (hd y) (hχ y).2)
    _ = ∫ x in (U : Set M), d x ∂μ g := by
      rw [← Integral.Measure.map_riemannianVolumeMeasure_restrictOpen g U, hv.integral_map]
    _ ≤ ∫ x, d x ∂μ g := setIntegral_le_integral hi (Eventually.of_forall hd)
    _ = topIntegral b σ :=
      (topIntegral_eq_integral_formDensity g b σ ⟨univ, isCompact_univ, hσK⟩).symm

end ComplexManifold.OpenPositiveMassComparison
