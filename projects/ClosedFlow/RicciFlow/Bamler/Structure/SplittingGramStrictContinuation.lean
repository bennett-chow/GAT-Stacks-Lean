/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingGramNormalizerFamily
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Strict continuation of the original splitting Gram normalizer

Bamler III, arXiv:2009.03243v2, §17.3, `Prop_Transformation_Theorem`,
`eq_ONB_y`, and the Gram–Schmidt and three strict stopping conditions.
Only the numerical continuation step is asserted here. Positivity persists
relative to the symmetric actual Gram family, including at the upper endpoint.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff Topology BigOperators Matrix Matrix.Norms.L2Operator

namespace RicciFlow.Bamler.Structure

-- Compactness of the unit sphere supplies uniform positivity. Symmetry is a
-- separate hypothesis: no openness in all (possibly nonsymmetric) matrices.
private theorem eventually_posDef {X : Type*} [TopologicalSpace X] {k : ℕ}
    (G : X → Matrix (Fin k) (Fin k) ℝ) (hG : Continuous G)
    (hsym : ∀ x, (G x).IsHermitian) (x₀ : X) (h₀ : (G x₀).PosDef) :
    ∀ᶠ x in 𝓝 x₀, (G x).PosDef := by
  classical
  have hc : Continuous (fun q : X × (Fin k → ℝ) => q.2 ⬝ᵥ (G q.1 *ᵥ q.2)) := by
    unfold dotProduct Matrix.mulVec
    fun_prop
  have hu : ∀ᶠ x in 𝓝 x₀, ∀ v ∈ Metric.sphere (0 : Fin k → ℝ) 1,
      0 < v ⬝ᵥ (G x *ᵥ v) := by
    apply (isCompact_sphere (0 : Fin k → ℝ) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hv₀ : v ≠ 0 := by
      intro he
      simp [he] at hv
    have hp : 0 < v ⬝ᵥ (G x₀ *ᵥ v) := by
      simpa only [star_trivial] using h₀.dotProduct_mulVec_pos hv₀
    exact (continuousAt_const.eventually_lt hc.continuousAt hp)
  filter_upwards [hu] with x hx
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨hsym x, fun {v} hv => ?_⟩
  have hp := hx (‖v‖⁻¹ • v) (by
    simpa [Metric.mem_sphere, dist_zero_right] using (norm_smul_inv_norm (𝕜 := ℝ) hv))
  simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hp
  have he : ‖v‖⁻¹ * (‖v‖⁻¹ * (v ⬝ᵥ (G x *ᵥ v))) =
      (‖v‖⁻¹ * ‖v‖⁻¹) * (v ⬝ᵥ (G x *ᵥ v)) := by ring
  rw [he] at hp
  simpa only [star_trivial] using
    (pos_of_mul_pos_right hp (mul_self_nonneg (‖v‖⁻¹)))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- All strict numerical conditions persist on a closed interval strictly
below the supplied radius, with the same original coordinates and eta band. -/
theorem exists_strict_normalizedSplittingGram_below_scale [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (a b T : ℝ) (p : M) (δ η r₁ r₀ : ℝ) (k : ℕ) (y : Fin k → ℝ → M → ℝ)
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hδ : 0 < δ) (hδη : δ ≤ η) (hη : η < 1) (hr₁ : 0 < r₁) (hrr : r₁ ≤ r₀)
    (has : a ≤ splittingStart T δ r₀) (hTb : T ≤ b)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (y i)) (Icc (splittingStart T δ r₀) T ×ˢ univ))
    (ρ : ℝ) (hρ : ρ ∈ Ioc r₁ r₀) (A : Matrix (Fin k) (Fin k) ℝ)
    (hA : IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η ρ p y) A ∧
      (∀ i j, transformedSplittingGramError g K T η ρ p y A i j < η) ∧
      (∀ i, 1 - η < A i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A‖ <
        10 * Real.rpow (ρ / r₀) (-η)) :
    ∃ σ : ℝ, σ ∈ Ico r₁ ρ ∧ ∀ r ∈ Icc σ ρ,
      ∃ B : Matrix (Fin k) (Fin k) ℝ,
        IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η r p y) B ∧
        (∀ i j, transformedSplittingGramError g K T η r p y B i j < η) ∧
        (∀ i, 1 - η < B i i) ∧
        ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) B‖ <
          10 * Real.rpow (r / r₀) (-η) := by
  classical
  let G := fun r => averagedSplittingGram g K T η r p y
  let S := Icc r₁ r₀
  let D := {r : ℝ | r ∈ S ∧ (G r).PosDef}
  have hρS : ρ ∈ S := ⟨hρ.1.le, hρ.2⟩
  have hcont := splittingGram_band_continuity g K a b T p δ η r₁ r₀ k y
    hK hg hδ hδη hη hr₁ hrr has hTb hy
  have hpos : (G ρ).PosDef := by
    let := invertibleOfRightInverse A (G ρ * A.transpose)
      (by simpa only [Matrix.mul_assoc] using hA.1.2.2)
    apply (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_of_invertible A)).mp
    change (A * G ρ * A.transpose).PosDef
    have he : A * G ρ * A.transpose = 1 := hA.1.2.2
    rw [he]
    exact Matrix.PosDef.one
  have hsym (r : ℝ) : (G r).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial, G, averagedSplittingGram]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => (g t).symm x _ _)
  have hnear : ∀ᶠ r in 𝓝[S] ρ, (G r).PosDef := by
    apply (eventually_nhds_subtype_iff S ⟨ρ, hρS⟩ (fun r => (G r).PosDef)).mp
    exact eventually_posDef (fun r : S => G r.val)
      (hcont.2.2.1.comp_continuous continuous_subtype_val (fun r => r.property))
      (fun r => hsym r.val) ⟨ρ, hρS⟩ hpos
  have hD : D ∈ 𝓝[S] ρ := inter_mem self_mem_nhdsWithin hnear
  obtain ⟨F, hF, hnormal⟩ := exists_continuous_positiveLowerSplittingGramNormalizer
    g K a b T p δ η r₁ r₀ k y hK hg hδ hδη hη hr₁ hrr has hTb hy
  let q : D := ⟨ρ, hρS, hpos⟩
  have hFq : F q = A :=
    (existsUnique_positiveLowerGramNormalizer (G ρ) hpos).unique (hnormal q) hA.1
  have herr (i j : Fin k) : Continuous (fun r : D =>
      transformedSplittingGramError g K T η r.val p y (F r) i j) :=
    (hcont.2.2.2.1 i j).comp_continuous (continuous_subtype_val.prodMk hF)
      (fun r => ⟨r.property.1, mem_univ _⟩)
  have hdiag (i : Fin k) : Continuous (fun r : D => F r i i) := hF.matrix_elem i i
  have hnorm : Continuous (fun r : D =>
      ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (F r)‖) := by
    change Continuous (fun r : D => ‖F r‖)
    exact hF.norm
  have hbound : Continuous (fun r : D => 10 * Real.rpow (r.val / r₀) (-η)) := by
    apply continuous_const.mul
    apply Continuous.rpow_const (continuous_subtype_val.div_const r₀)
    intro r
    exact Or.inl (ne_of_gt (div_pos (hr₁.trans_le r.property.1.1) (hr₁.trans_le hrr)))
  have hevent : ∀ᶠ r : D in 𝓝 q,
      (∀ i j, transformedSplittingGramError g K T η r.val p y (F r) i j < η) ∧
      (∀ i, 1 - η < F r i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (F r)‖ <
        10 * Real.rpow (r.val / r₀) (-η) := by
    have he : ∀ᶠ r : D in 𝓝 q, ∀ i j,
        transformedSplittingGramError g K T η r.val p y (F r) i j < η := by
      simp only [Filter.eventually_all]
      intro i j
      apply (herr i j).continuousAt.eventually_lt continuousAt_const
      simpa only [q, hFq] using hA.2.1 i j
    have hd : ∀ᶠ r : D in 𝓝 q, ∀ i, 1 - η < F r i i := by
      simp only [Filter.eventually_all]
      intro i
      apply continuousAt_const.eventually_lt (hdiag i).continuousAt
      simpa only [hFq] using hA.2.2.1 i
    have hn₀ : ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (F q)‖ <
        10 * Real.rpow (q.val / r₀) (-η) := by
      rw [hFq]
      exact hA.2.2.2
    have hn := hnorm.continuousAt.eventually_lt hbound.continuousAt hn₀
    exact he.and (hd.and hn)
  let P := fun r : ℝ => ∃ B : Matrix (Fin k) (Fin k) ℝ,
    IsPositiveLowerGramNormalizer (G r) B ∧
    (∀ i j, transformedSplittingGramError g K T η r p y B i j < η) ∧
    (∀ i, 1 - η < B i i) ∧
    ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) B‖ <
      10 * Real.rpow (r / r₀) (-η)
  have hPD : ∀ᶠ r in 𝓝[D] ρ, P r := by
    apply (eventually_nhds_subtype_iff D q P).mp
    filter_upwards [hevent] with r hr
    exact ⟨F r, hnormal r, hr⟩
  have hPS : ∀ᶠ r in 𝓝[S] ρ, P r := hPD.filter_mono (nhdsWithin_le_of_mem hD)
  obtain ⟨e, he, hball⟩ := Metric.mem_nhdsWithin_iff.mp hPS
  refine ⟨max r₁ (ρ - e / 2), ⟨le_max_left _ _, max_lt hρ.1 (by linarith)⟩, ?_⟩
  intro r hr
  apply hball
  refine ⟨?_, ⟨(le_max_left _ _).trans hr.1, hr.2.trans hρ.2⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2)]
  have hh := (le_max_right r₁ (ρ - e / 2)).trans hr.1
  linarith

end RicciFlow.Bamler.Structure
