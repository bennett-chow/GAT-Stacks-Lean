/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingGramBandContinuity
import RicciFlow.Analysis.Matrix.GramNormalizerContinuity

/-!
# Closed lower endpoint of normalized splitting Grams

Bamler III, arXiv:2009.03243v2, §17.3, `Prop_Transformation_Theorem`,
`eq_ONB_y` and the finite stopping paragraph. A bounded sequence of actual
normalizers has a convergent subsequence. Its normalization equation produces
endpoint positivity; positivity is not assumed at the endpoint.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Closed numerical normalization at a nonempty lower approach endpoint.
All errors concern the original coordinates on the original moving eta band.
The full smoothness hypothesis extends through the pole time. -/
theorem exists_closed_normalizedSplittingGram_at_endpoint [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (a b T : ℝ) (p : M) (δ η r₁ r₀ : ℝ) (k : ℕ) (y : Fin k → ℝ → M → ℝ)
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hδ : 0 < δ) (hδη : δ ≤ η) (hη : η < 1) (hr₁ : 0 < r₁) (hrr : r₁ ≤ r₀)
    (has : a ≤ splittingStart T δ r₀) (hTb : T ≤ b)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (y i)) (Icc (splittingStart T δ r₀) T ×ˢ univ))
    (ρ : ℝ) (hρ : ρ ∈ Ico r₁ r₀)
    (hclosed : ∀ r ∈ Ioc ρ r₀, ∃ A : Matrix (Fin k) (Fin k) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η r p y) A ∧
      (∀ i j, transformedSplittingGramError g K T η r p y A i j ≤ η) ∧
      (∀ i, 1 - η ≤ A i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A‖ ≤
        10 * Real.rpow (r / r₀) (-η)) :
    ∃ A : Matrix (Fin k) (Fin k) ℝ,
      (averagedSplittingGram g K T η ρ p y).PosDef ∧
      IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η ρ p y) A ∧
      (∀ i j, transformedSplittingGramError g K T η ρ p y A i j ≤ η) ∧
      (∀ i, 1 - η ≤ A i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A‖ ≤
        10 * Real.rpow (ρ / r₀) (-η) := by
  classical
  let B := Matrix (Fin k) (Fin k) ℝ
  let G := fun r => averagedSplittingGram g K T η r p y
  let cap := fun r : ℝ => 10 * Real.rpow (r / r₀) (-η)
  have hρpos : 0 < ρ := hr₁.trans_le hρ.1
  have hr₀ : 0 < r₀ := hρpos.trans hρ.2
  -- The strict upper endpoint condition supplies genuine approaching radii.
  let r : ℕ → ℝ := fun n => ρ + (r₀ - ρ) * (1 / (↑n + 1))
  have hr (n : ℕ) : r n ∈ Ioc ρ r₀ := by
    have hn : (0 : ℝ) < ↑n + 1 := by positivity
    have hn1 : (1 : ℝ) ≤ ↑n + 1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hinv : 1 / (↑n + 1 : ℝ) ≤ 1 := (div_le_one hn).mpr hn1
    have hdiff : 0 < r₀ - ρ := sub_pos.mpr hρ.2
    constructor
    · dsimp [r]; exact lt_add_of_pos_right ρ (mul_pos hdiff (one_div_pos.mpr hn))
    · dsimp [r]
      nlinarith [mul_le_mul_of_nonneg_left hinv hdiff.le]
  have htr : Tendsto r atTop (𝓝 ρ) := by
    have ht : Tendsto (fun n : ℕ => ρ + (r₀ - ρ) * (1 / (↑n + 1 : ℝ)))
        atTop (𝓝 (ρ + (r₀ - ρ) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa only [mul_zero, add_zero] using ht
  choose A hA using fun n => hclosed (r n) (hr n)
  have hcap : ContinuousAt cap ρ := by
    have hdiv : ContinuousAt (fun x : ℝ => x / r₀) ρ := continuousAt_id.div_const r₀
    have hp : ContinuousAt (fun x : ℝ => Real.rpow x (-η)) (ρ / r₀) :=
      Real.continuousAt_rpow_const _ _ (Or.inl (div_pos hρpos hr₀).ne')
    exact continuousAt_const.mul (hp.comp (f := fun x : ℝ => x / r₀) hdiv)
  have htcap : Tendsto (fun n => cap (r n)) atTop (𝓝 (cap ρ)) := hcap.tendsto.comp htr
  have hb : ∀ᶠ n in atTop, cap (r n) < cap ρ + 1 :=
    (tendsto_order.mp htcap).2 _ (by linarith)
  have hball : ∀ᶠ n in atTop, A n ∈ Metric.closedBall (0 : B) (cap ρ + 1) := by
    filter_upwards [hb] with n hn
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((hA n).2.2.2 : ‖A n‖ ≤ cap (r n)).trans hn.le
  obtain ⟨C, _, φ, hφ, htC⟩ :=
    (isCompact_closedBall (0 : B) (cap ρ + 1)).tendsto_subseq' hball.frequently
  have htr' := htr.comp hφ.tendsto_atTop
  have hrband (n : ℕ) : r (φ n) ∈ Icc r₁ r₀ :=
    ⟨hρ.1.trans (hr (φ n)).1.le, (hr (φ n)).2⟩
  have hρband : ρ ∈ Icc r₁ r₀ := ⟨hρ.1, hρ.2.le⟩
  have hband := splittingGram_band_continuity g K a b T p δ η r₁ r₀ k y
    hK hg hδ hδη hη hr₁ hrr has hTb hy
  have htG : Tendsto (fun n => G (r (φ n))) atTop (𝓝 (G ρ)) :=
    (hband.2.2.1 ρ hρband).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨htr', Eventually.of_forall hrband⟩)
  have he (i j : Fin k) : Tendsto (fun n => A (φ n) i j) atTop (𝓝 (C i j)) :=
    ((continuous_id.matrix_elem i j).tendsto C).comp htC
  have hl : C.IsLowerTriangular := by
    intro i j hij
    exact tendsto_nhds_unique (he i j)
      (by simpa only [(hA _).1.1 hij] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
  have hd (i : Fin k) : 1 - η ≤ C i i :=
    ge_of_tendsto' (he i i) (fun n => (hA (φ n)).2.2.1 i)
  have hnorm : C * G ρ * C.transpose = 1 := by
    have ht : Tendsto (fun n => (A (φ n)).transpose) atTop (𝓝 C.transpose) :=
      (continuous_id.matrix_transpose.tendsto C).comp htC
    exact tendsto_nhds_unique ((htC.mul htG).mul ht)
      (by simpa only [Function.comp_def, G, (hA _).1.2.2] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : B)) atTop (𝓝 1)))
  -- The limiting normalization equation forces invertibility, hence positivity
  -- of the actual endpoint Gram without any endpoint positivity premise.
  let := invertibleOfRightInverse C (G ρ * C.transpose)
    ((Matrix.mul_assoc C (G ρ) C.transpose).symm.trans hnorm)
  have hpos : (G ρ).PosDef := by
    apply (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_of_invertible C)).mp
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      hnorm] using (Matrix.PosDef.one : (1 : B).PosDef)
  have herr (i j : Fin k) : transformedSplittingGramError g K T η ρ p y C i j ≤ η := by
    have htq : Tendsto (fun n => (r (φ n), A (φ n))) atTop (𝓝 (ρ, C)) :=
      htr'.prodMk_nhds htC
    have hq : Tendsto (fun n => (r (φ n), A (φ n))) atTop
        (𝓝[Icc r₁ r₀ ×ˢ (univ : Set B)] (ρ, C)) :=
      tendsto_nhdsWithin_iff.mpr ⟨htq, Eventually.of_forall
        (fun n => ⟨hrband n, mem_univ _⟩)⟩
    exact le_of_tendsto ((hband.2.2.2.1 i j (ρ, C) ⟨hρband, mem_univ _⟩).tendsto.comp hq)
      (Eventually.of_forall (fun n => (hA (φ n)).2.1 i j))
  have hn : ‖C‖ ≤ cap ρ := le_of_tendsto_of_tendsto htC.norm
    (htcap.comp hφ.tendsto_atTop) (Eventually.of_forall (fun n => (hA (φ n)).2.2.2))
  exact ⟨C, hpos, ⟨hl, fun i => (sub_pos.mpr hη).trans_le (hd i), hnorm⟩,
    herr, hd, hn⟩

end RicciFlow.Bamler.Structure
