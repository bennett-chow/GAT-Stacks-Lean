/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingGramBandContinuity
import RicciFlow.Analysis.Matrix.GramNormalizerContinuity

/-!
# The positive-domain splitting Gram normalizer family

Bamler III, arXiv:2009.03243v2, §17.3, `Prop_Transformation_Theorem`,
`eq_ONB_y` and the Gram–Schmidt continuity paragraph. This leaf constructs the
normalizers only where the original averaged Gram is positive definite.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- On exactly the positive definite part of the original closed radius band,
the unique positive lower triangular normalizers form a continuous family.
Neither positivity at every radius nor a nonempty domain is required. -/
theorem exists_continuous_positiveLowerSplittingGramNormalizer [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (a b T : ℝ) (p : M) (δ η r₁ r₀ : ℝ) (k : ℕ) (y : Fin k → ℝ → M → ℝ)
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hδ : 0 < δ) (hδη : δ ≤ η) (hη : η < 1) (hr₁ : 0 < r₁) (hrr : r₁ ≤ r₀)
    (has : a ≤ splittingStart T δ r₀) (hTb : T ≤ b)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (y i)) (Icc (splittingStart T δ r₀) T ×ˢ univ)) :
    let D := {r : ℝ | r ∈ Icc r₁ r₀ ∧ (averagedSplittingGram g K T η r p y).PosDef}
    ∃ A : D → Matrix (Fin k) (Fin k) ℝ,
      Continuous A ∧ ∀ r : D,
        IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η r.val p y) (A r) := by
  classical
  let D := {r : ℝ | r ∈ Icc r₁ r₀ ∧ (averagedSplittingGram g K T η r p y).PosDef}
  let G : D → Matrix (Fin k) (Fin k) ℝ :=
    fun r => averagedSplittingGram g K T η r.val p y
  have hex (r : D) : ∃! A, IsPositiveLowerGramNormalizer (G r) A :=
    existsUnique_positiveLowerGramNormalizer (G r) r.property.2
  let A : D → Matrix (Fin k) (Fin k) ℝ := fun r => Classical.choose (hex r).exists
  have hA (r : D) : IsPositiveLowerGramNormalizer (G r) (A r) :=
    Classical.choose_spec (hex r).exists
  have hG : Continuous G :=
    (splittingGram_band_continuity g K a b T p δ η r₁ r₀ k y
      hK hg hδ hδη hη hr₁ hrr has hTb hy).2.2.1.comp_continuous
      continuous_subtype_val (fun r => r.property.1)
  refine ⟨A, continuous_iff_continuousAt.mpr ?_, hA⟩
  intro r
  apply Metric.continuousAt_iff.mpr
  intro e he
  obtain ⟨d, hd, hnormal⟩ := positiveLowerGramNormalizer_continuity k (G r) (A r)
    r.property.2 (hA r) e he
  obtain ⟨c, hc, hclose⟩ := Metric.continuousAt_iff.mp hG.continuousAt d hd
  refine ⟨c, hc, fun {s} hs => ?_⟩
  have hgclose : ‖_root_.Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (G s - G r)‖ < d := by
    change ‖G s - G r‖ < d
    simpa only [dist_eq_norm] using hclose hs
  have ha := hnormal (G s) (A s) s.property.2 (hA s) hgclose
  change ‖A s - A r‖ < e at ha
  simpa only [dist_eq_norm] using ha

end RicciFlow.Bamler.Structure
