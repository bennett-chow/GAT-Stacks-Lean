/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.ContinuousThreshold
import RicciFlow.Bamler.Structure.ScaleNormalizedSplittingRegularity

/-! # A continuous splitting-regularity threshold in the entropy budget -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- One continuous entropy-dependent threshold works before all original geometry and
at every smaller positive tolerance, with both signed splitting alternatives. -/
theorem CanonicalSplittingRegularity.exists_continuous_curvature_scale
    {n Δ : ℕ} (h : CanonicalSplittingRegularity.{u} n Δ) :
    ∃ δ : C(ℝ, ℝ), ∀ Y : ℝ, δ Y ∈ Ioo (0 : ℝ) 1 ∧
    ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [T2Space M] [CompactSpace M]
      (D : RealTimeInterval)
      (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M) D),
      OrdConnected D.carrier → interior D.carrier ⊆ D.regular →
      RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
      ∀ K : KernelFunction M, IsEvolvingHeatKernelOn S.base.metric D.carrier K →
      ∀ (p : M) (T ε r : ℝ), ε ∈ Ioc (0 : ℝ) (δ Y) → 0 < r →
        Icc (splittingStart T ε r) T ⊆ D.carrier →
        -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
        (IsStronglySplit S.base.metric K T ε r p ((n : ℤ) + 3 - Δ) ∨
          (IsScaleNormalizedAlmostStatic S K T ε r p ∧
            IsStronglySplit S.base.metric K T ε r p ((n : ℤ) + 1 - Δ))) →
        ENNReal.ofReal (δ Y * r) ≤ curvatureRadius S p T := by
  let P : ℝ → ℝ → Prop := fun Y d =>
    ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [T2Space M] [CompactSpace M]
      (D : RealTimeInterval)
      (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M) D),
      OrdConnected D.carrier → interior D.carrier ⊆ D.regular →
      RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
      ∀ K : KernelFunction M, IsEvolvingHeatKernelOn S.base.metric D.carrier K →
      ∀ (p : M) (T ε r : ℝ), ε ∈ Ioc (0 : ℝ) d → 0 < r →
        Icc (splittingStart T ε r) T ⊆ D.carrier →
        -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
        (IsStronglySplit S.base.metric K T ε r p ((n : ℤ) + 3 - Δ) ∨
          (IsScaleNormalizedAlmostStatic S K T ε r p ∧
            IsStronglySplit S.base.metric K T ε r p ((n : ℤ) + 1 - Δ))) →
        ENNReal.ofReal (d * r) ≤ curvatureRadius S p T
  have hbudget : ∀ {Y Z d : ℝ}, Y ≤ Z → P Z d → P Y d := by
    intro Y Z d hYZ hP M _ _ _ _ _ D S hi hregular hf K hK p T ε r hε hr hw hN hg
    exact hP M D S hi hregular hf K hK p T ε r hε hr hw
      ((neg_le_neg hYZ).trans hN) hg
  have hsmall : ∀ {Y d e : ℝ}, 0 < d → d ≤ e → P Y e → P Y d := by
    intro Y d e _hd hde hP M _ _ _ _ _ D S hi hregular hf K hK p T ε r hε hr hw hN hg
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hde hr.le)).trans
      (hP M D S hi hregular hf K hK p T ε r ⟨hε.1, hε.2.trans hde⟩ hr hw hN hg)
  have hexists (Y : ℝ) : ∃ d : ℝ, 0 < d ∧ P Y d := by
    obtain ⟨d, hd, hreg⟩ := h.exists_scaleNormalized_curvature_scale Y
    refine ⟨d, hd.1, ?_⟩
    intro M _ _ _ _ _ D S hi hregular hf K hK p T ε r hε hr hwindow hN hgood
    have hstart : splittingStart T ε r ≤ splittingStart T d r :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hε.1 hε.2)
        (sq_nonneg r)) T
    apply hreg M D S hi hregular hf K hK p T r hr
      ((Icc_subset_Icc hstart le_rfl).trans hwindow) hN
    rcases hgood with hs | ⟨hs, hsplit⟩
    · exact Or.inl (hs.mono hε.1 hε.2)
    · exact Or.inr ⟨hs.mono hε.2 hd.2, hsplit.mono hε.1 hε.2⟩
  exact Real.exists_continuous_pos_threshold_of_antitone P hbudget hsmall hexists

end RicciFlow.Bamler.Structure
