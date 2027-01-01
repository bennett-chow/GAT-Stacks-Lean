/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixJetGenerator
import RicciFlow.Analysis.Manifold.ChartJetOrder
import RicciFlow.Geometry.Operator.FiniteChartBounds
import RicciFlow.Geometry.Operator.GeneratorAlgebra

/-!
# Quantitative diagonal error for the actual parametrix generator

The error splits into the actual approximate-identity error at order m+2,
the changing-generator modulus, and the actual residual error. All use the
same retained chart cores and constants chosen before the input.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- A quantitative error bound for the actual generator-plus-residual output,
with finite input and the constant chosen before the input. -/
theorem NormalParametrixAtlas.generator_error_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J)
    {T : Set ℝ} (hT : IsCompact T) (hTJ : T ⊆ J) (hconv : Convex ℝ T) (N m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) φ),
      ∀ s ∈ T, ∀ t ∈ T, s < t →
        let U := normalParametrixOperator g d.coefficients d.domain d.radius N s t φ
        let W := fun x => scalarGenerator (g t) (Q t) U x +
          normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ x
        ∃ hU : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) U,
        ∃ hW : ContMDiff I 𝓘(ℝ, ℝ) m W,
        ∃ hAs : ContMDiff I 𝓘(ℝ, ℝ) m (scalarGenerator (g s) (Q s) φ),
          ‖finiteChartJetObservation d.cores m W hW -
              finiteChartJetObservation d.cores m (scalarGenerator (g s) (Q s) φ) hAs‖ ≤
            C * ‖finiteChartJetObservation d.cores (m + 2) U hU -
              finiteChartJetObservation d.cores (m + 2) φ hφ‖ +
            C * (|t - s| + (t - s) ^ N) * ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖ := by
  obtain ⟨Cg, hCg, hgen⟩ := exists_uniform_generator_finiteChartJet_bounds d.cores g Q
    hJ₀ hg hQ hT (hTJ.trans hJJ₀) hconv m
  obtain ⟨A, B, _, hB, hop⟩ := d.global_bounds b g hJ₀ hg Q hQ hJ hJJ₀ N (m + 2)
    (hT.prod hT) (prod_mono hTJ hTJ)
  let C := Cg + B + 1
  have hCgC : Cg ≤ C := by dsimp [C]; linarith
  have hBC : B ≤ C := by dsimp [C]; linarith
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  intro φ hφ s hs t ht hst
  let U := normalParametrixOperator g d.coefficients d.domain d.radius N s t φ
  let E₀ := normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ
  obtain ⟨_, hU, hE, _, hnE⟩ := hop φ hφ (s, t) ⟨hs, ht⟩ hst
  obtain ⟨hAU, _, _⟩ := hgen U hU
  obtain ⟨hAφ, _, hmod⟩ := hgen φ hφ
  obtain ⟨hAd, hdbound, _⟩ := hgen (U - φ) (hU.sub hφ)
  have hEm : ContMDiff I 𝓘(ℝ, ℝ) m E₀ :=
    hE.of_le (by exact_mod_cast (show m ≤ m + 2 by omega))
  have hW : ContMDiff I 𝓘(ℝ, ℝ) m (scalarGenerator (g t) (Q t) U + E₀) :=
    (hAU t ht).add hEm
  refine ⟨hU, hW, hAφ s hs, ?_⟩
  have hφ₂ : ContMDiff I 𝓘(ℝ, ℝ) 2 φ := hφ.of_le
    (by exact_mod_cast (show 2 ≤ m + 2 by omega))
  have hU₂ : ContMDiff I 𝓘(ℝ, ℝ) 2 U := hU.of_le
    (by exact_mod_cast (show 2 ≤ m + 2 by omega))
  have he : (scalarGenerator (g t) (Q t) U + E₀) - scalarGenerator (g s) (Q s) φ =
      (scalarGenerator (g t) (Q t) (U - φ) +
        (scalarGenerator (g t) (Q t) φ - scalarGenerator (g s) (Q s) φ)) + E₀ := by
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, scalarGenerator_sub (g t) (Q t) hU₂ hφ₂]
    ring
  let X := ‖finiteChartJetObservation d.cores (m + 2) U hU -
    finiteChartJetObservation d.cores (m + 2) φ hφ‖
  let Y := ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖
  have hX : 0 ≤ X := norm_nonneg _
  have hY : 0 ≤ Y := norm_nonneg _
  have hbD : ‖finiteChartJetObservation d.cores m
      (scalarGenerator (g t) (Q t) (U - φ)) (hAd t ht)‖ ≤ Cg * X := by
    have hh := hdbound t ht
    rw [finiteChartJetObservation_sub d.cores (m + 2) U φ hU hφ] at hh
    exact hh
  have hbM := hmod s hs t ht
  have hbE : ‖finiteChartJetObservation d.cores m E₀ hEm‖ ≤ B * Y * (t - s) ^ N :=
    (norm_finiteChartJetObservation_le_of_order_le d.cores
      (show m ≤ m + 2 by omega) E₀ hEm hE).trans hnE
  change ‖finiteChartJetObservation d.cores m
    (scalarGenerator (g t) (Q t) U + E₀) hW -
    finiteChartJetObservation d.cores m (scalarGenerator (g s) (Q s) φ) (hAφ s hs)‖ ≤
      C * X + C * (|t - s| + (t - s) ^ N) * Y
  rw [← finiteChartJetObservation_sub d.cores m _ _ hW (hAφ s hs)]
  have heobs : finiteChartJetObservation d.cores m
      ((scalarGenerator (g t) (Q t) U + E₀) - scalarGenerator (g s) (Q s) φ)
      (hW.sub (hAφ s hs)) =
        (finiteChartJetObservation d.cores m (scalarGenerator (g t) (Q t) (U - φ)) (hAd t ht) +
          finiteChartJetObservation d.cores m
            (scalarGenerator (g t) (Q t) φ - scalarGenerator (g s) (Q s) φ)
            ((hAφ t ht).sub (hAφ s hs))) + finiteChartJetObservation d.cores m E₀ hEm := by
    calc
      _ = finiteChartJetObservation d.cores m
          ((scalarGenerator (g t) (Q t) (U - φ) +
            (scalarGenerator (g t) (Q t) φ - scalarGenerator (g s) (Q s) φ)) + E₀)
          (((hAd t ht).add ((hAφ t ht).sub (hAφ s hs))).add hEm) :=
        finiteChartJetObservation_congr d.cores m _ _ he
      _ = _ := by
        rw [finiteChartJetObservation_add d.cores m
          (scalarGenerator (g t) (Q t) (U - φ) +
            (scalarGenerator (g t) (Q t) φ - scalarGenerator (g s) (Q s) φ)) E₀
          ((hAd t ht).add ((hAφ t ht).sub (hAφ s hs))) hEm,
          finiteChartJetObservation_add d.cores m
          (scalarGenerator (g t) (Q t) (U - φ))
          (scalarGenerator (g t) (Q t) φ - scalarGenerator (g s) (Q s) φ)
          (hAd t ht) ((hAφ t ht).sub (hAφ s hs))]
  rw [heobs]
  calc
    _ ≤ (‖finiteChartJetObservation d.cores m
          (scalarGenerator (g t) (Q t) (U - φ)) (hAd t ht)‖ +
        ‖finiteChartJetObservation d.cores m
          (scalarGenerator (g t) (Q t) φ - scalarGenerator (g s) (Q s) φ)
          ((hAφ t ht).sub (hAφ s hs))‖) +
        ‖finiteChartJetObservation d.cores m E₀ hEm‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (Cg * X + (Cg * |t - s|) * Y) + B * Y * (t - s) ^ N :=
      add_le_add (add_le_add hbD hbM) hbE
    _ ≤ (C * X + (C * |t - s|) * Y) + C * Y * (t - s) ^ N := by
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right hCgC hX)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCgC (abs_nonneg _)) hY))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hY)
          (pow_nonneg (sub_pos.mpr hst).le N))
    _ = _ := by ring

end HeatParametrix
