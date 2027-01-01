/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixJetGenerator
import RicciFlow.Analysis.Manifold.ChartJetOrder
import RicciFlow.Geometry.Operator.FiniteChartBounds

/-!
# Uniform finite-input bounds for the actual parametrix time derivative

Constants are chosen on a fixed compact convex time slab before the input.
Exactly two additional finite derivatives of the input suffice. The derivative
is the actual Banach derivative constructed from the retained geometric atlas.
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

/-- The actual positive-gap derivative is bounded uniformly on a fixed compact
convex time slab, with its constant chosen before every C(m+2) input. -/
theorem NormalParametrixAtlas.exists_uniform_operatorJetCurve_derivative_bound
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
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) φ),
      ∀ s ∈ T, ∀ t ∈ T, s < t →
        ∃ hAE : ContMDiff I 𝓘(ℝ, ℝ) m
            (fun x => scalarGenerator (g t) (Q t)
                (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ) x +
              normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ x),
          HasDerivAt (d.operatorJetCurve b g Q hJ N m s φ hφ.continuous)
            (finiteChartJetObservation d.cores m
              (fun x => scalarGenerator (g t) (Q t)
                  (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ) x +
                normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ x) hAE) t ∧
          ‖finiteChartJetObservation d.cores m
              (fun x => scalarGenerator (g t) (Q t)
                  (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ) x +
                normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ x) hAE‖ ≤
            C * ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖ := by
  obtain ⟨Cg, hCg, hgen⟩ := exists_uniform_generator_finiteChartJet_bounds d.cores g Q
    hJ₀ hg hQ hT (hTJ.trans hJJ₀) hconv m
  obtain ⟨A, B, hA, hB, hop⟩ := d.global_bounds b g hJ₀ hg Q hQ hJ hJJ₀ N (m + 2)
    (hT.prod hT) (prod_mono hTJ hTJ)
  obtain ⟨R, hR, hgap⟩ := ((hT.prod hT).image
    (continuous_snd.sub continuous_fst)).isBounded.exists_pos_norm_le
  refine ⟨Cg * A + B * R ^ N, by positivity, ?_⟩
  intro φ hφ s hs t ht hst
  obtain ⟨_, hU, hE, hnU, hnE⟩ := hop φ hφ (s, t) ⟨hs, ht⟩ hst
  obtain ⟨hAU, hAUbound, _⟩ := hgen _ hU
  have hEm : ContMDiff I 𝓘(ℝ, ℝ) m
      (normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ) :=
    hE.of_le (by exact_mod_cast (show m ≤ m + 2 by omega))
  obtain ⟨hAE, hd⟩ := d.hasDerivAt_operatorJetCurve b g Q hJ N m s φ hφ.continuous (hTJ ht) hst
  refine ⟨hAE, hd, ?_⟩
  have hRgap : t - s ≤ R := by
    have hh := hgap (t - s) ⟨(s, t), ⟨hs, ht⟩, rfl⟩
    simpa only [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hst)] using hh
  have hpow : (t - s) ^ N ≤ R ^ N := pow_le_pow_left₀ (sub_pos.mpr hst).le hRgap N
  have hedown := norm_finiteChartJetObservation_le_of_order_le d.cores
    (show m ≤ m + 2 by omega) _ hEm hE
  change ‖finiteChartJetObservation d.cores m
    (scalarGenerator (g t) (Q t)
        (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ) +
      normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ)
    ((hAU t ht).add hEm)‖ ≤ _
  rw [finiteChartJetObservation_add d.cores m _ _ (hAU t ht) hEm]
  calc
    _ ≤ ‖finiteChartJetObservation d.cores m (scalarGenerator (g t) (Q t)
          (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ)) (hAU t ht)‖ +
        ‖finiteChartJetObservation d.cores m
          (normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ) hEm‖ :=
      norm_add_le _ _
    _ ≤ Cg * (A * ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖) +
        B * ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖ * (t - s) ^ N :=
      add_le_add ((hAUbound t ht).trans (mul_le_mul_of_nonneg_left hnU hCg))
        (hedown.trans hnE)
    _ ≤ Cg * (A * ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖) +
        B * ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖ * R ^ N := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow
        (mul_nonneg (zero_le_one.trans hB)
          (norm_nonneg (finiteChartJetObservation d.cores (m + 2) φ hφ))))
    _ = _ := by ring

end HeatParametrix
