/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalOperatorJetDerivative
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixAtlasOperators
import RicciFlow.Analysis.Manifold.ChartJetOrder
import RicciFlow.Geometry.Operator.ScalarGenerator

/-!
# Uniform bounds for the actual parametrix generator

The genuine chart-space derivative has a uniform two-derivative-loss bound.
Its error from the initial generator is controlled by the actual strong
smoothing error, coefficient time variation, and the retained h^N residual.
All constants precede the finite-regularity input and the time pair.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private theorem norm_three_le {F : Type*} [NormedAddCommGroup F]
    {x y z : F} {a b c : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) (hz : ‖z‖ ≤ c) :
    ‖x + y + z‖ ≤ a + b + c :=
  (norm_add_le (x + y) z).trans
    (add_le_add ((norm_add_le x y).trans (add_le_add hx hy)) hz)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Uniform norm and diagonal-error bounds for the actual finite-chart generator.
The constant is chosen before every C^(m+2) input and every positive-gap pair
in the original compact convex time set. The error retains h^N, including N=0. -/
theorem NormalParametrixAtlas.generator_bounds
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J)
    {K : Set ℝ} (hK : IsCompact K) (hcK : Convex ℝ K) (hKJ : K ⊆ J) (N m : ℕ) :
    ∃ C ≥ 1, ∀ φ : M → ℝ, ∀ hφ : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) φ,
      ∀ s ∈ K, ∀ t ∈ K, s < t →
      ∃ hU : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ)
        (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ),
      ∃ hR : ContMDiff I 𝓘(ℝ, ℝ) m
        (laplacianSubPotential (g t) (Q t)
          (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ) +
          normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ),
      ∃ hAs : ContMDiff I 𝓘(ℝ, ℝ) m (laplacianSubPotential (g s) (Q s) φ),
        HasDerivAt (d.operatorChartJetCurve b g Q hJ N m s φ hφ.continuous)
          (finiteChartJetObservation d.cores m _ hR) t ∧
        ‖finiteChartJetObservation d.cores m _ hR‖ ≤
          C * ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖ ∧
        ‖finiteChartJetObservation d.cores m _ hR -
            finiteChartJetObservation d.cores m _ hAs‖ ≤
          C * (‖finiteChartJetObservation d.cores (m + 2) _ hU -
                  finiteChartJetObservation d.cores (m + 2) φ hφ‖ +
            ((t - s) + (t - s) ^ N) * ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖) := by
  classical
  let : NormedAddCommGroup (FiniteChartJetSpace d.cores m) := by
    dsimp only [FiniteChartJetSpace]
    infer_instance
  obtain ⟨A, B, hA, hB, hUE⟩ := d.global_bounds b g hJ₀ hg Q hQ hJ hJJ₀ N (m + 2)
    (hK.prod hK) (prod_mono hKJ hKJ)
  obtain ⟨G, hG, hgen⟩ := exists_finiteChartJet_generator_bounds g Q hK hcK
    (hg.mono (prod_mono (hKJ.trans hJJ₀) Subset.rfl))
    (hQ.mono (prod_mono (hKJ.trans hJJ₀) Subset.rfl)) d.cores m
  obtain ⟨H, hH⟩ := (hK.prod hK).exists_bound_of_continuousOn
    (show ContinuousOn (fun p : ℝ × ℝ => (p.2 - p.1) ^ N) (K ×ˢ K) by fun_prop)
  let C := 1 + G * A + B * (|H| + 1) + G + B
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hC1 : 1 ≤ C := by
    dsimp only [C]
    nlinarith [mul_nonneg hG hA0, mul_nonneg hB0 (abs_nonneg H)]
  have hCG : G ≤ C := by
    dsimp only [C]
    nlinarith [mul_nonneg hG hA0, mul_nonneg hB0 (abs_nonneg H)]
  have hCB : B ≤ C := by
    dsimp only [C]
    nlinarith [mul_nonneg hG hA0, mul_nonneg hB0 (abs_nonneg H)]
  have hCbound : G * A + B * (|H| + 1) ≤ C := by dsimp only [C]; linarith
  refine ⟨C, hC1, ?_⟩
  intro φ hφ s hs t ht hst
  obtain ⟨_, hU, hE, hnU, hnE⟩ := hUE φ hφ (s, t) ⟨hs, ht⟩ hst
  let U := normalParametrixOperator g d.coefficients d.domain d.radius N s t φ
  let R := normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ
  let a (r : ℝ) (ψ : M → ℝ) := laplacianSubPotential (g r) (Q r) ψ
  let P := ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖
  have hP : 0 ≤ P := by
    change 0 ≤ (‖finiteChartJetObservation d.cores (m + 2) φ hφ‖₊ : ℝ)
    exact NNReal.coe_nonneg _
  have hEm : ContMDiff I 𝓘(ℝ, ℝ) m R := hE.of_le (by simp)
  obtain ⟨hAU, hnAU, _⟩ := hgen U hU
  obtain ⟨hAφ, _, hnAφdiff⟩ := hgen φ hφ
  obtain ⟨hAδ, hnAδ, _⟩ := hgen (U - φ) (hU.sub hφ)
  have hRt : ContMDiff I 𝓘(ℝ, ℝ) m (a t U + R) := (hAU t ht).add hEm
  obtain ⟨hr, hd⟩ := d.hasDerivAt_operator_chartJet b g Q hJ N m s φ hφ.continuous (hKJ ht) hst
  have hder : HasDerivAt (d.operatorChartJetCurve b g Q hJ N m s φ hφ.continuous)
      (finiteChartJetObservation d.cores m (a t U + R) hRt) t := hd
  have hEbound : ‖finiteChartJetObservation d.cores m R hEm‖ ≤ B * P * (t - s) ^ N :=
    (norm_finiteChartJetObservation_mono d.cores (by omega) R hEm hE).trans hnE
  have hUbound : ‖finiteChartJetObservation d.cores m (a t U) (hAU t ht)‖ ≤ G * A * P := by
    exact (hnAU t ht).trans (by
      calc
        G * ‖finiteChartJetObservation d.cores (m + 2) U hU‖ ≤ G * (A * P) :=
          mul_le_mul_of_nonneg_left hnU hG
        _ = _ := by ring)
  have hobs : finiteChartJetObservation d.cores m (a t U + R) hRt =
      finiteChartJetObservation d.cores m (a t U) (hAU t ht) +
        finiteChartJetObservation d.cores m R hEm :=
    finiteChartJetObservation_add d.cores m (a t U) R (hAU t ht) hEm
  refine ⟨hU, hRt, hAφ s hs, hder, ?_, ?_⟩
  · rw [hobs]
    have hpow : (t - s) ^ N ≤ |H| + 1 := by
      have hh := hH (s, t) ⟨hs, ht⟩
      have hz : 0 ≤ (t - s) ^ N := pow_nonneg (sub_nonneg.mpr hst.le) _
      rw [Real.norm_eq_abs, abs_of_nonneg hz] at hh
      exact hh.trans (by linarith [le_abs_self H])
    calc
      _ ≤ ‖finiteChartJetObservation d.cores m (a t U) (hAU t ht)‖ +
          ‖finiteChartJetObservation d.cores m R hEm‖ := norm_add_le _ _
      _ ≤ G * A * P + B * P * (t - s) ^ N := add_le_add hUbound hEbound
      _ ≤ G * A * P + B * P * (|H| + 1) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow (mul_nonneg hB0 hP))
      _ = (G * A + B * (|H| + 1)) * P := by ring
      _ ≤ C * P := mul_le_mul_of_nonneg_right hCbound hP
  · have hdelta : a t (U - φ) = a t U - a t φ :=
      laplacianSubPotential_sub (g t) (Q t) (hU.of_le (by simp)) (hφ.of_le (by simp))
    have hod : finiteChartJetObservation d.cores m (a t (U - φ)) (hAδ t ht) =
        finiteChartJetObservation d.cores m (a t U) (hAU t ht) -
          finiteChartJetObservation d.cores m (a t φ) (hAφ t ht) := by
      exact (finiteChartJetObservation_congr d.cores m (hAδ t ht)
        ((hAU t ht).sub (hAφ t ht)) hdelta).trans
        (finiteChartJetObservation_sub d.cores m (a t U) (a t φ) (hAU t ht) (hAφ t ht))
    have heq : finiteChartJetObservation d.cores m (a t U + R) hRt -
          finiteChartJetObservation d.cores m (a s φ) (hAφ s hs) =
        finiteChartJetObservation d.cores m (a t (U - φ)) (hAδ t ht) +
          (finiteChartJetObservation d.cores m (a t φ) (hAφ t ht) -
            finiteChartJetObservation d.cores m (a s φ) (hAφ s hs)) +
          finiteChartJetObservation d.cores m R hEm := by rw [hobs, hod]; abel
    rw [heq]
    let D := ‖finiteChartJetObservation d.cores (m + 2) U hU -
      finiteChartJetObservation d.cores (m + 2) φ hφ‖
    have hD : 0 ≤ D := by
      change 0 ≤ (‖finiteChartJetObservation d.cores (m + 2) U hU -
        finiteChartJetObservation d.cores (m + 2) φ hφ‖₊ : ℝ)
      exact NNReal.coe_nonneg _
    have hdeltaBound : ‖finiteChartJetObservation d.cores m (a t (U - φ)) (hAδ t ht)‖ ≤
        G * D := by
      have hh := hnAδ t ht
      rw [finiteChartJetObservation_sub d.cores (m + 2) U φ hU hφ] at hh
      exact hh
    have htimeBound : ‖finiteChartJetObservation d.cores m (a t φ) (hAφ t ht) -
        finiteChartJetObservation d.cores m (a s φ) (hAφ s hs)‖ ≤ G * (t - s) * P := by
      have hh := hnAφdiff s hs t ht
      rw [abs_of_nonneg (sub_nonneg.mpr hst.le)] at hh
      exact hh
    calc
      _ ≤ G * D + G * (t - s) * P + B * P * (t - s) ^ N :=
        norm_three_le hdeltaBound htimeBound hEbound
      _ ≤ C * D + C * (t - s) * P + C * P * (t - s) ^ N := by
        exact add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right hCG hD)
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCG (sub_nonneg.mpr hst.le)) hP))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB hP)
            (pow_nonneg (sub_nonneg.mpr hst.le) _))
      _ = C * (D + ((t - s) + (t - s) ^ N) * P) := by ring

end HeatParametrix
