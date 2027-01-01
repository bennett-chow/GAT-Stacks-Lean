/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.OriginalPrefixJordan
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.OriginalBallRicciCutoff
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.OriginalBallGradientHessian
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.BoundedGradientGramIntegrability
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.HigherOrderBallVolume
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.HarmonicExteriorDistribution
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalHarmonicExteriorJordanNormalized
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.UniformGradientGramDetIntegral
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.UniformJordanOuterErrors
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.DegreeOneJordanAbsolute
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramSquareMean
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianIntegrability

/-! Normalized entire-domain variation in the original ambient volume. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- One tolerance controls all original prefix wedges with a fixed component
gradient bound and only the original Gram errors. Actual Ricci cutoffs and
Bochner energy derive the interior Hessian estimates and all integrability. -/
theorem exists_pos_original_ball_prefix_variation_of_gradient_gram_error
    (hn : 2 ≤ Module.finrank ℝ E) {L θ : ℝ} (hL0 : 0 ≤ L) (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (k : ℕ), k ≤ Module.finrank ℝ E →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g) (o : M),
    let U : TopologicalSpace.Opens M := ⟨riemannianBallOf g o 2,
      isOpen_lt (continuous_riemannianEDist g o) continuous_const⟩
    ∀ (u : Fin k → M → ℝ)
    (_ : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    (_ : ∀ a, ∀ x ∈ U, laplacian (LeviCivita g) g (u a) x = 0)
    (_ : ∀ x ∈ U, ∀ a,
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (_ : ricciBoundedBelowOn g U (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ))),
    letI : MeasurableSpace M := borel M
    ∀ (_ : ∀ a b : Fin k, (∫ x in U,
      (g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0) ^ 2
        ∂riemannianVolumeMeasure I M g) ≤ δ ^ 2 * (riemannianVolumeMeasure I M g).real U),
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ k),
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    letI : MeasurableSpace U := borel U
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q : M → ℝ := fun x =>
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ ℓ (show Fin ℓ → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u (Fin.castLE hℓ a)) x)‖;
    ∃ P N : Measure U, P.Regular ∧ N.Regular ∧
      IsFiniteMeasureOnCompacts P ∧ IsFiniteMeasureOnCompacts N ∧ P ⟂ₘ N ∧
      N ≪ riemannianVolumeMeasure I U (g.restrictOpen U) ∧
      N.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U)) = 0 ∧
      P.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U))
        (frontier {x : U | q (x : M) = 0})ᶜ = 0 ∧
      ((P + N) ((Subtype.val : U → M) ⁻¹' riemannianBallOf g o (3 / 2))).toReal /
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (3 / 2)) < θ ∧
      (ℓ = 1 → P.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U)) = 0) ∧
      ∀ φ : C^∞⟮I, U; ℝ⟯, HasCompactSupport (φ : U → ℝ) →
        (∫ x : U, q (x : M) * ΔG (g.restrictOpen U) φ x
          ∂riemannianVolumeMeasure I U (g.restrictOpen U)) =
          (∫ x, φ x ∂P) - ∫ x, φ x ∂N := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let n := Module.finrank ℝ E
  let C := hyperbolicRadialVolume 1 (n - 1) 2 /
    hyperbolicRadialVolume 1 (n - 1) (3 / 2)
  let H := Analysis.originalBallHessianErrorBound n
  have hC : 0 < C := div_pos
    (hyperbolicRadialVolume_pos (by norm_num) (by norm_num))
    (hyperbolicRadialVolume_pos (by norm_num) (by norm_num))
  have hH : 0 < H := Analysis.original_ball_hessian_error_bound_pos (NeZero.pos n)
  have hD := (Analysis.original_ball_ricci_cutoff_bound_pos (NeZero.pos n)).le
  obtain ⟨d, hd, hd1, hgood⟩ := exists_pos_uniform_original_prefix_jordan_variation_lt
    (I := I) n (L := L) (V := C) (R := ((n - 1 : ℕ) : ℝ)) hL0 hD
      (Nat.cast_nonneg _) hC.le hθ
  let δ := min (d / (C + 1)) (d ^ 2 / (H * C + 1))
  have hδ : 0 < δ := lt_min (div_pos hd (by linarith)) (div_pos (sq_pos_of_pos hd)
    (by positivity))
  have hδC : δ * (C + 1) ≤ d :=
    (le_div_iff₀ (by linarith)).mp (min_le_left _ _)
  have hδH : δ * (H * C + 1) ≤ d ^ 2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hδd : δ ≤ d := by nlinarith [mul_nonneg hδ.le hC.le]
  have hδ1 : δ ≤ 1 := hδd.trans hd1
  have hGs : δ ^ 2 * C ≤ d ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hδC hδ.le,
      mul_le_mul_of_nonneg_right hδd hd.le, sq_nonneg δ]
  have hHs : H * δ * C ≤ d ^ 2 := by nlinarith
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro k hk M _ _ _ _ _ _ _ g hg o
  dsimp only
  intro u hu hharm hL hRic
  let U : TopologicalSpace.Opens M := ⟨riemannianBallOf g o 2,
    isOpen_lt (continuous_riemannianEDist g o) continuous_const⟩
  let B := riemannianClosedBallOf g o (7 / 4)
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure I M g
  intro hG ℓ hℓ
  have hB : IsCompact B := hg.closedEBall_isCompact o _
  have hBU : B ⊆ U := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num))
  have hAB : riemannianBallOf g o (3 / 2) ⊆ B := by
    intro x hx
    exact hx.le.trans (ENNReal.ofReal_le_ofReal (by norm_num))
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 2)
  have hGi (a b : Fin k) := integrableOn_gradient_inner_sub_sq_of_bounded
    (μ := μ) g U.isOpen hmass.2.lt_top (hu a) (hu b) hL0
    (fun x hx => hL x hx a) (fun x hx => hL x hx b) (if a = b then 1 else 0)
  have hHess (a : Fin k) := integral_original_closedBall_hessian_le_gradient_error
    g hg hn o hδ.le hδ1 hRic (hu a) (hharm a)
    (by simpa only [normGradSqFun_def, ite_true] using! hGi a a)
    (by simpa only [normGradSqFun_def, ite_true] using! hG a a)
  obtain ⟨_, hApos, _, hBA, hUB⟩ := higher_order_original_ball_volume_constants
    g hg o hδ1 hRic hAB hBU
  have hRic' : ricciBoundedBelowOn g U (-((n - 1 : ℕ) : ℝ)) := by
    intro x hx v
    have hm : 0 ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hc : -((n - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * (-δ) := by nlinarith
    exact (mul_le_mul_of_nonneg_right hc (metric_inner_self_nonneg g x v)).trans
      (hRic x hx v)
  obtain ⟨χ, hχ, hχc, hχB, hχr, hχone, _, hχl⟩ :=
    exists_original_ball_smooth_ricci_cutoff g hg hn o hRic'
  let η : C^∞⟮I, M; ℝ⟯ := ⟨χ, hχ⟩
  let K := tsupport (η : M → ℝ)
  have hηone : EqOn (η : M → ℝ) (fun _ => 1) (riemannianBallOf g o (3 / 2)) :=
    fun x hx => hχone (show riemannianEDistOf g o x ≤ ENNReal.ofReal (3 / 2) from hx.le)
  have hAK : riemannianBallOf g o (3 / 2) ⊆ K := by
    intro x hx
    apply subset_tsupport
    change η x ≠ 0
    rw [hηone hx]
    exact one_ne_zero
  obtain ⟨_, _, _, hKA, hUK⟩ := higher_order_original_ball_volume_constants
    g hg o hδ1 hRic hAK (hχB.trans hBU)
  have hR : ricciBoundedBelowOn g U (-(((n - 1 : ℕ) : ℝ) * d)) := by
    intro x hx v
    have hc : -(((n - 1 : ℕ) : ℝ) * d) ≤ ((n - 1 : ℕ) : ℝ) * (-δ) := by
      have hm : 0 ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact (mul_le_mul_of_nonneg_right hc (metric_inner_self_nonneg g x v)).trans
      (hRic x hx v)
  apply hgood k hk M g U u hu hharm hL hR η hχc (hχB.trans hBU)
    hχB Subset.rfl (fun x => (hχr x).1) (fun x => (hχr x).2)
    (fun x _ => by
      have hx := hχl x
      rw [laplacian_levi_eq g hχ x] at hx
      exact hx)
    (fun a b => (hGi a b).mono_set hBU) (fun a => (hHess a).1)
    ?_ ?_ ?_ (isOpen_lt (continuous_riemannianEDist g o) continuous_const)
    hηone hApos hKA ℓ hℓ
  · intro a b
    have hsub := setIntegral_mono_set (hGi a b)
      (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall hBU)
    calc
      _ ≤ ∫ x in U,
          (g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0) ^ 2
            ∂μ := hsub
      _ ≤ δ ^ 2 * μ.real U := hG a b
      _ ≤ δ ^ 2 * (C * μ.real B) := mul_le_mul_of_nonneg_left hUB (sq_nonneg _)
      _ = (δ ^ 2 * C) * μ.real B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hGs measureReal_nonneg
  · intro a
    calc
      _ ≤ H * δ * μ.real U := (hHess a).2
      _ ≤ H * δ * (C * μ.real B) :=
        mul_le_mul_of_nonneg_left hUB (mul_nonneg hH.le hδ.le)
      _ = (H * δ * C) * μ.real B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hHs measureReal_nonneg
  · exact (measureReal_mono hBU hmass.2).trans hUK
end DifferentialGeometry
