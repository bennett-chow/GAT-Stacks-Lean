/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.NormalExponentialInverse
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import HarmonicMaps.MeasureTheory.Affine

import HarmonicMaps.Geometry.Riemannian.OpenNormalChartRadius

/-! # Transport of arbitrary measures on original normal balls

The pushforward uses the supplied chart inverse and the whole original metric
ball. Exact radius gives the mass identity. The integral comparison does not
assume measurability of its nonnegative integrand or finite mass.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Pushing an arbitrary measure on the whole original metric ball through the
retained normal-chart inverse preserves its ball mass and bounds every extended
nonnegative pullback integral. No Jacobian or finite-mass premise is needed. -/
theorem map_restrict_open_normal_ball
    (g : SmoothRiemannianMetric I M) (p : M) (U : TopologicalSpace.Opens M)
    {R r : ℝ} (hrR : r ≤ R) (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞)
    (hsrc : Ψ.source = Metric.ball (0 : E) R)
    (htgt : Ψ.target = Subtype.val ⁻¹' riemannianBallOf g p R)
    (hval : ∀ z ∈ Ψ.source, (Ψ z : M) = framedExpMap g p z)
    (ν : Measure U) :
    let B := (Subtype.val : U → M) ⁻¹' riemannianBallOf g p r
    let μ := (ν.restrict B).map Ψ.symm
    μ (Metric.ball (0 : E) r) = ν B ∧
      μ.restrict (Metric.ball (0 : E) r) = μ ∧
      ∀ F : U → ℝ≥0∞,
        (∫⁻ ξ in Metric.ball (0 : E) r, F (Ψ ξ) ∂μ) ≤ ∫⁻ q in B, F q ∂ν := by
  let B := (Subtype.val : U → M) ⁻¹' riemannianBallOf g p r
  let μ := (ν.restrict B).map Ψ.symm
  have hBmeas : MeasurableSet B :=
    ((isOpen_lt (continuous_riemannianEDist g p) continuous_const).preimage
      continuous_subtype_val).measurableSet
  have hBtarget : B ⊆ Ψ.target := by
    intro q hq
    rw [htgt]
    exact riemannianBallOf_mono g p hrR hq
  have hInv : B ⊆ Ψ.symm ⁻¹' Metric.ball (0 : E) r := by
    intro q hq
    change dist (Ψ.symm q) 0 < r
    rw [dist_zero_right,
      norm_symm_eq_riemannianEDist_of_open_normal_chart g p U Ψ hsrc hval (hBtarget hq)]
    exact ENNReal.toReal_lt_of_lt_ofReal hq
  have hinv : AEMeasurable Ψ.symm (ν.restrict B) :=
    (Ψ.contMDiffOn_invFun.continuousOn.mono hBtarget).aemeasurable hBmeas
  have hmass : μ (Metric.ball (0 : E) r) = ν B := by
    dsimp only [μ]
    rw [Measure.map_apply_of_aemeasurable hinv measurableSet_ball,
      Measure.restrict_apply' hBmeas, Set.inter_eq_right.mpr hInv]
  have hconcentrated : μ.restrict (Metric.ball (0 : E) r) = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply (MeasureTheory.ae_map_iff hinv measurableSet_ball).mpr
    filter_upwards [ae_restrict_mem (μ := ν) hBmeas] with q hq
    exact hInv hq
  refine ⟨hmass, hconcentrated, ?_⟩
  intro F
  change (∫⁻ ξ, F (Ψ ξ) ∂μ.restrict (Metric.ball (0 : E) r)) ≤ _
  rw [hconcentrated]
  calc
    _ ≤ ∫⁻ q in B, F (Ψ (Ψ.symm q)) ∂ν := lintegral_map_le (fun ξ => F (Ψ ξ)) hinv
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := ν) hBmeas] with q hq
      exact congrArg F (Ψ.right_inv (hBtarget hq))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The same normal-chart inverse transports the whole original physical ball;
dimensional dilation preserves its mass factor and every lower-integral bound. -/
theorem map_restrict_open_normal_ball_rescale
    (g : SmoothRiemannianMetric I M) (p : M) (U : TopologicalSpace.Opens M)
    (k : ℕ) {R t s : ℝ} (ht : 0 < t) (hsR : t * s ≤ R)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞)
    (hsrc : Ψ.source = Metric.ball (0 : E) R)
    (htgt : Ψ.target = Subtype.val ⁻¹' riemannianBallOf g p R)
    (hval : ∀ z ∈ Ψ.source, (Ψ z : M) = framedExpMap g p z)
    (ν : Measure U) :
    let B := (Subtype.val : U → M) ⁻¹' riemannianBallOf g p (t * s)
    let μ := (ν.restrict B).map Ψ.symm
    let μt := (ENNReal.ofReal t)⁻¹ ^ k • μ.map (fun ξ => t⁻¹ • ξ)
    μt (Metric.ball (0 : E) s) = (ENNReal.ofReal t)⁻¹ ^ k * ν B ∧
      μt.restrict (Metric.ball (0 : E) s) = μt ∧
      ∀ F : U → ℝ≥0∞,
        (∫⁻ η in Metric.ball (0 : E) s, F (Ψ (t • η)) ∂μt) ≤
          (ENNReal.ofReal t)⁻¹ ^ k * ∫⁻ q in B, F q ∂ν := by
  let B := (Subtype.val : U → M) ⁻¹' riemannianBallOf g p (t * s)
  let μ := (ν.restrict B).map Ψ.symm
  obtain ⟨hmass, hconcentrated, hbound⟩ :=
    map_restrict_open_normal_ball g p U hsR Ψ hsrc htgt hval ν
  have hm := μ.setLIntegral_rescale_ball k ht s (fun _ => 1)
  simp only [lintegral_one, Measure.restrict_apply_univ] at hm
  refine ⟨hm.trans (congrArg ((ENNReal.ofReal t)⁻¹ ^ k * ·) hmass), ?_, ?_⟩
  · let e : E ≃ᵐ E := MeasurableEquiv.smul₀ (t⁻¹ : ℝ) (inv_ne_zero ht.ne')
    have he : MeasurableEmbedding (fun y : E => t⁻¹ • y) := e.measurableEmbedding
    have hpre : (fun ξ : E => t⁻¹ • ξ) ⁻¹' Metric.ball (0 : E) s =
        Metric.ball (0 : E) (t * s) := by
      ext ξ
      simp only [mem_preimage, Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
      rw [inv_mul_lt_iff₀ ht]
    rw [Measure.restrict_smul, he.restrict_map, hpre, hconcentrated]
  · intro F
    have hf := μ.setLIntegral_rescale_ball k ht s (fun η => F (Ψ (t • η)))
    simp only [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at hf
    rw [hf]
    exact mul_le_mul_right (hbound F) _

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
