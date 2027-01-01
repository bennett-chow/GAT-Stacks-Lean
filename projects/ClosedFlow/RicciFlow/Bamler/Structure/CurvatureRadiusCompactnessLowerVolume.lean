/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Volume.OriginalNoncollapseInterval
import RicciFlow.Bamler.Structure.OriginalParabolicEntropy

/-! # Uniform original ball-volume floors in a P-star neighborhood

One original Nash anchor gives the same positive lower-volume constant at every
point of the bounded P-star region whose actual curvature radius exceeds R.
This is the source-side geometric input for Bamler III, Lemma clause(h)
(`Lem_tdrrm_h` in arXiv:2009.03243v2), not a limiting-volume transfer theorem.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure
variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- A single explicit positive mass bounds every original radius-R ball in the
P-star region with curvature radius greater than R. The mass is chosen before
both the time and the center, and is derived from the original Nash anchor. -/
theorem volume_ball_ge_uniform_of_original_parabolicNeighborhood
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓡 n) (M := M) D)
    (hD : D.carrier.OrdConnected) (hreg : interior D.carrier ⊆ D.regular)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    (T : D.carrier) (A Tm δ : ℝ≥0) (hδ : 0 < δ)
    {a τ₀ R Y : ℝ} (hR : 0 < R) (hslab : Icc a (T : ℝ) ⊆ D.carrier)
    (hwait : a ≤ T - Tm - 2 * δ) (hτ : (δ : ℝ) ≤ τ₀) (hpast : a ≤ T - τ₀)
    (pole : M)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - τ₀) T pole) :
    let ρ := min (R / (2 * n)) (Real.sqrt δ)
    let B := waitingTransportNashBudget n Y (A / NNReal.sqrt δ) (Tm / δ)
    let α := noncollapseVolumeConstant n * Real.exp (-B) * ρ ^ n
    0 < α ∧ ∀ (t : D.carrier) (x : M),
      (⟨t, x⟩ : (metricFlowOfRicciFlowOn hD hf hK).SpaceTime) ∈
        (metricFlowOfRicciFlowOn hD hf hK).parabolicNeighborhood ⟨T, pole⟩ A Tm 0
          (hslab ⟨by linarith only [hwait, δ.coe_nonneg], sub_le_self _ Tm.coe_nonneg⟩) →
      ENNReal.ofReal R < curvatureRadius S x t →
      ENNReal.ofReal α ≤ (sliceVolume S.base.metric t)
        (riemannianBallOf (S.base.metric t) x R) := by
  intro ρ B α
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hρ : 0 < ρ := lt_min (div_pos hR (mul_pos two_pos hn)) (Real.sqrt_pos.mpr hd)
  have hnρ : (n : ℝ) * ρ ≤ R / 2 := by
    calc
      _ ≤ (n : ℝ) * (R / (2 * n)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hn.le
      _ = R / 2 := by field_simp
  have hρR : ρ ≤ R := by nlinarith
  have hsmall : ρ ^ 2 ≤ (δ : ℝ) := by
    have h := (sq_le_sq₀ hρ.le (Real.sqrt_nonneg (δ : ℝ))).2 (min_le_right _ _)
    simpa only [Real.sq_sqrt δ.coe_nonneg] using h
  refine ⟨mul_pos (mul_pos (noncollapseVolumeConstant_pos n) (Real.exp_pos _))
    (pow_pos hρ n), ?_⟩
  intro t x hmem hradius
  have htarget := pointedNashEntropy_ge_of_original_parabolicNeighborhood
    S hD hreg hf hK T t A Tm δ hδ hslab hwait hτ hpast hρ hsmall pole x hmem hN
  have hwindow : Icc ((t : ℝ) - ρ ^ 2) t ⊆ D.carrier := by
    intro s hs
    apply hslab
    have htlow : (T : ℝ) - Tm ≤ (t : ℝ) := hmem.1
    have hthi : (t : ℝ) ≤ T := by simpa only [NNReal.coe_zero, add_zero] using hmem.2.1
    refine ⟨?_, hs.2.trans hthi⟩
    linarith only [hwait, htlow, hsmall, hs.1, δ.coe_nonneg]
  have hnr : ENNReal.ofReal ((n : ℝ) * ρ) < curvatureRadius S x t :=
    (ENNReal.ofReal_le_ofReal (hnρ.trans (half_le_self hR.le))).trans_lt hradius
  have hv := volume_ball_ge_of_curvatureRadius_and_entropy_on_interval S hD hreg hf hK
    hρ le_rfl hwindow (by simpa only [finrank_euclideanSpace_fin] using NeZero.pos n) x
    (by simpa only [finrank_euclideanSpace_fin] using hnr)
    (by simpa only [finrank_euclideanSpace_fin] using htarget)
  let μ := riemannianVolumeMeasure (𝓡 n) M (S.base.metric t)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hsmallVolume : ENNReal.ofReal α ≤ μ (riemannianBallOf (S.base.metric t) x ρ) := by
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr
    simpa only [finrank_euclideanSpace_fin, sliceVolume, Measure.real] using hv
  exact hsmallVolume.trans (measure_mono fun _ hy =>
    hy.trans_le (ENNReal.ofReal_le_ofReal hρR))

end RicciFlow.Bamler.Structure
