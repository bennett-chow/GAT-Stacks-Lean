/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.CutoffEvolution
import RicciFlow.Analysis.Integration.HeatSourceRegularity

/-! Positive-time regularity of the actual entropy dissipation, including its
compact-cutoff spatial integral. No endpoint-zero integrability follows here. -/

noncomputable section
open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
open RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
  {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The tensor dissipation is jointly smooth on positive time and space.
The source equation supplies this regularity for the unbundled tensor formula. -/
theorem PositiveHeatKernel.entropyDissipation_joint_smooth (K : PositiveHeatKernel g) (x : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => entropyDissipation g (Module.finrank ℝ E) K.density p.1 x p.2)
      (Ioi 0 ×ˢ univ) := by
  let n := Module.finrank ℝ E
  let F := fun s y => pointedEntropyDensity g n K.density s x y * K.density s x y
  let S := fun s y => -2 * s * entropyDissipation g n K.density s x y * K.density s x y
  have hS := heatSource_joint_smooth g (F := F) (S := S) isOpen_Ioi
    (K.entropyProduct_joint_smooth n x) (fun s hs y => by
      apply (K.entropyProduct_hasDerivAt hs x y).congr_deriv
      dsimp only [F, S]
      ring)
  have hden : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => -2 * p.1 * K.density p.1 x p.2) (Ioi 0 ×ˢ univ) :=
    (contMDiffOn_const.mul contMDiffOn_fst).mul (K.joint_smooth x)
  apply (hS.div₀ hden (fun p hp => by
    have ht : 0 < p.1 := hp.1
    exact mul_ne_zero (by nlinarith only [ht]) (K.density_ne_zero ht x p.2))).congr
  intro p hp
  have ht : 0 < p.1 := hp.1
  change entropyDissipation g n K.density p.1 x p.2 =
    (-2 * p.1 * entropyDissipation g n K.density p.1 x p.2 * K.density p.1 x p.2) /
      (-2 * p.1 * K.density p.1 x p.2)
  field_simp [ht.ne', K.density_ne_zero ht x p.2]

/-- The localized dissipation integral is differentiable at positive times;
the density, cutoff and common compact support are retained explicitly. -/
theorem PositiveHeatKernel.cutoffDissipation_differentiableAt (K : PositiveHeatKernel g)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ)
    {t : ℝ} (ht : 0 < t) (x : M) :
    DifferentiableAt ℝ (fun s => ∫ y,
      entropyDissipation g (Module.finrank ℝ E) K.density s x y * φ y
        ∂kernelMeasure g K.density s x) t := by
  let n := Module.finrank ℝ E
  let F := fun s y => (entropyDissipation g n K.density s x y * φ y) * K.density s x y
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hj : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (Ioi 0 ×ˢ univ) :=
    ((K.entropyDissipation_joint_smooth x).mul
      (hφ.comp contMDiff_snd).contMDiffOn).mul (K.joint_smooth x)
  have hsupp (s : ℝ) (_hs : s ∈ Ioi 0) : Function.support (F s) ⊆ tsupport φ := by
    intro y hy
    apply subset_tsupport φ
    intro hz
    apply hy
    dsimp only [F]
    rw [hz, mul_zero, zero_mul]
  have hd := hasDerivAt_integral_of_joint_smooth_compact_support μ isOpen_Ioi hc hj hsupp ht
  apply (hd.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact K.integral_kernelMeasure hs x _

end CheegerJiangNaber
