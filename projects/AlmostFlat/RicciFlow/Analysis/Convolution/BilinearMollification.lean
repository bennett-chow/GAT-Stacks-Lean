/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.UniformSpace.LocallyUniformComposition
import DifferentialGeometry.Analysis.Integration.Convolution.Approximation
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-! # Vanishing bilinear mollification commutator

The difference between the bilinear expression in smoothed coefficients and
the smoothing of that expression tends to zero in the actual bilinear operator
norm, uniformly on compact sets. No derivatives of the coefficients enter.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 5
open Filter MeasureTheory Set
open scoped Topology Convolution
namespace ContinuousLinearMap
variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pulling back a fixed continuous bilinear map along a varying linear map is
continuous in the genuine operator norms. -/
theorem continuous_bilinearComp_diagonal (B : E →L[ℝ] E →L[ℝ] F) :
    Continuous (fun A : P →L[ℝ] E => B.bilinearComp A A) := by
  have h₁ : Continuous (fun A : P →L[ℝ] E => B.comp A) :=
    continuous_const.clm_comp continuous_id
  have h₂ : Continuous (fun A : P →L[ℝ] E => (B.comp A).flip) :=
    (flipₗᵢ ℝ P E F).continuous.comp h₁
  exact (flipₗᵢ ℝ P P F).continuous.comp (h₂.clm_comp continuous_id)

end ContinuousLinearMap
namespace ContDiffBump
variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure P} [μ.IsAddHaarMeasure]

/-- The genuine bilinear commutator of a smooth approximate identity vanishes
uniformly on each compact set for continuous compactly supported coefficients. -/
theorem tendstoUniformlyOn_bilinear_commutator
    (B : E →L[ℝ] E →L[ℝ] F) {omega : P → P →L[ℝ] E}
    (homega : Continuous omega) (hc : HasCompactSupport omega)
    {ι : Type*} {l : Filter ι} {φ : ι → ContDiffBump (0 : P)}
    (hr : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) {K : Set P} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun i x => B.bilinearComp
        (((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x)
        (((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x) -
        ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
          (fun y => B.bilinearComp (omega y) (omega y))) x)
      (fun _ => 0) l K := by
  let q : (P →L[ℝ] E) → P →L[ℝ] P →L[ℝ] F := fun A => B.bilinearComp A A
  have hq : Continuous q := B.continuous_bilinearComp_diagonal
  have hqomega : Continuous (fun y => q (omega y)) := hq.comp homega
  have hqcompact : HasCompactSupport (fun y => q (omega y)) :=
    hc.comp_left (g := q) (by
      change B.bilinearComp (0 : P →L[ℝ] E) (0 : P →L[ℝ] E) = 0
      exact ContinuousLinearMap.bilinearComp_zero_left)
  have ha := tendstoUniformly_normed_convolution (μ := μ) hr
    (hc.uniformContinuous_of_continuous homega)
  have hb := tendstoUniformly_normed_convolution (μ := μ) hr
    (hqcompact.uniformContinuous_of_continuous hqomega)
  have ha' : TendstoLocallyUniformlyOn
      (fun i x => q (((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x))
      (fun x => q (omega x)) l K :=
    ha.tendstoUniformlyOn.tendstoLocallyUniformlyOn.continuous_comp homega.continuousOn hq
  have he := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp ha'
  simpa only [Pi.sub_apply, Pi.zero_apply, sub_self, q] using! he.sub hb.tendstoUniformlyOn

end ContDiffBump
