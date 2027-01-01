/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.InitialHeatOverlapTransport
import RicciFlow.Bamler.Structure.HeatOverlapScaling

/-! # Uniform initial overlap from actual transport data -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology NNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scale-normalized initial overlap has a positive coefficient
depending only on the displayed dimensionless comparison budgets.
The actual initial Wasserstein hypothesis supplies the overlap. -/
theorem integral_selfsimilarHeatTest_ge_uniform_of_wassersteinOne_le
    {l : ℝ} (hl : 0 < l) (hl1 : l < 1) (R Y Y₀ W A : ℝ) (D L0 L1 : ℝ≥0)
    (hsmall : 32 * (l / (1 - l)) *
      (kernelProfileLipschitz (Module.finrank ℝ E) 1 R : ℝ) ^ 2 * L0 ≤ 1)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s t r T₀ T₁ : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (hat : a ≤ t) (htr : t < r) (hr₀ : r ≤ T₀) (hr₁ : r ≤ T₁)
    (h₀b : T₀ ≤ b) (h₁b : T₁ ≤ b) (hst : s < t)
    (hα : 1 ≤ (T₀ - t) / (t - s)) (p q : M)
    (hR : ∀ x, R / (r - t) ≤ metricScalarAt (S.base.metric t) x)
    (hL0 : T₀ - r ≤ L0 * (r - t)) (hL1 : T₁ - r ≤ L1 * (r - t))
    (hW : (riemannianWassersteinOne (S.base.metric r)
      (conjugateKernelProbability S.base.metric K hK (hat.trans htr.le) hr₀ h₀b p)
      (conjugateKernelProbability S.base.metric K hK (hat.trans htr.le) hr₁ h₁b q)).toReal ≤
        D * Real.sqrt (r - t))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K t T₀ p)
    (hanchor : -Y₀ ≤ W) (hA : (T₀ - t) / (t - s) ≤ A) (hgap : t - s = r - t) :
    let n := Module.finrank ℝ E
    let d := (r - t) ^ ((n : ℝ) / 2)
    let C := kernelPowerComparisonConstant n l R Y D L1 L0
    uniformHeatOverlapLower n Y₀ A C l / d ≤
      ∫ x, selfsimilarHeatTest S.base.metric K T₀ s p W t x
        ∂conjugateKernelMeasure S.base.metric K T₁ q t := by
  let n := Module.finrank ℝ E
  let d := (r - t) ^ ((n : ℝ) / 2)
  let C := kernelPowerComparisonConstant n l R Y D L1 L0
  have hd : 0 < d := Real.rpow_pos_of_pos (sub_pos.mpr htr) _
  have hb := integral_selfsimilarHeatTest_ge_of_wassersteinOne_le hl hl1 R Y W D L0 L1
    hsmall S hS hK hg hflow hcarrier hat htr hr₀ hr₁ h₀b h₁b hst hα p q hR hL0 hL1 hW hN
  have hc := uniformHeatOverlapLower_le_scaled n (sub_pos.mpr hst)
    (sub_pos.mpr (htr.trans_le hr₀)) (kernelPowerComparisonConstant_pos n l R Y D L1 L0)
    hl hl1.le hA hanchor
  dsimp only at hc
  rw [hgap] at hc
  change uniformHeatOverlapLower n Y₀ A C l ≤
    d * selfsimilarHeatOverlapLower n (r - t) (T₀ - t) W (C * d ^ l / d) l 0 at hc
  change selfsimilarHeatOverlapLower n (t - s) (T₀ - t) W (C * d ^ l / d) l 0 ≤ _ at hb
  rw [hgap] at hb
  change uniformHeatOverlapLower n Y₀ A C l / d ≤ _
  exact (div_le_iff₀ hd).mpr ((hc.trans (mul_le_mul_of_nonneg_left hb hd.le)).trans_eq
    (mul_comm _ _))

end RicciFlow.Bamler.Structure
