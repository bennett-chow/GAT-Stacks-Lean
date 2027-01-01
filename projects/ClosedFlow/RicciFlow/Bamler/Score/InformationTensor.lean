/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovariantTensor.HeatInformation
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure
import RicciFlow.Analysis.Heat.Evolving.KernelRegularity
/-! # Pointwise information tensor of the same supplied heat kernel

The tensor is the actual later-variable differential product divided by the
same positive K. Its pointwise Ricci-corrected heat equation uses only the
canonical kernel contract. It is conditional on K,hK and interior in later
time; it neither constructs a kernel nor claims the integrated Fisher equation.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
namespace RicciFlow.Bamler.Score
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}

/-- Actual spatial information tensor for one fixed earlier sample. -/
def kernelInformationTensor (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (y : M) :
    Tensor0SField (I := I) (M := M) ∞ 2 :=
  heatInformationTensor (fun z => K z t y s)
    ((hK.smooth.contMDiff_spatial has hst htb).comp
      (contMDiff_id.prodMk (contMDiff_const (c := y))))
    (fun z => (hK.positive s t has hst htb z y).ne')

/-- The genuine tensor evaluates to the original differential quotient. -/
theorem kernelInformationTensor_apply (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M)
    (v w : TangentSpace I x) :
    kernelInformationTensor hK has hst htb y x (vec2 v w) =
      mvfderiv (I := I) (fun z => K z t y s) x v *
        mvfderiv (I := I) (fun z => K z t y s) x w / K x t y s :=
  heatInformationTensor_apply _ _ _ x v w

/-- Conditional pointwise matrix heat equation supplied by the canonical kernel.
All smoothness, positivity and scalar evolution premises come from the same hK.
The Ricci action is in both slots; the square uses the actual later metric. -/
theorem kernelInformationTensor_heatOperator [I.Boundaryless]
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t < b)
    (x y : M) (v w : TangentSpace I x) :
    deriv (fun r => mvfderiv (I := I) (fun z => K z r y s) x v *
        mvfderiv (I := I) (fun z => K z r y s) x w / K x r y s) t +
      kernelInformationTensor hK has hst htb.le y x (vec2 (ricciSharp (g t) x v) w) +
      kernelInformationTensor hK has hst htb.le y x (vec2 v (ricciSharp (g t) x w)) -
      roughLap0SField (g t) (kernelInformationTensor hK has hst htb.le y) x (vec2 v w) =
      -2 * K x t y s * RicciFlow.Geometry.Metric.tensorSquare (g t)
        (hessTensorAt (g t) (fun z => Real.log (K z t y s)) x) (vec2 v w) := by
  have hF : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => K q.2 q.1 y s) (Ioo s b ×ˢ univ) :=
    hK.smooth.contMDiffOn.comp
      (contMDiffOn_id.prodMk (contMDiffOn_const.prodMk contMDiffOn_const))
      (fun q hq => ⟨has, hq.1.1, hq.1.2.le⟩)
  exact heat_information_tensor_ricci_corrected isOpen_Ioo ⟨hst, htb⟩ (g t)
    (hF.of_le (by simp))
    ((hK.smooth.contMDiff_spatial has hst htb.le).comp
      (contMDiff_id.prodMk (contMDiff_const (c := y))))
    (fun z => hK.positive s t has hst htb.le z y)
    (fun z => (hK.forward s t has hst htb.le z y).hasDerivAt (Icc_mem_nhds hst htb))
    x v w
end RicciFlow.Bamler.Score
