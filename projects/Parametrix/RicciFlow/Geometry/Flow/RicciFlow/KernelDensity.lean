/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.TerminalDensityConsumer
import RicciFlow.Geometry.Flow.RicciFlow.HeatAdjoint

/-! # The actual backward equation of the same supplied Ricci-flow kernel -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Flow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- On an interior original time, the actual Ricci equation identifies the
endpoint-safe volume rate with minus the actual scalar curvature. -/
theorem volumeRateWithin_eq_neg_scalar {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b t : ℝ} (ht : t ∈ Ioo a b) (hreg : t ∈ D.regular) (x : M) :
    volumeRateWithin S.base.metric a b t x = -S.scalar t x := by
  have hpde : ∀ (y : M) (v w : TangentSpace I y),
      HasDerivAt (fun s => (S.base.metric s).inner y v w)
        (-2 * ricciTensor (S.base.metric t) y v w) t := by
    intro y v w
    have hd := metricDerivAt S hS ⟨t, hreg⟩ y v w
    change HasDerivAt (fun s => (S.base.metric s).inner y v w)
      (-2 * S.ricciAt t y (vec2 v w)) t at hd
    simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hd
  rw [volumeRateWithin_eq_half_traceTimeDerivMetric _ ht,
    traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow S.base.metric hpde]
  change (1 / 2 : ℝ) * (-2 * metricScalarAt (S.base.metric t) x) =
    -metricScalarAt (S.base.metric t) x
  ring

variable [CompactSpace M]

/-- Reflecting the given kernel's actual earlier-variable equation gives the
backward adjoint equation for the same fixed-pole density. This uses only interior
times, so no endpoint equation is silently extended. -/
theorem terminalDensity_hasDerivAt {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b B τ : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K) (hB : B ≤ b)
    (hτ : τ ∈ Ioo 0 (B - a)) (hreg : B - τ ∈ D.regular) (p x : M) :
    HasDerivAt (fun t => terminalDensity K p B t x)
      (laplacian (LeviCivita (S.base.metric (B - τ))) (S.base.metric (B - τ))
          (terminalDensity K p B τ) x -
        S.scalar (B - τ) x * terminalDensity K p B τ x) τ := by
  have ha : a < B - τ := by linarith [hτ.2]
  have ht : B - τ < B := by linarith [hτ.1]
  have hd := (hK.adjoint (B - τ) B ha.le ht hB p x).hasDerivAt (Icc_mem_nhds ha ht)
  have hr := volumeRateWithin_eq_neg_scalar S hS ⟨ha, ht.trans_le hB⟩ hreg x
  rw [hr] at hd
  have hh := hd.comp τ ((hasDerivAt_id τ).const_sub B)
  convert hh using 1 <;> dsimp only [terminalDensity, Function.comp_def, sliceLaplacian]
  change laplacian (LeviCivita (S.base.metric (B - τ))) (S.base.metric (B - τ))
      (fun z => K p B z (B - τ)) x - S.scalar (B - τ) x * K p B x (B - τ) = _
  ring

end RicciFlow.Geometry.Flow
