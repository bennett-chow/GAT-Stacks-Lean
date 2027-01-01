/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Rigidity.GapUnscaling

/-! # Consume the shared exact v-scaling contract at the fixed gap time -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff
namespace RicciFlow.Pseudolocality.Rigidity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D Dhat : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The shared contract, when delivered, supplies exactly the pointwise law
at rescaled terminal time zero and positive backward time tau. The same
kernel and its specified rescaling occur on both sides. -/
theorem terminalV_rescaled_at_gap_time
    (S : SolutionOn (I := I) (M := M) D) (Shat : SolutionOn (I := I) (M := M) Dhat)
    (K : KernelFunction M) {a b c T tau : ℝ} (hc : 0 < c)
    (hshared : ricciVRescalingStatement S Shat K a b c hc T)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hmetric : ∀ r, Shat.base.metric r = rescaledMetricFamily S.base.metric c hc T r)
    (hT : T ∈ Ioc a b) (htau : tau ∈ Ioc 0 (c * (T - a))) (p y : M) :
    terminalV Shat (rescaledKernel (Module.finrank ℝ E) K c T) p 0 tau y =
      c ^ (-(Module.finrank ℝ E : ℝ) / 2) * terminalV S K p T (tau / c) y := by
  have hlag : tau / c ∈ Ioc 0 (T - a) :=
    ⟨div_pos htau.1 hc, (div_le_iff₀ hc).mpr (by simpa only [mul_comm] using htau.2)⟩
  have h := hshared hK hmetric T hT p (tau / c) hlag y
  simpa only [sub_self, mul_zero, mul_div_cancel₀ _ hc.ne'] using h

/-- Exact integral invariance for the shared actual Perelman density on the
moving gap ball. This consumes the scaling producer; it does not implement
or assume existence of that producer. -/
theorem terminalV_gap_ball_integral_eq_original
    (S : SolutionOn (I := I) (M := M) D) (Shat : SolutionOn (I := I) (M := M) Dhat)
    (K : KernelFunction M) {a b c T tau : ℝ} (hc : 0 < c)
    (hshared : ricciVRescalingStatement S Shat K a b c hc T)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hmetric : ∀ r, Shat.base.metric r = rescaledMetricFamily S.base.metric c hc T r)
    (hT : T ∈ Ioc a b) (htau : tau ∈ Ioc 0 (c * (T - a))) (p : M) :
    (∫ y in riemannianBallOf (Shat.base.metric (-tau)) p (Real.sqrt tau),
      terminalV Shat (rescaledKernel (Module.finrank ℝ E) K c T) p 0 tau y
        ∂riemannianVolumeMeasure (I := I) (M := M) (Shat.base.metric (-tau))) =
    ∫ y in riemannianBallOf (S.base.metric (T - tau / c)) p (Real.sqrt (tau / c)),
      terminalV S K p T (tau / c) y
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric (T - tau / c)) := by
  rw [hmetric (-tau)]
  exact rescaled_ball_integral_eq_original S.base.metric hc T tau p _ _
    (terminalV_rescaled_at_gap_time S Shat K hc hshared hK hmetric hT htau p)

end RicciFlow.Pseudolocality.Rigidity
