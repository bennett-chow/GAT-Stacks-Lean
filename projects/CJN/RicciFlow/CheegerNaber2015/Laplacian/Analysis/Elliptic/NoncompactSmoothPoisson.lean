/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.NoncompactLocalSmoothPoisson
import DifferentialGeometry.Analysis.Integration.Measure.ContinuousRepresentative

/-! A smooth representative of the same weak solution on the full open domain. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Laplacian.MetricExtension DeGiorgi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Local elliptic regularity glues into one smooth representative of the
same actual weak solution on the full open domain, with its geometric PDE. -/
theorem HasWeakRiemannianGradLp.exists_smooth_poisson_representative
    [NeZero (Module.finrank ℝ E)]
    {g : SmoothRiemannianMetric I M} {u F : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (hF : MemLp F 2 (riemannianVolumeMeasure I M g))
    {D : Set M} (hD : IsOpen D) (hFs : ContMDiffOn I 𝓘(ℝ) ∞ F D)
    (hweak : ∀ f : compactlySupportedSmoothFunctions I M,
      tsupport (f.val : M → ℝ) ⊆ D →
      (∫ x, g.inner x (G x) (gradFun g f.val x) ∂riemannianVolumeMeasure I M g) =
        ∫ x, F x * f.val x ∂riemannianVolumeMeasure I M g)
    : ∃ v : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ v D ∧
      v =ᵐ[riemannianVolumeMeasure I M g] u ∧
      ∀ x ∈ D, laplacian (Connection.LeviCivita g) g v x = -F x := by
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hlocal := fun x hx => hG.exists_local_smooth_poisson hu hGn hF hD hFs hweak
    (x := x) hx
  obtain ⟨v, hvc, hvu⟩ := exists_continuousOn_ae_eq_of_locally_continuousOn_ae_eq μ
    (fun x hx => by
      obtain ⟨U, w, hU, hxU, hUD, hw, hwu, _⟩ := hlocal x hx
      exact ⟨U, w, hU, hxU, hUD, hw.continuousOn, hwu⟩)
  have hvs : ContMDiffOn I 𝓘(ℝ) ∞ v D := by
    apply contMDiffOn_of_locally_contMDiffOn
    intro x hx
    obtain ⟨U, w, hU, hxU, hUD, hw, hwu, _⟩ := hlocal x hx
    have hvuU : v =ᵐ[μ.restrict U] u := ae_restrict_of_ae_restrict_of_subset hUD hvu
    have heq : EqOn v w U := μ.eqOn_open_of_ae_eq (hvuU.trans hwu.symm)
      hU (hvc.mono hUD) hw.continuousOn
    exact ⟨U, hU, hxU, (hw.mono inter_subset_right).congr (fun y hy => heq hy.2)⟩
  have hvlap : ∀ x ∈ D, laplacian (Connection.LeviCivita g) g v x = -F x := by
    intro x hx
    obtain ⟨U, w, hU, hxU, hUD, hw, hwu, hwlap⟩ := hlocal x hx
    have hvuU : v =ᵐ[μ.restrict U] u := ae_restrict_of_ae_restrict_of_subset hUD hvu
    have heq : EqOn v w U := μ.eqOn_open_of_ae_eq (hvuU.trans hwu.symm)
      hU (hvc.mono hUD) hw.continuousOn
    have he : v =ᶠ[𝓝 x] w := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      exact heq hy
    rw [laplacian_congr_of_eventuallyEq (Connection.LeviCivita g) g
      (hvs.contMDiffAt (hD.mem_nhds hx)) (hw.contMDiffAt (hU.mem_nhds hxU)) he]
    exact hwlap x hxU
  classical
  let w := D.piecewise v u
  have hwD : EqOn w v D := D.piecewise_eqOn v u
  have hws : ContMDiffOn I 𝓘(ℝ) ∞ w D := hvs.congr hwD
  have hwu : w =ᵐ[μ] u := by
    have ha := (ae_restrict_iff' hD.measurableSet).mp hvu
    filter_upwards [ha] with x hx
    by_cases hxD : x ∈ D
    · exact (hwD hxD).trans (hx hxD)
    · exact piecewise_eq_of_notMem D v u hxD
  refine ⟨w, hws, hwu, ?_⟩
  intro x hx
  have he : w =ᶠ[𝓝 x] v := by
    filter_upwards [hD.mem_nhds hx] with y hy
    exact hwD hy
  rw [laplacian_congr_of_eventuallyEq (Connection.LeviCivita g) g
    (hws.contMDiffAt (hD.mem_nhds hx)) (hvs.contMDiffAt (hD.mem_nhds hx)) he]
  exact hvlap x hx
end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
