/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.LaplacianRNDensity
import CheegerColdingNaber.Analysis.Elliptic.LocalSmoothLaplacianDensity

/-! The native Radon--Nikodym density on the actual locally smooth locus. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On an open locus of local smoothness, the actual correction measure has
native Radon--Nikodym density equal to the classical Laplacian plus its bound.
Only compact tests supported in that locus are used; no global test identity is assumed. -/
theorem rnDeriv_local_laplacian_measure_eq_on_contMDiffOn
    (g : SmoothRiemannianMetric I M) {u b : M → ℝ} (hb : Continuous b)
    {U : Set M} (hU : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) → tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, u x * ΔG g φ x ∂riemannianVolumeMeasure I M g) +
        (∫ x, b x * φ x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν) :
    ν.rnDeriv (riemannianVolumeMeasure I M g) =ᵐ[
      (riemannianVolumeMeasure I M g).restrict U]
        fun x => ENNReal.ofReal (laplacian (LeviCivita g) g u x + b x) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  have hσ : IsSigmaCompact U := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K, hK, hKU⟩ := hσ
  have hsub (n : ℕ) : K n ⊆ U := hKU ▸ subset_iUnion K n
  rw [← hKU]
  apply (ae_restrict_iUnion_iff _ _).mpr
  intro n
  obtain ⟨F, hF, hFu⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn
    (hK n).isClosed hU (hsub n) hu
  let V := U ∩ interior {x | F x = u x}
  have hV : IsOpen V := hU.inter isOpen_interior
  have hKV : K n ⊆ V := fun x hx =>
    ⟨hsub n hx, mem_interior_iff_mem_nhds.mpr (hFu x hx)⟩
  have hFuV : EqOn F u V := fun x hx =>
    show x ∈ {y | F y = u y} from interior_subset hx.2
  have heq := measure_restrict_eq_density_of_local_smooth_laplacian g hb hF hV hFuV
      (fun φ hφ hs => hν φ hφ (hs.trans inter_subset_left))
  have hd : Measurable (fun x => ENNReal.ofReal (ΔG g ⟨F, hF⟩ x + b x)) :=
    ENNReal.measurable_ofReal.comp ((Δ_g_contMDiff g ⟨F, hF⟩).continuous.add hb).measurable
  have hr := rnDeriv_eq_on_restrict_of_eq_withDensity hV.measurableSet hd heq
  have hrK := hr.filter_mono (ae_mono (Measure.restrict_mono_set μ hKV))
  filter_upwards [hrK, ae_restrict_mem (hK n).measurableSet] with x hx hxK
  rw [hx, ← laplacian_levi_eq g hF,
    laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
      (hu.contMDiffAt (hU.mem_nhds (hsub n hxK))) (hFu x hxK)]

end DifferentialGeometry
