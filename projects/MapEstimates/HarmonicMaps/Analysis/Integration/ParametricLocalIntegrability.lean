/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Integration.OrthonormalParametricVolume
import Mathlib.MeasureTheory.Function.LocallyIntegrable


/-! # Local integrability in an actual parametrization

A compact coordinate set has compact image. Exact weighted integrability and
the continuous reciprocal of the positive actual Jacobian remove the weight
on that compact set. No uniform lower bound outside the compact set is needed.
-/
noncomputable section
open Manifold Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local integrability for the actual metric volume transports to ordinary
Euclidean local integrability on any actual smooth parametrization source. -/
theorem locallyIntegrableOn_comp_parametrization
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : SmoothRiemannianMetric I M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1)
    {f : M → F} (hf : LocallyIntegrable f (riemannianVolumeMeasure I M g)) :
    LocallyIntegrableOn (fun z => f (Ψ z)) Ψ.source volume := by
  classical
  let b := stdOrthonormalBasis ℝ E
  rw [locallyIntegrableOn_iff Ψ.open_source.isLocallyClosed]
  intro K hKs hK
  have hi : IsCompact (Ψ '' K) :=
    hK.image_of_continuousOn (Ψ.contMDiffOn_toFun.continuousOn.mono hKs)
  have hfi := hf.integrableOn_isCompact hi
  have hJf := (integrableOn_image_param_orthonormal_iff g Ψ b f
    hK.measurableSet hKs hfi.aestronglyMeasurable).mp hfi
  have hJ := (continuousOn_orthonormalParamDensity g b Ψ.open_source
    Ψ.contMDiffOn_toFun).mono hKs
  have hn (z : E) (hz : z ∈ K) : orthonormalParamDensity g Ψ b z ≠ 0 :=
    (orthonormalParamDensity_pos g Ψ b (hKs hz)).ne'
  have hprod := hJf.continuousOn_smul (hJ.inv₀ hn) hK
  apply hprod.congr
  exact ae_restrict_of_forall_mem hK.measurableSet fun z hz => by
    dsimp only [Pi.inv_apply]
    rw [smul_smul, inv_mul_cancel₀ (hn z hz), one_smul]

end DifferentialGeometry.Integral.Measure
end
