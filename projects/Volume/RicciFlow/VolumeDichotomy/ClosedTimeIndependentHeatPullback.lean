/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Geometry.Operator.Laplacian.LocalIsometry

/-! # Heat under a time-independent local spatial isometry -/
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] [ChartedSpace H M] [ChartedSpace H' M']
  [IsManifold I ∞ M] [IsManifold J ∞ M'] [T2Space M] [T2Space M']
  [BoundarylessManifold I M] [BoundarylessManifold J M']

/-- Pulling back a classical heat solution by one fixed spatial map preserves the heat equation
on the entire interval when the map is a local isometry at every interior time. -/
theorem closedLine_heat_pullback_on_slab (D : RealTimeInterval)
    (g : ℝ → SmoothRiemannianMetric I M) (g' : ℝ → SmoothRiemannianMetric J M')
    (χ : M → M') (hχ : IsLocalDiffeomorph I J ∞ χ)
    (hinner : ∀ t ∈ D.regular, ∀ x (v w : TangentSpace I x),
      (g' t).inner (χ x) (mfderiv I J χ x v) (mfderiv I J χ x w) = (g t).inner x v w)
    (u : ℝ → M' → ℝ) (hu : IsHeatOn D (leviCivitaFamily g') u) :
    IsHeatOn D (leviCivitaFamily g) (fun t x => u t (χ x)) := by
  have hm : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) ∞ (fun p : ℝ × M => (p.1,χ p.2)) :=
    contMDiff_fst.prodMk (hχ.contMDiff.comp contMDiff_snd)
  refine ⟨hu.jointSmooth.comp hm.contMDiffOn (fun p hp => ⟨hp.1,mem_univ _⟩),
    hu.jointCont.comp hm.continuous.continuousOn (fun p hp => ⟨hp.1,mem_univ _⟩),
    fun t ht => (hu.sliceSmooth t ht).comp hχ.contMDiff,?_⟩
  intro t ht x
  have hl := laplacianAt_leviCivitaFamily_comp g g' t isOpen_univ (hχ.isLocalDiffeomorphOn univ)
    (fun x _ => hinner t ht x) (hu.sliceSmooth t (D.regular_subset ht)) (mem_univ x)
  change HasDerivAt (fun z => u z (χ x))
    (laplacianAt (leviCivitaFamily g) t (u t ∘ χ) x + 0 * u t (χ x)) t
  rw [hl]
  exact hu.equation t ht (χ x)

end RicciFlow.VolumeDichotomy
