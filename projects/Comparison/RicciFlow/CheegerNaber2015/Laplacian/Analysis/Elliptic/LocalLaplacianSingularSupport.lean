/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalSmoothLaplacianDensity
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Manifold.SmoothLocalExtension
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-! The actual Lebesgue singular part vanishes on the smooth locus. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The native Lebesgue singular part of an actual Laplacian correction measure
has zero mass on every open set where the original function is smooth. -/
theorem singularPart_eq_zero_on_contMDiffOn_local_laplacian
    (g : SmoothRiemannianMetric I M) {u b : M → ℝ} (hb : Continuous b)
    {U : Set M} (hU : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) → tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, u x * ΔG g φ x ∂riemannianVolumeMeasure I M g) +
        (∫ x, b x * φ x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν) :
    (ν.singularPart (riemannianVolumeMeasure I M g)) U = 0 := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let σ := ν.singularPart μ
  let : IsLocallyFiniteMeasure σ :=
    Measure.isLocallyFiniteMeasure_of_le (Measure.singularPart_le ν μ)
  have hc (K : Set M) (hKU : K ⊆ U) (hK : IsCompact K) : σ K = 0 := by
    obtain ⟨F, hF, hFu⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn
      hK.isClosed hU hKU hu
    let V := U ∩ interior {x | F x = u x}
    have hV : IsOpen V := hU.inter isOpen_interior
    have hKV : K ⊆ V := fun x hx =>
      ⟨hKU hx, mem_interior_iff_mem_nhds.mpr (hFu x hx)⟩
    have hFuV : EqOn F u V := fun x hx =>
      show x ∈ {y | F y = u y} from interior_subset hx.2
    have heq := measure_restrict_eq_density_of_local_smooth_laplacian g hb hF hV hFuV
      (fun φ hφ hs => hν φ hφ (hs.trans inter_subset_left))
    have hac : ν.restrict V ≪ μ := by
      rw [heq]
      exact Measure.absolutelyContinuous_restrict.trans
        (withDensity_absolutelyContinuous μ _)
    have hs : σ.restrict V = 0 := by
      rw [show σ = ν.singularPart μ from rfl, ← Measure.singularPart_restrict ν μ hV.measurableSet]
      exact Measure.singularPart_eq_zero_of_ac hac
    have hz : σ V = 0 := by
      have hh := congrArg (fun τ : Measure M => τ univ) hs
      simpa using hh
    exact measure_mono_null hKV hz
  change σ U = 0
  rw [Measure.Regular.innerRegular.measure_eq_iSup hU]
  apply le_antisymm _ bot_le
  exact iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => (hc K hKU hK).le


/-- Local test identities suffice for the singular part to vanish off the
critical-set boundary inside the original domain. -/
theorem singularPart_inter_compl_frontier_zero_eq_zero_of_local_laplacian
    (g : SmoothRiemannianMetric I M) {u b : M → ℝ} (hb : Continuous b)
    {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (U ∩ {x | u x = 0}ᶜ))
    {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, u x * ΔG g φ x ∂riemannianVolumeMeasure I M g) +
        (∫ x, b x * φ x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν) :
    (ν.singularPart (riemannianVolumeMeasure I M g))
      (U ∩ (frontier {x | u x = 0})ᶜ) = 0 := by
  have hz : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (U ∩ interior {x | u x = 0}) := by
    apply (contMDiffOn_const :
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun _ : M => (0 : ℝ)) _).congr
    intro x hx
    exact (show x ∈ {y | u y = 0} from interior_subset hx.2)
  have hzero := singularPart_eq_zero_on_contMDiffOn_local_laplacian g hb
    (hU.inter isOpen_interior) hz
    (fun φ hφ hs => hν φ hφ (hs.trans inter_subset_left))
  have hp : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (U ∩ interior {x | u x = 0}ᶜ) :=
    hu.mono (inter_subset_inter_right U interior_subset)
  have hpos := singularPart_eq_zero_on_contMDiffOn_local_laplacian g hb
    (hU.inter isOpen_interior) hp
    (fun φ hφ hs => hν φ hφ (hs.trans inter_subset_left))
  rw [compl_frontier_eq_union_interior, inter_union_distrib_left]
  exact measure_union_null hzero hpos

end DifferentialGeometry
