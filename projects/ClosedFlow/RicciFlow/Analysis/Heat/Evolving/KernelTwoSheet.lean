/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelLocalIsometry
import RicciFlow.Geometry.Measure.TwoSheetDensity

/-! # The actual two-pole kernel identity on a double cover

Both kernels are supplied evolving heat kernels, with ordinary Riemannian
volume normalization. Heat uniqueness proves the probability pushforwards;
the free two-sheet geometry then proves the sum, with no factor of one half.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The SUM over the two lifted terminal poles equals the base heat kernel.
All measures use ordinary Riemannian volume. The kernels themselves, rather
than a density-sum assumption, supply both measure transport laws. -/
theorem IsEvolvingHeatKernel.two_pole_sum_of_two_sheet_local_isometry
    {g : ℝ → SmoothRiemannianMetric I M} {gLift : ℝ → SmoothRiemannianMetric I N}
    {K : KernelFunction M} {KLift : KernelFunction N} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hLift : IsEvolvingHeatKernel gLift a b KLift)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {π : N → M} (hπ : IsLocalDiffeomorph I I ∞ π)
    (hmetric : ∀ r ∈ Icc a b, ∀ y, ∀ v w : TangentSpace I y,
      (gLift r).inner y v w =
        (g r).inner (π y) (mfderiv I I π y v) (mfderiv I I π y w))
    (d : N ≃ₘ⟮I, I⟯ N) (hinv : Function.Involutive d) (hfree : ∀ y, d y ≠ y)
    (hproj : ∀ y, π (d y) = π y)
    (hfiber : ∀ x y, π x = π y → y = x ∨ y = d x)
    (hdeckmetric : ∀ r ∈ Icc a b, ∀ y, ∀ v w : TangentSpace I y,
      (gLift r).inner y v w =
        (gLift r).inner (d y) (mfderiv I I d y v) (mfderiv I I d y w)) (q y : N) :
    KLift q t y s + KLift (d q) t y s = K (π q) t (π y) s := by
  have hmap := hK.map_conjugateKernelMeasure_of_local_isometry hLift has hst htb
    hπ.contMDiff (hπ.isLocalDiffeomorphOn univ) hmetric q
  have hdeck := hLift.map_conjugateKernelMeasure_of_local_isometry hLift has hst htb
    d.contMDiff (d.isLocalDiffeomorph.isLocalDiffeomorphOn univ) hdeckmetric q
  rw [conjugateKernelMeasure_of_lt gLift KLift hst,
    conjugateKernelMeasure_of_lt g K hst] at hmap
  rw [conjugateKernelMeasure_of_lt gLift KLift hst,
    conjugateKernelMeasure_of_lt gLift KLift hst] at hdeck
  have hc (p : N) : Continuous (fun z => KLift p t z s) :=
    (hLift.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hcBase : Continuous (fun z => K (π q) t z s) :=
    (hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)
  have heq := RicciFlow.Geometry.Measure.density_add_eq_comp_of_two_sheet_local_isometry
    (g s) (gLift s) hπ (hmetric s ⟨has, hst.le.trans htb⟩)
    d.toHomeomorph hinv hfree hproj hfiber
    (ENNReal.continuous_ofReal.comp hcBase)
    (ENNReal.continuous_ofReal.comp (hc q))
    (ENNReal.continuous_ofReal.comp (hc (d q))) hmap hdeck y
  simp only [Function.comp_apply] at heq
  rw [← ENNReal.ofReal_add (hLift.positive s t has hst htb q y).le
    (hLift.positive s t has hst htb (d q) y).le] at heq
  have hnonneg := add_nonneg (hLift.positive s t has hst htb q y).le
    (hLift.positive s t has hst htb (d q) y).le
  simpa only [ENNReal.toReal_ofReal hnonneg,
    ENNReal.toReal_ofReal (hK.positive s t has hst htb (π q) (π y)).le] using
    congrArg ENNReal.toReal heq

end RicciFlow.Analysis.Heat.Evolving
