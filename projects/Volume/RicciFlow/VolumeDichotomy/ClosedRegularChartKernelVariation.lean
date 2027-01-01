/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatFixedAdjoint
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportVariation
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

/-! # Variation of a compact energy test against the actual regular-chart kernel

The volume rate cancels the zero-order term in the conjugate heat
equation for the same pole. The reference measure is the volume of the
chart metric at the integration time.
-/
noncomputable section
open Set Function Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- The time derivative of a compactly supported test paired with the
original kernel density on its moving regular chart. -/
theorem regularChart_hasDerivAt_compact_kernel_pairing
    {I : Set ℝ} (F : MetricFlow.{u} I) (φ : F.RegularChart) (p : F.SpaceTime)
    {c d : ℝ} (hc : c ∈ φ.kernelTimes p.time) (hd : d ∈ φ.kernelTimes p.time)
    (A : ℝ → φ.Carrier → ℝ)
    (hA : ContMDiffOn (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) 1 (uncurry A) (Ioo c d ×ˢ univ))
    {K : Set φ.Carrier} (hK : IsCompact K) (hz : ∀ s ∈ Ioo c d, ∀ x ∉ K, A s x = 0)
    {t : ℝ} (ht : t ∈ Ioo c d) :
    let v := φ.kernelDensity p
    HasDerivAt (fun s => ∫ x, A s x * v s x
      ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s))
      (∫ x, deriv (fun s => A s x) t * v t x - A t x * sliceLaplacian φ.metric t (v t) x
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)) t := by
  intro v
  have hv := φ.isConjugateHeatOn_kernelDensity p hc hd (ht.1.trans ht.2).le
  have hg := φ.isRicciFlowOn.locallySmooth c hc.1 d hd.1 (ht.1.trans ht.2).le
  let G (s : ℝ) (x : φ.Carrier) := A s x * v s x
  have hG : ContMDiffOn (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) 1 (uncurry G) (Ioo c d ×ˢ univ) :=
    hA.mul (hv.jointSmooth.of_le (by simp))
  have hdG := hasDerivAt_integral_riemannianMeasureFamily_of_compact_support
    φ.metric isOpen_Ioo
    (fun α i j => (chartGramMatrix_joint_contMDiffOn φ.metric (Icc c d) hg.contMDiffOn α i j).mono
      (prod_mono Ioo_subset_Icc_self subset_rfl))
    G hG hK (fun s hs x hx => by simp only [G, hz s hs x hx, zero_mul]) ht
  apply hdG.congr_deriv
  apply integral_congr_ae
  filter_upwards with x
  have hA' := hA.contMDiffAt (x := (t, x)) ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have hline : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 1 (fun s => A s x) t :=
    hA'.comp t (contMDiffAt_id.prodMk contMDiffAt_const)
  have hdt := (contMDiffAt_iff_contDiffAt.mp hline).differentiableAt (by simp)
  have hp := (hdt.hasDerivAt.mul (hv.equation t ht x)).deriv
  change deriv (fun s => G s x) t = _ at hp
  rw [hp]
  dsimp only [G, v]
  ring

end RicciFlow.VolumeDichotomy
