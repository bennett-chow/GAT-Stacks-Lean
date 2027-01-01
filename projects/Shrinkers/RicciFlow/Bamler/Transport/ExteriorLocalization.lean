/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.UniformWorldline
import RicciFlow.Analysis.Heat.Evolving.ExteriorLocalization

/-!
# Half-ball localization from local Ricci control and actual Dirac transport cost
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Transport
open scoped Topology ContDiff
namespace RicciFlow.Bamler.Transport
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Local Ricci control on an initial ball prevents a later kernel pole with
small Dirac transport cost from lying outside its half-radius ball. -/
theorem kernel_small_dirac_cost_implies_half_ball
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a₀ b₀ a b r K T R B : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hT : 0 < T)
    (hR : 2 ≤ R)
    (hthreshold : B + localWorldlineUniformConstant (Module.finrank ℝ E) 1 K T < R / 2)
    (hslab : Icc a₀ b₀ ⊆ D.carrier) (hreg : Ioo a₀ b₀ ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a₀ b₀)
    (ha : a₀ ≤ a) (hab : a ≤ b) (hb : b ≤ b₀) (hgap : b - a ≤ T * r ^ 2)
    (O : M)
    (hRic : ∀ s ∈ Icc a b, ∀ y : M,
      riemannianEDistOf (S.base.metric a) O y < ENNReal.ofReal (R * r) →
        Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤ K / r ^ 2)
    (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernel S.base.metric a₀ b₀ kernel)
    (t : ℝ) (ht : t ∈ Icc a b) (x : M)
    (hcost : (riemannianWassersteinOne (S.base.metric a) (Measure.dirac O).toProbabilityMeasure
      (conjugateKernelProbability S.base.metric kernel hkernel ha ht.1 (ht.2.trans hb) x)).toReal <
      B * r) :
    (riemannianEDistOf (S.base.metric a) O x).toReal < R * r / 2 := by
  let C := localWorldlineUniformConstant (Module.finrank ℝ E) 1 K T
  have hC : 0 < C := localWorldlineUniformConstant_pos (Module.finrank ℝ E) (by norm_num) hT
  have hRpos : 0 < R := by linarith
  have hworld (u : ℝ) (hu : u ∈ Icc a b) (z : M)
      (hz : (riemannianEDistOf (S.base.metric a) O z).toReal = R * r / 2) :
      (riemannianWassersteinOne (S.base.metric a)
        (conjugateKernelProbability S.base.metric kernel hkernel ha hu.1 (hu.2.trans hb) z)
        (Measure.dirac z).toProbabilityMeasure).toReal ≤ C * r := by
    have hRic' : ∀ s ∈ Icc a b, ∀ y : M,
        riemannianEDistOf (S.base.metric a) z y < ENNReal.ofReal (1 * r) →
          Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤ K / r ^ 2 := by
      intro s hs y hy
      apply hRic s hs y
      have hzy : (riemannianEDistOf (S.base.metric a) z y).toReal < r := by
        simpa only [one_mul] using ENNReal.toReal_lt_of_lt_ofReal hy
      have htri : (riemannianEDistOf (S.base.metric a) O y).toReal ≤
          (riemannianEDistOf (S.base.metric a) O z).toReal+
          (riemannianEDistOf (S.base.metric a) z y).toReal := by
        let : PseudoMetricSpace M := (S.base.metric a).toPseudoMetricSpace
        exact dist_triangle O z y
      apply (ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top _ _ _) ENNReal.ofReal_ne_top).mp
      rw [ENNReal.toReal_ofReal (mul_pos hRpos hr).le]
      have hh : r ≤ R * r / 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) hr.le]
      linarith
    exact kernel_worldline_moment_le_uniform S hS hr (by norm_num) hK hT
      hslab hreg hg ha hb ⟨le_rfl,hab⟩ hgap z hRic' kernel hkernel u hu
  by_contra hn
  have hext := kernel_dirac_distance_lower_on_exterior hkernel ha hab hb (mul_pos hC hr).le O
    hworld t ht x (le_of_not_gt hn)
  have hmargin := mul_lt_mul_of_pos_right hthreshold hr
  dsimp only [C] at hext
  nlinarith
end RicciFlow.Bamler.Transport
