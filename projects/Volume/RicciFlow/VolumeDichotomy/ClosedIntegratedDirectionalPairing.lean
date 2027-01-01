/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMixedHeatGradientResidual
import RicciFlow.Geometry.Flow.RicciFlow.ConjugateHeatGradientEnergy
import RicciFlow.Analysis.Heat.Evolving.AbsoluteResidualIntegral
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # Propagation of the absolute directional derivative under closed heat flow -/

noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The spacetime pairing in the mixed Gaussian test is controlled by the
initial directional derivative, the initial energy of the seed, and the Hessian
energy of the signed coordinate, all observed from the very same terminal pole. -/
theorem closedLine_integrated_directional_pairing_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a B s T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a B K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a B)
    (has : a ≤ s) (hsT : s < T) (hTB : T ≤ B)
    (hflow : Ioo s T ⊆ J.regular) (hcarrier : Icc s T ⊆ J.carrier)
    (p : M) (y u : ℝ → M → ℝ) :
    let g := S.base.metric
    let ν := fun t => conjugateKernelMeasure g K T p t
    let heat := fun (w : ℝ → M → ℝ) =>
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Icc s T ×ˢ univ) ∧
        ∀ t ∈ Ioo s T, ∀ x, HasDerivAt (fun q => w q x) (sliceLaplacian g t (w t) x) t
    let P (t : ℝ) (x : M) := (g t).inner x (gradientFun (g t) (y t) x)
      (gradientFun (g t) (u t) x)
    heat y → heat u →
      (∫ t in s..T, ∫ x, |P t x| ∂ν t) ≤ (T - s) * ((∫ x, |P s x| ∂ν s) +
        2 * Real.sqrt (∫ t in s..T, ∫ x, normSq0S (g t) x 2
          (hessTensorAt (g t) (y t) x) ∂ν t) *
        Real.sqrt ((∫ x, normGradSqFun (g s) (u s) x ∂ν s) / 2)) := by
  intro g ν heat P hy hu
  let A t := ∫ x, normSq0S (g t) x 2 (hessTensorAt (g t) (y t) x) ∂ν t
  let C := Real.sqrt ((∫ x, normGradSqFun (g s) (u s) x ∂ν s) / 2)
  let bound := (∫ x, |P s x| ∂ν s) + 2 * Real.sqrt (∫ t in s..T, A t) * C
  have times : Icc s T ⊆ Icc a T := Icc_subset_Icc has le_rfl
  have metric := hg.contMDiffOn.mono (prod_mono (Icc_subset_Icc has hTB) Subset.rfl)
  have pair := gradient_pairing_contMDiffOn_family g metric y u hy.1 hu.1
  have avg {f : ℝ → M → ℝ} (cf : ContinuousOn (Function.uncurry f) (Icc s T ×ˢ univ)) :
      IntervalIntegrable (fun t => ∫ x, f t x ∂ν t) volume s T :=
    (hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hsT) hTB p times f cf
      ).intervalIntegrable_of_Icc hsT.le
  have Ai : IntervalIntegrable A volume s T := avg (hessTensorAt_normSq_family_continuousOn g
    (uniqueDiffOn_Icc hsT) metric (hS.smoothMetric.metricTensor_cont.mono hcarrier) y hy.1)
  have Pi := avg (f := fun t x => |P t x|) pair.continuousOn.abs
  have leB (d : ℝ) (hd : d ∈ Ioo s T) : (∫ x, |P d x| ∂ν d) ≤ bound := by
    have incl : Icc s d ⊆ Icc s T := Icc_subset_Icc le_rfl hd.2.le
    have inner : Ioo s d ⊆ Ioo s T := Ioo_subset_Ioo le_rfl hd.2.le
    have sub := prod_mono incl (subset_rfl (a := (univ : Set M)))
    have residual := conjugate_integral_abs_le_initial_add_heat_residual hK hg has hd.1.le
      hd.2 hTB p P (pair.mono sub)
    have rhs := mixed_heatGradient_residual_integral_le S hS hK hg has hd.1.le hd.2 hTB
      (inner.trans hflow) (incl.trans hcarrier) p y u (hy.1.mono sub) (hu.1.mono sub)
      (fun t ht => hy.2 t (inner ht)) (fun t ht => hu.2 t (inner ht))
    have energy := conjugate_heat_gradient_energy S hS hK hg has hd.1.le hd.2 hTB
      (inner.trans hflow) (incl.trans hcarrier) p u (hu.1.mono sub) (fun t ht => hu.2 t (inner ht))
    have pos : 0 ≤ ∫ x, normGradSqFun (g d) (u d) x ∂ν d :=
      integral_nonneg fun x => normGradSqFun_nonneg _ _ _
    have grow : (∫ t in s..d, A t) ≤ ∫ t in s..T, A t :=
      intervalIntegral.integral_mono_interval le_rfl hd.1.le hd.2.le
        (.of_forall fun t => integral_nonneg fun x => normSq0S_nonneg _ _ _ _) Ai
    apply residual.trans (add_le_add_right (rhs.trans ?_) _)
    apply mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt grow) (by norm_num))
      (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (by positivity)
    linarith only [energy,pos]
  have integ := intervalIntegral.integral_mono_on_of_le_Ioo hsT.le Pi
    (intervalIntegrable_const (c := bound)) leB
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using integ

end RicciFlow.VolumeDichotomy
