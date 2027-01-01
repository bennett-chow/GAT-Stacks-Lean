/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.SuperRicciFlow.DistanceEnergy
import RicciFlow.Analysis.Parabolic.TwoPointCompactComparison
import RicciFlow.Geometry.Metric.Family.DistanceContinuity

/-! # Actual squared-distance comparison under super-Ricci flow.
Uses smooth upper supports at cut-locus points; no distance differentiation there.
Supporting ER-VAR-monotonicity; product heat evolution is a separate obligation. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open scoped Topology ContDiff
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem twoPoint_subsolution_le_distance_sq
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a ≤ b)
    (hSR : ∀ r ∈ Ioo a b, ∀ (x : M) (v : TangentSpace I x),
      -2 * ricciTensor (g r) x v v ≤ deriv (fun s => (g s).inner x v v) r)
    {u : ℝ → M → M → ℝ}
    (hu : ContinuousOn (fun p : ℝ × M × M => u p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hreg : ContMDiffOn (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) 2
      (fun p : ℝ × M × M => u p.1 p.2.1 p.2.2) (Ioo a b ×ˢ univ))
    (hsub : ∀ r ∈ Ioo a b, ∀ x y, twoPointHeatOperator g u r x y ≤
      -(4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2))
    (hinit : ∀ x y, u a x y ≤ (riemannianEDistOf (g a) x y).toReal ^ 2) :
    ∀ r ∈ Icc a b, ∀ x y, u r x y ≤ (riemannianEDistOf (g r) x y).toReal ^ 2 := by
  apply compact_twoPoint_comparison g hu ((hg.continuousOn_distance hab).pow 2) hreg hsub
    (fun r hr x y ψ hψ hcontact hlower => ?_) hinit
  exact twoPointHeatOperator_distance_sq_lower_test g isOpen_Ioo
    (hg.contMDiffOn.mono (Set.prod_mono_left Ioo_subset_Icc_self)) hr
    (hSR r hr) x y ψ hψ hcontact hlower

/-- The actual heat evolution of an initial squared distance is bounded by the
current squared distance plus Bamler's energy-barrier time term. -/
theorem twoPoint_heat_le_distance_sq_add
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a ≤ b)
    (hSR : ∀ r ∈ Ioo a b, ∀ (x : M) (v : TangentSpace I x),
      -2 * ricciTensor (g r) x v v ≤ deriv (fun s => (g s).inner x v v) r)
    {u : ℝ → M → M → ℝ}
    (hu : ContinuousOn (fun p : ℝ × M × M => u p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hreg : ContMDiffOn (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) 2
      (fun p : ℝ × M × M => u p.1 p.2.1 p.2.2) (Ioo a b ×ˢ univ))
    (hheat : ∀ r ∈ Ioo a b, ∀ x y, twoPointHeatOperator g u r x y = 0)
    (hinit : ∀ x y, u a x y ≤ (riemannianEDistOf (g a) x y).toReal ^ 2) :
    ∀ r ∈ Icc a b, ∀ x y, u r x y ≤ (riemannianEDistOf (g r) x y).toReal ^ 2 +
      (4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2) * (r - a) := by
  let C : ℝ := 4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2
  let w : ℝ → M → M → ℝ := fun r x y => u r x y - C * (r - a) - 0
  have hw : ContinuousOn (fun p : ℝ × M × M => w p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ) :=
    (hu.sub (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn).sub
      continuousOn_const
  have hwr : ContMDiffOn (𝓘(ℝ).prod (I.prod I)) 𝓘(ℝ) 2
      (fun p : ℝ × M × M => w p.1 p.2.1 p.2.2) (Ioo a b ×ˢ univ) :=
    (hreg.sub (contMDiffOn_const.mul (contMDiffOn_fst.sub contMDiffOn_const))).sub
      contMDiffOn_const
  have hws (r : ℝ) (hr : r ∈ Ioo a b) (x y : M) :
      twoPointHeatOperator g w r x y ≤ -C := by
    have hAt := hreg.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show (r,x,y) ∈ Ioo a b ×ˢ univ from ⟨hr,mem_univ _⟩))
    have hut : DifferentiableAt ℝ (fun s => u s x y) r :=
      (hAt.comp r (contMDiffAt_id.prodMk
        (contMDiffAt_const.prodMk contMDiffAt_const))).contDiffAt.differentiableAt (by decide)
    have hus : ContMDiff (I.prod I) 𝓘(ℝ) 2 (fun q : M × M => u r q.1 q.2) :=
      contMDiffOn_univ.mp (hreg.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun q _ => ⟨hr,mem_univ q⟩))
    have hux : MDifferentiable I 𝓘(ℝ) (fun z => u r z y) :=
      (hus.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by decide)
    have huy : MDifferentiable I 𝓘(ℝ) (fun z => u r x z) :=
      (hus.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by decide)
    rw [show w = (fun s z v => u s z v - C * (s - a) - 0) from rfl,
      twoPointHeatOperator_sub_time_affine g hut hux huy, hheat r hr x y, zero_sub]
  have h := twoPoint_subsolution_le_distance_sq hg hab hSR hw hwr hws
    (fun x y => by simpa only [w,sub_self,mul_zero,sub_zero] using hinit x y)
  intro r hr x y
  have hh := h r hr x y
  dsimp only [w,C] at hh
  linarith
end RicciFlow.Analysis.Heat.Evolving
