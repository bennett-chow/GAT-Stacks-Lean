/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyScalarMoment
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalDissipationRows
import DifferentialGeometry.Geometry.Operator.CutoffSupport

/-! # Local scalar dissipation for the true smooth steady heat kernel -/
noncomputable section
open Set Filter MeasureTheory Manifold Bamler Topology
open scoped ENNReal NNReal ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
    {f : C^∞⟮I₄, M; ℝ⟯}

def scalarTestBarrier (g : SmoothRiemannianMetric I₄ M) (w : C^∞⟮I₄, M; ℝ⟯) (C r : ℝ) :
    C^∞⟮I₄, M; ℝ⟯ :=
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g,metricScalar_smooth g⟩
  R + (-r) • w + ContMDiffMap.const (C*r^2/2)

omit [SigmaCompactSpace M] in
/-- Hamilton's scalar equation supplies a quadratic supersolution for
every test bounded by twice the squared norm of Ricci. -/
theorem weighted_scalarTestBarrier_le (hs : gradientRicciSoliton g (-f) 0)
    (w : C^∞⟮I₄, M; ℝ⟯) {C r : ℝ} (hr : 0 ≤ r) (x : M)
    (hL : -C ≤ weightedLaplacian g (-f) w x) (hw : w x ≤ 2 * normSq0S g x 2 (metricRicciAt g x)) :
    weightedLaplacian g (-f) (scalarTestBarrier g w C r) x ≤ -w x + C*r := by
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g,metricScalar_smooth g⟩
  change weightedLaplacian g (-f) (R + (-r) • w + ContMDiffMap.const (C*r^2/2)) x ≤ _
  rw [weightedLaplacian_add,weightedLaplacian_add g (-f) R ((-r) • w),weightedLaplacian_const,
    add_zero,weightedLaplacian_const_smul]
  have hs' := gradientRicciSoliton_weightedLaplacian_scalar hs x
  change weightedLaplacian g (-f) R x = _ at hs'
  rw [hs']
  linarith only [mul_le_mul_of_nonneg_left hL hr,hw]

omit [SigmaCompactSpace M] in
/-- A smooth compact test has a globally bounded drift generator. -/
theorem exists_abs_weightedLaplacian_le (w : C^∞⟮I₄, M; ℝ⟯) (hs : HasCompactSupport (w : M → ℝ)) :
    ∃ C : ℝ≥0, ∀ x, |weightedLaplacian g (-f) w x| ≤ (C:ℝ) := by
  have hk : HasCompactSupport (weightedLaplacian g (-f) w) := by
    apply HasCompactSupport.intro hs
    intro x hx
    obtain ⟨hL,hG⟩ := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
      (χ := (w : M → ℝ)) (notMem_tsupport_iff_eventuallyEq.mp hx)
    rw [← steadyHeatOperator_eq_weighted,hL,hG,map_zero,add_zero]
  obtain ⟨C,hC⟩ := (hk.isCompact_range (weightedLaplacian_contMDiff g (-f) w).continuous)
    |>.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  exact ⟨⟨max C 0,le_max_right _ _⟩,fun x => (hC _ ⟨x,rfl⟩).trans (le_max_left _ _)⟩

variable [MeasurableSpace M] [BorelSpace M]
    {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates M G} {d : Iio (0 : ℝ) → M → M → ℝ≥0∞}

/-- One physical step of the scalar energy-drop estimate. The coefficient
depends only on the fixed spatial test and works for every pole and time pair. -/
theorem _root_.BryantBlueprint.SmoothCylindricalModel.scalar_dissipation_step
    (S : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x + g.inner x (gradFun g f x) (gradientFun g u x)))
    (w : C^∞⟮I₄, M; ℝ⟯) (hs : HasCompactSupport (w : M → ℝ))
    (hwr : ∀ x, w x ≤ 2 * normSq0S g x 2 (metricRicciAt g x)) :
    ∃ C : ℝ≥0, ∀ (t : Iio (0:ℝ)) (s : Iio (t:ℝ)) (q : M),
      let τ := (t:ℝ)-s
      (∫ y, metricScalarAt g y ∂(backwardProbabilityIn e t q s : Measure M)) ≤
        metricScalarAt g q - τ*w q + (C:ℝ)*τ^2 := by
  let : ConnectedSpace M := S.connected
  obtain ⟨E,hE,heq,_⟩ := S.exists_energy_and_gradient_bound
  obtain ⟨J,hJ⟩ := exists_abs_weightedLaplacian_le (g := g) (f := f) w hs
  obtain ⟨K,hK⟩ := (hs.isCompact_range w.contMDiff.continuous).exists_bound_of_continuousOn
    (f := id) continuous_id.continuousOn
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g,metricScalar_smooth g⟩
  refine ⟨J,?_⟩
  intro t s q
  let a : Iio (0 : ℝ) := ⟨s,(mem_Iio.mp s.property).trans (mem_Iio.mp t.property)⟩
  let τ := (t:ℝ)-s
  let V := fun r => scalarTestBarrier g w J (r-a)
  let dV := fun (r : ℝ) x => -w x + (J:ℝ)*(r-a)
  have hV (r : ℝ) (x : M) : V r x = R x - (r-a)*w x + (J:ℝ)*(r-a)^2/2 := by
    change R x + -(r-a)*w x + (J:ℝ)*(r-a)^2/2 = _
    ring
  have hR (x : M) : R x ≤ E := by
    rw [← heq x]
    exact le_add_of_nonneg_right (metric_inner_self_nonneg g x _)
  apply le_trans (b := V t q)
  · apply integral_le_of_smooth_compact_minorants (backwardProbabilityIn e t q s) R
      S.scalar_nonneg hR
    intro φ hφ hp hin
    rw [integral_backwardProbabilityIn e t q s φ.contMDiff.continuous]
    apply steady_kernelEvolution_le_supersolution g f S.complete S.steady (Real.sqrt_nonneg E)
      (fun x => (heq x).trans (Real.sq_sqrt hE).symm) S.scalar_nonneg he a t s.property
      (fun _ h => h.2.trans_lt t.property) V dV _ _ _ _ φ.contMDiff hφ hp _ t
      ⟨s.property.le,le_rfl⟩ q
    · simp only [hV]
      fun_prop (disch := first | exact R.contMDiff.continuous | exact w.contMDiff.continuous)
    · refine ⟨-τ*max K 0,fun r hr x => ?_⟩
      rw [hV]
      have hw' : w x ≤ max K 0 := (le_abs_self _).trans ((hK _ ⟨x,rfl⟩).trans (le_max_left _ _))
      have hb := mul_le_mul_of_nonneg_left hw' (sub_nonneg.mpr hr.1)
      have ht := mul_le_mul_of_nonneg_right (sub_le_sub_right hr.2 (a:ℝ)) (le_max_right K 0)
      have hp := mul_nonneg J.coe_nonneg (sq_nonneg (r-(a:ℝ)))
      change (r-a)*max K 0 ≤ τ*max K 0 at ht
      have hRpos : 0 ≤ R x := S.scalar_nonneg x
      linarith only [hb,ht,hp,hRpos]
    · intro r _ x
      simp only [hV]
      have h1 := (hasDerivAt_id r).sub_const (a:ℝ)
      have ht := ((h1.mul_const (w x)).const_sub (R x)).add
        (((h1.pow 2).const_mul (J:ℝ)).div_const 2)
      convert ht.hasDerivWithinAt using 1 <;> first | rfl | dsimp only [dV,id_eq]; ring
    · exact fun r hr x => weighted_scalarTestBarrier_le S.steady w (sub_nonneg.mpr hr.1.le) x
        (abs_le.mp (hJ x)).1 (hwr x)
    · simpa only [hV,sub_self,zero_mul,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,
        zero_div,add_zero] using hin
  · rw [hV]
    change R q - τ * w q + ↑J*τ^2/2 ≤ R q - τ*w q + ↑J*τ^2
    linarith only [mul_nonneg J.coe_nonneg (sq_nonneg τ)]

/-- The scalar heat moment is uniformly bounded by twice the reciprocal
elapsed physical time, independently of its pole. -/
theorem _root_.BryantBlueprint.SmoothCylindricalModel.integral_scalar_backward_le_two_div
    (S : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x + g.inner x (gradFun g f x) (gradientFun g u x)))
    (r : Iio (0 : ℝ)) (s : Iio (r : ℝ)) (q : M) :
    (∫ y, metricScalarAt g y ∂(backwardProbabilityIn e r q s : Measure M)) ≤
      2 / ((r : ℝ) - s) := by
  apply (S.integral_scalar_backward_le he r s q).trans
  let τ := (r:ℝ)-s
  have hτ : 0 < τ := sub_pos.mpr s.property
  have hden : 0 < 2+τ*metricScalarAt g q :=
    add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg hτ.le (S.scalar_nonneg q))
  change 2*metricScalarAt g q/(2+τ*metricScalarAt g q) ≤ 2/τ
  apply (div_le_div_iff₀ hden hτ).mpr
  linarith

/-- Integrated local Ricci dissipation on any compact interval in the strict
past, uniformly over the physical pole. Its upper bound decays as the entire
interval moves to increasingly distant physical times. -/
theorem _root_.BryantBlueprint.SmoothCylindricalModel.integral_ricci_dissipation_test_le
    (S : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x + g.inner x (gradFun g f x) (gradientFun g u x)))
    (w : C^∞⟮I₄, M; ℝ⟯) (hs : HasCompactSupport (w : M → ℝ)) (hw : ∀ x, 0 ≤ w x)
    (hwr : ∀ x, w x ≤ 2 * normSq0S g x 2 (metricRicciAt g x))
    (r : Iio (0 : ℝ)) (q : M) {a b : ℝ} (hab : a ≤ b) (hb : b < r) :
    (∫ s in a..b, pastTestMean e r q w s) ≤ 2 / ((r : ℝ) - b) := by
  let : ConnectedSpace M := S.connected
  obtain ⟨E,_,heq,_⟩ := S.exists_energy_and_gradient_bound
  obtain ⟨J,hJ⟩ := S.scalar_dissipation_step he w hs hwr
  obtain ⟨D,hD⟩ := (hs.isCompact_range w.contMDiff.continuous).exists_bound_of_continuousOn
    (f := id) continuous_id.continuousOn
  have hBR (x : M) : ‖metricScalarAt g x‖ ≤ E := by
    rw [Real.norm_eq_abs,abs_of_nonneg (S.scalar_nonneg x),← heq x]
    exact le_add_of_nonneg_right (metric_inner_self_nonneg g x _)
  have hh := integral_pastTestMean_le_scalar_drop e r q (metricScalarAt g) w
    (metricScalar_smooth g).continuous.measurable w.contMDiff.continuous.measurable hBR
    (fun x => hD _ ⟨x,rfl⟩) J.coe_nonneg
    (he.continuous_integral_backwardProbabilityIn r q w.contMDiff hs hw w.contMDiff.continuous)
    hJ hab hb
  have ha := hab.trans_lt hb
  have hn : 0 ≤ pastTestMean e r q (metricScalarAt g) a := by
    rw [pastTestMean,dite_eq_left ha]
    exact integral_nonneg S.scalar_nonneg
  apply (hh.trans (sub_le_self _ hn)).trans
  rw [pastTestMean,dite_eq_left hb]
  exact S.integral_scalar_backward_le_two_div he r ⟨b,hb⟩ q

end BryantBlueprint.SphericalEnd
