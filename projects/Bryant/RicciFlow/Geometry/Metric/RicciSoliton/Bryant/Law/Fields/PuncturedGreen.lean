/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.CompactTransposition
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ChartRadialCutoff

/-! # Formal adjoint identity for tests supported away from a chart center -/

noncomputable section
open Set Filter Metric Manifold MeasureTheory Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology Manifold
open BryantBlueprint
namespace BryantOrbifold.Chart
variable {X : Type*} [TopologicalSpace X] (c : Chart X)
private local instance : MeasurableSpace c.Domain := borel c.Domain
private local instance : BorelSpace c.Domain := ⟨rfl⟩
private local instance : LocallyCompactSpace c.Domain := ChartedSpace.locallyCompactSpace V _
private local instance : Nonempty c.Domain := ⟨c.origin⟩
local notation "volChart" => riemannianVolumeMeasure model c.Domain
local notation "Vec" => Cₛ^∞⟮model; V, (TangentSpace model : c.Domain → Type _)⟯

/-- Scalar multiplication regularizes a punctured smooth field whenever
the scalar vanishes in a neighborhood of the deleted center. -/
theorem exists_smooth_smul_off_center (U : (z : c.Domain) → TangentSpace model z)
    (hloc : ∀ z ≠ c.origin, ∃ S : Vec, ∀ᶠ w in 𝓝 z, U w = S w)
    (b : C^∞⟮model, c.Domain; ℝ⟯) (hb : ∀ᶠ z in 𝓝 c.origin, b z = 0) :
    ∃ S : Vec, ∀ z, S z = b z • U z := by
  refine ⟨⟨fun z => b z • U z, fun z => ?_⟩, fun _ => rfl⟩
  by_cases hz : z = c.origin
  · subst z
    apply (0 : Vec).contMDiff.contMDiffAt.congr_of_eventuallyEq
    filter_upwards [hb] with w hw
    apply congrArg (TotalSpace.mk w)
    rw [hw, zero_smul]
    rfl
  · obtain ⟨S, hS⟩ := hloc z hz
    apply (smoothSmul b b.contMDiff S).contMDiff.contMDiffAt.congr_of_eventuallyEq
    filter_upwards [hS] with w hw
    apply congrArg (TotalSpace.mk w)
    exact congrArg (b w • ·) hw

/-- Classical local solutions away from the center satisfy the transposed
equation against every compact test whose support avoids the center. -/
theorem punctured_vector_green (g : SmoothRiemannianMetric model c.Domain)
    (f : C^∞⟮model, c.Domain; ℝ⟯) (U : (z : c.Domain) → TangentSpace model z)
    (Q : Vec) (hloc : ∀ z ≠ c.origin, ∃ S : Vec, (∀ᶠ w in 𝓝 z, U w = S w) ∧
        weightedVectorLaplacian g (-f) S z = Q z)
    (W : Vec) (hW : HasCompactSupport W) (ho : c.origin ∉ tsupport W) :
    (∫ z, Real.exp (f z) * g.inner z (U z) (weightedVectorLaplacian g (-f) W z) ∂volChart g) =
      ∫ z, Real.exp (f z) * g.inner z (Q z) (W z) ∂volChart g := by
  obtain ⟨β, hβ⟩ := (SmoothBumpFunction.nhds_basis_support (I := model) (c := c.origin)
    ((isClosed_tsupport W).isOpen_compl.mem_nhds ho)).ex_mem
  let b : C^∞⟮model, c.Domain; ℝ⟯ := 1 - ⟨β, β.contMDiff⟩
  have hb : ∀ᶠ z in 𝓝 c.origin, b z = 0 := by
    filter_upwards [β.eventuallyEq_one] with y hy
    change 1 - β y = 0
    exact sub_eq_zero.mpr hy.symm
  obtain ⟨T, hT⟩ := c.exists_smooth_smul_off_center U
    (fun z hz => (hloc z hz).imp fun _ h => h.1) b hb
  have he (z : c.Domain) (hz : z ∈ tsupport W) : ∀ᶠ y in 𝓝 z, T y = U y := by
    have hβz : z ∉ tsupport β := fun h => hβ h hz
    filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hβz] with y hy
    rw [hT]
    change (1 - β y) • U y = U y
    rw [image_eq_zero_of_notMem_tsupport hy, sub_zero, one_smul]
  refine (integral_congr_ae (.of_forall fun z => ?_)).trans
    ((vector_drift_self_adjoint (g := g) (f := f) T W hW).trans
      (integral_congr_ae (.of_forall fun z => ?_)))
  · by_cases hz : z ∈ tsupport W
    · rw [(he z hz).self_of_nhds]
    · have hzero := weightedVectorLaplacianSection_zero g (-f) W
        (Filter.eventually_of_mem ((isClosed_tsupport W).isOpen_compl.mem_nhds hz)
          (fun _ hy => image_eq_zero_of_notMem_tsupport hy))
      rw [← weightedVectorLaplacianSection_apply, hzero, map_zero, map_zero]
  · by_cases hz : z ∈ tsupport W
    · obtain ⟨S, hS, hL⟩ := hloc z (fun h => ho (h ▸ hz))
      have H := weightedVectorLaplacian_congr_locally (g := g) (-f) T S ((he z hz).and hS |>.mono
        (fun _ hy => hy.1.trans hy.2))
      dsimp only
      rw [H, hL]
    · dsimp only
      rw [show W z = (0 : TangentSpace model z) from image_eq_zero_of_notMem_tsupport hz,
        map_zero, map_zero]

/-- A bounded field smooth on a punctured chart can be integrated against
any compactly supported smooth test. -/
theorem punctured_pairing_integrable (g : SmoothRiemannianMetric model c.Domain)
    (f : C^∞⟮model, c.Domain; ℝ⟯) (U : (z : c.Domain) → TangentSpace model z)
    (hloc : ∀ z ≠ c.origin, ∃ S : Vec, ∀ᶠ w in 𝓝 z, U w = S w)
    {K : ℝ} (hU : ∀ z, √(g.inner z (U z) (U z)) ≤ K)
    (W : Vec) (hW : HasCompactSupport W) :
    Integrable (fun z => Real.exp (f z) * g.inner z (U z) (W z)) (volChart g) := by
  let P := fun z => Real.exp (f z) * K * √(g.inner z (W z) (W z))
  have hP : Continuous P := ((Real.continuous_exp.comp f.contMDiff.continuous)
    |>.mul continuous_const).mul (vectorPairing g W W).contMDiff.continuous.sqrt
  have hPc : HasCompactSupport P := by
    apply HasCompactSupport.of_support_subset_isCompact hW
    intro z hz
    by_contra hn
    apply hz
    change Real.exp (f z) * K * √(g.inner z (W z) (W z)) = 0
    rw [show W z = (0 : TangentSpace model z) from image_eq_zero_of_notMem_tsupport hn,
      map_zero, Real.sqrt_zero, mul_zero]
  apply (Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hP hPc).mono'
  · apply Measurable.aestronglyMeasurable
    apply measurable_of_continuousOn_compl_singleton c.origin
    intro z hz
    obtain ⟨S, hS⟩ := hloc z hz
    have H := ((Real.continuous_exp.comp f.contMDiff.continuous).mul
      (vectorPairing g S W).contMDiff.continuous).continuousAt (x := z)
    apply ContinuousAt.continuousWithinAt (H.congr ?_)
    filter_upwards [hS] with y hy
    exact congrArg (fun v => Real.exp (f y) * g.inner y v (W y)) hy.symm
  · refine .of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    dsimp [P]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((g.abs_metric_inner_le_sqrt_metric_quadratic z _ _).trans
      (mul_le_mul_of_nonneg_right (hU z) (Real.sqrt_nonneg _))) (Real.exp_pos _).le

end BryantOrbifold.Chart
