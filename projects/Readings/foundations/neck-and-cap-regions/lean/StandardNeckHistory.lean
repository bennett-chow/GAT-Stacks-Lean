/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardScalarLower
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ShrinkingCylinder
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.SlabScalarLowerBarrier

/-! # The age of a standard cap in terminal curvature units

The scalar estimate is proved for the actual complete standard solution on each
closed slab strictly before time one. The geometric closeness to a cylinder is
a separate input in the canonical-neighborhood argument. -/

noncomputable section

open Bundle Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.StandardNeckHistory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Local reciprocal heat inequality for an actual metric Laplacian. The
time derivative may be one-sided at an endpoint of a comparison slab. -/
theorem reciprocal_heat_at (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (u : ℝ → M → ℝ) {t a : ℝ} {J : Set ℝ} (x : M)
    (htime : HasDerivWithinAt (fun s => u s x) a J t) (huniq : UniqueDiffWithinAt ℝ J t)
    (hspace : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t)) (hpos : ∀ y, 0 < u t y)
    (hevol : (2 / 3 : ℝ) * u t x ^ 2 ≤ a - laplacianAt G t (u t) x) :
    derivWithin (fun s => (u s x)⁻¹) J t -
      laplacianAt G t (fun y => (u t y)⁻¹) x ≤ -(2 / 3 : ℝ) := by
  have he := laplacianAt_rpow G t (-1 : ℝ)
    (fun y => hspace.mdifferentiableAt (by simp)) hpos
    (gradientFun_mdiffAt (G.metric t) hspace x)
  have h2 : u t x ^ (-(2 : ℝ)) = (u t x ^ 2)⁻¹ := by
    rw [Real.rpow_neg (hpos x).le, Real.rpow_two]
  have h3 : u t x ^ (-(3 : ℝ)) = (u t x ^ 3)⁻¹ := by
    rw [Real.rpow_neg (hpos x).le]
    norm_num
  norm_num only [show (-1 : ℝ) - 1 = -2 by norm_num,
    show (-1 : ℝ) - 2 = -3 by norm_num, Real.rpow_neg_one, h2, h3] at he
  have ht' := (htime.inv (hpos x).ne').derivWithin huniq
  change derivWithin (fun s => (u s x)⁻¹) J t = -a / u t x ^ 2 at ht'
  rw [ht', he]
  let v := gradientAt G t (u t) x
  have hgrad := metric_inner_self_nonneg (G.metric t) x v
  have hsq : 0 < u t x ^ 2 := sq_pos_of_pos (hpos x)
  have hc : 0 < u t x ^ 3 := pow_pos (hpos x) _
  have hnonneg : 0 ≤ 2 * (u t x ^ 3)⁻¹ * (G.metric t).inner x v v :=
    mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hc.le)) hgrad
  have hd := (le_div_iff₀ hsq).mpr hevol
  change -a / u t x ^ 2 -
    (-1 * (u t x ^ 2)⁻¹ * laplacianAt G t (u t) x +
      (2 * (u t x ^ 3)⁻¹) * (G.metric t).inner x v v) ≤ _
  simp only [div_eq_mul_inv] at hd ⊢
  linarith only [hnonneg, hd]
-- End of reciprocal_heat_at

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The reciprocal scalar barrier on a full closed slab of a standard
solution. Completeness and the curvature bound come from that solution. -/
theorem standard_scalar_floor (S : PartialStandardSolution) (t : ℝ)
    (ht : t ∈ S.domain) (ht1 : t < 1) (x : E3) :
    (1 - (2 / 3 : ℝ) * t)⁻¹ ≤ metricScalarAt (S.metric t) x := by
  have hdom := (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos t).mp ht
  by_cases hzero : t = 0
  · subst t
    simpa using S.one_le_scalar 0 ht x
  have hT : 0 < t := lt_of_le_of_ne hdom.1 (Ne.symm hzero)
  let Q := S.toSolutionOn
  let G := flowG Q
  have hQ : IsSolutionOn Q := S.isSolutionOn
  have hslab := (Icc_subset_lifetimeInterval_iff S.lifetime S.lifetime_pos t hT.le).mpr hdom.2
  have hreg (s : ℝ) (hs : s ∈ Icc 0 t) (hp : 0 < s) :
      s ∈ (lifetimeInterval S.lifetime S.lifetime_pos).regular :=
    (mem_lifetimeInterval_regular S.lifetime S.lifetime_pos s).mpr
      ⟨hp, (ENNReal.ofReal_le_ofReal hs.2).trans_lt hdom.2⟩
  obtain ⟨K, hK, hRm⟩ := S.curvature_bound t hT.le hdom.2
  have hnorm : ∀ s ∈ Icc 0 t, ∀ y : E3, nablaKRm04NormSqIntrinsic Q 0 s y ≤ K ^ 2 :=
    fun s hs y => (Real.sqrt_le_iff.mp (hRm s hs y)).2
  have hcut := nonempty_shi_barrier_cutoff_data_of_solution Q hQ hT hslab
    (fun s hs => hreg s ⟨hs.1.le, hs.2⟩ hs.1)
    (S.complete 0 (hslab ⟨le_rfl, hT.le⟩)) (sq_nonneg K) hnorm
  have hR (s : ℝ) (hs : s ∈ Icc 0 t) (y : E3) : 1 ≤ Q.scalar s y :=
    S.one_le_scalar s (hslab hs) y
  have hpos (s : ℝ) (hs : s ∈ Icc 0 t) (y : E3) : 0 < Q.scalar s y :=
    zero_lt_one.trans_le (hR s hs y)
  let q := fun s y => (2 / 3 : ℝ) * s - 1 + (Q.scalar s y)⁻¹
  have hcont : ContinuousOn (fun z : ℝ × E3 => q z.1 z.2) (Icc 0 t ×ˢ univ) :=
    ((continuous_const.mul continuous_fst).sub continuous_const).continuousOn.add
      ((hQ.scalarCont.mono (prod_mono hslab subset_rfl)).inv₀
        (fun z hz => (hpos z.1 hz.1 z.2).ne'))
  have htime (s : ℝ) (hs : s ∈ Icc 0 t) (_hp : 0 < s) (y : E3) :
      DifferentiableWithinAt ℝ (fun r => q r y) (Icc 0 t) s :=
    ((differentiableWithinAt_id.const_mul (2 / 3 : ℝ)).sub_const 1).add
      ((hQ.scalarTime hs hslab y).inv (hpos s hs y).ne')
  have hspace (s : ℝ) (hs : s ∈ Icc 0 t) (_hp : 0 < s) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (q s) :=
    contMDiff_const.add ((scalarSmoothOfSolution Q s).inv₀ (fun y => (hpos s hs y).ne'))
  have hinit (y : E3) : q 0 y ≤ 0 := by
    have h := inv_anti₀ zero_lt_one (hR 0 ⟨le_rfl, hT.le⟩ y)
    simp only [q, mul_zero, zero_sub]
    rw [inv_one] at h
    linarith
  have hbound (s : ℝ) (hs : s ∈ Icc 0 t) (y : E3) : q s y ≤ 1 := by
    have h := inv_anti₀ zero_lt_one (hR s hs y)
    rw [inv_one] at h
    dsimp only [q]
    linarith [hs.2]
  have hheat (s : ℝ) (hs : s ∈ Icc 0 t) (hp : 0 < s) (y : E3) :
      parabolicOperatorWithDrift G t (fun _ _ => 0) q s y ≤ 0 := by
    have hscalar := scalar_curvature_evolution Q hQ ⟨s, hreg s hs hp⟩ y
    have hder : HasDerivWithinAt (fun v => Q.scalar v y)
        (laplacianAt G s (Q.scalar s) y + 2 * normSq0S (Q.family.metric s) y 2 (Q.ricci s y))
        (Icc 0 t) s := hscalar.mono hslab
    have htrace := ricciNorm_ge_scalar_sq_div_finrank Q s y
    change (1 / (Module.finrank ℝ E3 : ℝ)) * Q.scalar s y ^ 2 ≤
      normSq0S (Q.family.metric s) y 2 (Q.ricci s y) at htrace
    norm_num only [finrank_euclideanSpace_fin, Nat.cast_ofNat] at htrace
    have hrec := reciprocal_heat_at G Q.scalar y hder ((uniqueDiffOn_Icc hT) s hs)
      (scalarSmoothOfSolution Q s) (hpos s hs) (by
        linarith only [htrace])
    have hrecspace := (scalarSmoothOfSolution Q s).inv₀ (fun z => (hpos s hs z).ne')
    have htime' := (hder.inv (hpos s hs y).ne').derivWithin ((uniqueDiffOn_Icc hT) s hs)
    change derivWithin (fun v => (Q.scalar v y)⁻¹) (Icc 0 t) s = _ at htime'
    rw [htime'] at hrec
    have hdt := ((((hasDerivAt_id s).const_mul (2 / 3 : ℝ)).sub_const 1).hasDerivWithinAt.add
      (hder.inv (hpos s hs y).ne')).derivWithin ((uniqueDiffOn_Icc hT) s hs)
    rw [parabolicOperatorWithDrift_eq, heatOperatorWithDrift_zero_drift]
    change derivWithin (fun r => (2 / 3 : ℝ) * r - 1 + (Q.scalar r y)⁻¹) (Icc 0 t) s -
      laplacian (G.connection s) (G.metric s)
        (fun z => ((2 / 3 : ℝ) * s - 1) + (Q.scalar s z)⁻¹) y ≤ 0
    change derivWithin (fun r => (2 / 3 : ℝ) * r - 1 + (Q.scalar r y)⁻¹) (Icc 0 t) s = _ at hdt
    rw [hdt, laplacian_add_const (G.connection s) (G.metric s) _ (Eventually.of_forall
      (fun _ => hrecspace.mdifferentiableAt (by simp)))
      (gradientFun_mdiffAt (G.metric s) hrecspace y)]
    change _ - laplacianAt G s (fun z => (Q.scalar s z)⁻¹) y ≤ 0
    linarith only [hrec]
  have hb := DifferentialGeometry.Analysis.nonpositive_of_heat_subsolution_and_cutoffs
    G t hT q 1 hcont htime hspace hinit hbound hheat hcut
  have hend := hb t (right_mem_Icc.mpr hT.le) x
  change (2 / 3 : ℝ) * t - 1 + (Q.scalar t x)⁻¹ ≤ 0 at hend
  have hden : 0 < 1 - (2 / 3 : ℝ) * t := by linarith
  have hr := inv_anti₀ (inv_pos.mpr (hpos t (right_mem_Icc.mpr hT.le) x))
    (show (Q.scalar t x)⁻¹ ≤ 1 - (2 / 3 : ℝ) * t by linarith)
  change (1 - (2 / 3 : ℝ) * t)⁻¹ ≤ Q.scalar t x
  simpa only [inv_inv] using hr
-- End of standard_scalar_floor

/-- From time three-quarters onward, the unit backward interval fits, with
one-half of a unit of room, using the actual standard scalar at the mark. -/
theorem standard_age_three_quarters (S : PartialStandardSolution) {t : ℝ}
    (ht : t ∈ S.domain) (hlate : 3 / 4 ≤ t) (ht1 : t < 1) (x : E3) :
    3 / 2 ≤ t * metricScalarAt (S.metric t) x := by
  have hden : 0 < 1 - (2 / 3 : ℝ) * t := by linarith
  have h := mul_le_mul_of_nonneg_left (standard_scalar_floor S t ht ht1 x)
    (show 0 ≤ t by linarith)
  calc
    3 / 2 ≤ t / (1 - (2 / 3 : ℝ) * t) := (le_div_iff₀ hden).mpr (by linarith)
    _ ≤ _ := by simpa only [div_eq_mul_inv] using h
-- End of standard_age_three_quarters

/-- Changing the cap scale and its physical birth time leaves its scalar
age invariant. A neck radius whose terminal curvature is below that age has
its full parabolic unit after birth. -/
theorem physical_neck_window (S : PartialStandardSolution) {t σ h r : ℝ}
    (ht : t ∈ S.domain) (hh : 0 < h) (x : E3)
    (hroom : r ^ 2 * metricScalarAt (S.metric t) x ≤ t * metricScalarAt (S.metric t) x) :
    let m := scaleMetric (h ^ 2) (sq_pos_of_pos hh) (S.metric t)
    let T := σ + h ^ 2 * t
    (T - σ) * metricScalarAt m x = t * metricScalarAt (S.metric t) x ∧
      σ ≤ T - (h * r) ^ 2 := by
  have hR : 0 < metricScalarAt (S.metric t) x := zero_lt_one.trans_le (S.one_le_scalar t ht x)
  have hr2 : r ^ 2 ≤ t := (mul_le_mul_iff_left₀ hR).mp hroom
  dsimp only
  rw [metricScalarAt_scaleMetric]
  constructor
  · field_simp [hh.ne']
    ring
  · nlinarith only [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hr2)]
-- End of physical_neck_window

private instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Actual cylinder curvature and the first physical time at which its
normalized backward unit lies entirely after the initial slice. -/
theorem cylinder_unit_history {t : ℝ} (ht : t < 1) (x : Metric.sphere (0 : E3) 1 × ℝ) :
    let Q := metricScalarAt (shrinkingCylinderMetric (E := E3) t) x
    Q = (1 - t)⁻¹ ∧ (0 ≤ t - Q⁻¹ ↔ 1 / 2 ≤ t) ∧
      (∀ τ : ℝ, Q * (2 * (1 - (t + τ / Q))) = 2 * (1 - τ)) := by
  simp only [shrinkingCylinderMetric_scalar ht, inv_inv]
  refine ⟨True.intro, ⟨fun h => by linarith, fun h => by linarith⟩, fun τ => ?_⟩
  field_simp [ne_of_gt (sub_pos.mpr ht)]
  ring
-- End of cylinder_unit_history

/-- The same four marks in Figure 12.4, evaluated on the scalar barrier and
on the actual cylinder at any marked point. -/
theorem four_clock_readings (x : Metric.sphere (0 : E3) 1 × ℝ) :
    let reads := fun (t : ℝ) => (t / (1 - (2 / 3 : ℝ) * t),
      t * metricScalarAt (shrinkingCylinderMetric (E := E3) t) x)
    reads (1 / 4) = (3 / 10, 1 / 3) ∧ reads (1 / 2) = (3 / 4, 1) ∧
    reads (3 / 5) = (1, 3 / 2) ∧ reads (3 / 4) = (3 / 2, 3) := by
  norm_num [shrinkingCylinderMetric_scalar]
-- End of four_clock_readings

end RicciFlow.StandardNeckHistory

end
