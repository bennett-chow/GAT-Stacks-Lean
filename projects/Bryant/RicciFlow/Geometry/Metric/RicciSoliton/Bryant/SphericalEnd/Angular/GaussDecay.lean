/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.GaussShape
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.AngularSlotBound

/-! # Decay of the extrinsic Gauss term of the normalized levels -/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
local notation "S" => sphere (0 : V) 1
local notation "L∞" => comap (norm : V → ℝ) atTop
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

theorem level_sequence_tendsto_chart {s : ℕ → Ioi C.start}
    (hr : Tendsto (fun n => (s n : ℝ)) atTop atTop) (q : S) :
    Tendsto (fun n => (s n : ℝ) • (q : V)) atTop L∞ := by
  apply tendsto_comap_iff.mpr
  simpa only [Function.comp_def, norm_smul, norm_eq_of_mem_sphere,
    Real.norm_eq_abs, abs_of_pos (C.start_pos.trans (s _).prop), mul_one] using hr

/-- The tangential Hessian in fixed source slots stays bounded, since the
unscaled squared length of each fixed slot is asymptotic to a constant times `s`. -/
theorem level_hessian_bounded [T3Space M] (hs : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates) (s : ℕ → Ioi C.start)
    (hr : Tendsto (fun n => (s n : ℝ)) atTop atTop) (L : SmoothRiemannianMetric (𝓡 3) S)
    (hL : MetricCPConvergenceOn univ 2 (fun n => C.normalizedLevelMetric (s n)) L L)
    (q : S) (X Y : TangentSpace (𝓡 3) q) :
    ∃ B ≥ 0, ∀ᶠ n in atTop,
      let F := C.levelSphereMap (s n)
      let D := mfderiv (𝓡 3) I₄ F q
      |abstractHessian g f (F q) (D X) (D Y)| ≤ B := by
  obtain ⟨A,hA,hRc⟩ := hc.ricci_decay C
  let b (U : TangentSpace (𝓡 3) q) := √(L.inner q U U) + 1
  have hb (U : TangentSpace (𝓡 3) q) : 0 ≤ b U := by dsimp only [b]; positivity
  have hbnd (U : TangentSpace (𝓡 3) q) : ∀ᶠ n in atTop,
      √((C.normalizedLevelMetric (s n)).inner q U U) ≤ b U :=
    ((hL.tendsto_inner isCompact_univ (mem_univ q) U U).sqrt.eventually
      (gt_mem_nhds (show √(L.inner q U U) < b U from lt_add_one _))).mono (fun _ => le_of_lt)
  refine ⟨4 * √A * (b X * b Y), by positivity [hb X,hb Y], ?_⟩
  filter_upwards [(C.level_sequence_tendsto_chart hr q).eventually hRc, hbnd X, hbnd Y]
    with n hn hX hY
  let r : ℝ := s n
  let p := C.levelSphereMap r q
  let D := mfderiv (𝓡 3) I₄ (C.levelSphereMap r) q
  let K := √(normSq0S g p 2 (metricRicciAt g p))
  have hpos : 0 < r := C.start_pos.trans (s n).prop
  have hnorm : ‖r • (q : V)‖ = r := by simp [norm_smul, norm_eq_of_mem_sphere, abs_of_pos hpos]
  change normSq0S g p 2 (metricRicciAt g p) ≤ A / ‖r • (q : V)‖ ^ 2 at hn
  rw [hnorm] at hn
  have hK : r * K ≤ √A := by
    apply (Real.le_sqrt (mul_nonneg hpos.le (Real.sqrt_nonneg _)) hA).mpr
    rw [mul_pow, show K ^ 2 = _ from Real.sq_sqrt (normSq0S_nonneg ..), mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos hpos)).mp hn
  have hslot (U : TangentSpace (𝓡 3) q) :
      √(g.inner p (D U) (D U)) =
        √(4 * r) * √((C.normalizedLevelMetric r).inner q U U) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 4 * r)]
    congr 1
    exact (C.inducedLevelMetric_inner (s n) q U U).symm.trans
      (scaleMetric_inner ..)
  obtain ⟨e,he⟩ := exists_orthonormal_basis g p
  have hrc : |ricciTensor g p (D X) (D Y)| ≤
      K * (√(g.inner p (D X) (D X)) * √(g.inner p (D Y) (D Y))) := by
    rw [← metricRicciAt_apply_eq_ricciTensor]
    simpa [K, vec2, Fin.prod_univ_two] using abs_apply_le_sqrt_normSq0S g p 2 e he
      (metricRicciAt g p) (vec2 (I := I₄) (D X) (D Y))
  change |abstractHessian g f p (D X) (D Y)| ≤ _
  rw [← hessFun_eq_abstract g f.contMDiff, BryantComparison.Local.hessian_eq_ricci hs]
  refine hrc.trans ?_
  have halg (a b : ℝ) : K * (√(4*r) * a * (√(4*r) * b)) = 4 * (r*K) * (a*b) := by
    calc
      _ = (√(4*r))^2 * K * (a*b) := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity : 0 ≤ 4*r)]; ring
  rw [hslot, hslot, halg]
  gcongr

/-- Under the ambient scaled curvature bound and scalar decay, the second
fundamental form makes a vanishing contribution to the normalized Gauss equation. -/
theorem tendsto_levelShapeCurvature_zero [T3Space M]
    (hs : PositiveSolitonChart g f) (hc : C.ScaledCurvatureEstimates)
    (hR : Tendsto C.chartScalar L∞ (𝓝 0)) (s : ℕ → Ioi C.start)
    (hr : Tendsto (fun n => (s n : ℝ)) atTop atTop)
    (L : SmoothRiemannianMetric (𝓡 3) S)
    (hL : MetricCPConvergenceOn univ 2 (fun n => C.normalizedLevelMetric (s n)) L L)
    (q : S) (X Y : TangentSpace (𝓡 3) q) :
    Tendsto (fun n => C.levelShapeCurvature (s n) q X Y Y X) atTop (𝓝 0) := by
  let p (n : ℕ) := C.levelSphereMap (s n) q
  let G (n : ℕ) := gradFun g f (p n)
  let speed (n : ℕ) := g.inner (p n) (G n) (G n)
  let H (U W : TangentSpace (𝓡 3) q) (n : ℕ) :=
    let D := mfderiv (𝓡 3) I₄ (C.levelSphereMap (s n)) q
    abstractHessian g f (p n) (D U) (D W)
  have hspeed : Tendsto speed atTop (𝓝 1) := by
    have hlim := hR.comp (C.level_sequence_tendsto_chart hr q)
    have heq : speed = fun n => 1 - C.chartScalar ((s n : ℝ) • (q : V)) := by
      funext n
      change g.inner (p n) (G n) (G n) = 1 - metricScalarAt g (p n)
      linarith only [hs.hamilton (p n)]
    rw [heq]
    simpa only [Function.comp_apply, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  have hspeedpos := hspeed.eventually (lt_mem_nhds zero_lt_one)
  have heq : (fun n => C.levelShapeCurvature (s n) q X Y Y X) =ᶠ[atTop]
      (fun n => ((4 * (s n : ℝ))⁻¹ / speed n) * (H X X n * H Y Y n - H X Y n * H Y X n)) := by
    filter_upwards [hspeedpos] with n hn
    have hg : 0 < g.inner (p n) (G n) (G n) := hn
    have hB (U W : TangentSpace (𝓡 3) q) : C.levelSecondFundamental (s n) q U W =
        (-(H U W n) / speed n) • G n := C.levelSecondFundamental_eq (s n) q U W hg
    unfold levelShapeCurvature
    dsimp only
    simp only [hB, map_smul, smul_apply, smul_eq_mul]
    change (4 * (s n : ℝ))⁻¹ * (-H Y Y n / speed n * (-H X X n / speed n * speed n) -
      -H Y X n / speed n * (-H X Y n / speed n * speed n)) = _
    field_simp [(show speed n ≠ 0 from hn.ne')]
  apply Tendsto.congr' heq.symm
  have hfactor : Tendsto (fun n => (4 * (s n : ℝ))⁻¹ / speed n) atTop (𝓝 0) := by
    have hi : Tendsto (fun n => (4 * (s n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hr.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
    have hd : Tendsto (fun n => (4 * (s n : ℝ))⁻¹ / speed n) atTop (𝓝 (0 / 1)) :=
      hi.div hspeed one_ne_zero
    simpa only [zero_div] using hd
  obtain ⟨A,hA,hAA⟩ := C.level_hessian_bounded hs hc s hr L hL q X X
  obtain ⟨B,hB,hBB⟩ := C.level_hessian_bounded hs hc s hr L hL q Y Y
  obtain ⟨D,hD,hDD⟩ := C.level_hessian_bounded hs hc s hr L hL q X Y
  obtain ⟨E,hE,hEE⟩ := C.level_hessian_bounded hs hc s hr L hL q Y X
  apply NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded hfactor
  refine ⟨A*B + D*E, eventually_map.mpr ?_⟩
  filter_upwards [hAA,hBB,hDD,hEE] with n ha hb hd he
  change |H X X n * H Y Y n - H X Y n * H Y X n| ≤ _
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul ha hb (abs_nonneg _) hA) (mul_le_mul hd he (abs_nonneg _) hD)

end BryantBlueprint.NormalEndChart
