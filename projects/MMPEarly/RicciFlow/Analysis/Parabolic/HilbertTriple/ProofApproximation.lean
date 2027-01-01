/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HilbertTriple.ProofContinuous

/-! Simultaneous V and mass-dual derivative approximation by actual reflected Steklov averages. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Pro.HilbertTriple
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
/-- Reflection preserves equality in the original restricted measure. -/
theorem rightReflection_congr_ae {T : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[timeMeasure T] g) :
    rightReflection T f =ᵐ[volume] rightReflection T g := by
  have h := ae_imp_of_ae_restrict hfg
  have hr := (volume.measurePreserving_sub_left (2 * T)).quasiMeasurePreserving.ae h
  filter_upwards [h, hr] with t ht hrt
  by_cases hm : t ∈ Icc (0 : ℝ) (2 * T)
  · by_cases hc : t ≤ T
    · simp only [rightReflection, indicator_of_mem hm, ite_eq_left hc]
      exact ht ⟨hm.1, hc⟩
    · simp only [rightReflection, indicator_of_mem hm, ite_eq_right hc]
      exact hrt ⟨by linarith [hm.2], by linarith⟩
  · simp only [rightReflection, indicator_of_notMem hm]

/-- Native L2 restriction of the whole-line average of a genuine L2 extension. -/
def extensionAverageLp {T : ℝ} {f : ℝ → X} (hf : MemLp f 2 volume) (h : ℝ) :
    timeL2 X T :=
  LpToLpRestrictCLM ℝ X ℝ volume 2 (Icc (0 : ℝ) T) (Lp.steklovAverage h (hf.toLp f))

/-- This native L2 element represents the actual pointwise average. -/
theorem extensionAverageLp_coe [CompleteSpace X] {T : ℝ} {f : ℝ → X}
    (hf : MemLp f 2 volume) (h : ℝ) :
    extensionAverageLp (T := T) hf h =ᵐ[timeMeasure T] steklovAverage h f := by
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ (Icc (0 : ℝ) T)
      (Lp.steklovAverage h (hf.toLp f)),
    ae_restrict_of_ae (Lp.coeFn_steklovAverage h (hf.toLp f))] with t hr hs
  exact hr.trans (hs.trans (steklovAverage_congr_ae hf.coeFn_toLp h t))

/-- Approximation survives restriction to the original time interval, for any actual extension. -/
theorem extensionAverageLp_tendsto [CompleteSpace X] {T : ℝ} {f : ℝ → X}
    (hf : MemLp f 2 volume) (u : timeL2 X T) (hfu : f =ᵐ[timeMeasure T] u) :
    Tendsto (extensionAverageLp (T := T) hf) (𝓝[≠] 0) (𝓝 u) := by
  let F := hf.toLp f
  let R := LpToLpRestrictCLM ℝ X ℝ volume 2 (Icc (0 : ℝ) T)
  have heq : R F = u := by
    apply Lp.ext
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ (Icc (0 : ℝ) T) F,
      ae_restrict_of_ae hf.coeFn_toLp, hfu] with t hr hf' hu
    exact hr.trans (hf'.trans hu)
  have hlim := (R.continuous.tendsto F).comp (Lp.tendsto_steklovAverage F)
  rwa [heq] at hlim

/-- The chosen strictly positive meshes approach zero inside the punctured neighborhood. -/
theorem mesh_tendsto {T : ℝ} (hT : 0 < T) :
    Tendsto (mesh T) atTop (𝓝[≠] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall fun n => (mesh_pos hT n).ne'⟩
  convert (tendsto_const_div_atTop_nhds_zero_nat T).comp
    (tendsto_add_atTop_nat 2) using 1
  funext n
  simp only [mesh, Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]

variable (V W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

omit [CompleteSpace V] [CompleteSpace W] in
/-- The reflected mass is the zero extension of the actual reflected dual primitive. -/
theorem reflected_mass_primitive (ι : V →L[ℝ] W) (T : ℝ) (hT : 0 < T)
    (u : timeL2 V T) (w : timeH1 (V →L[ℝ] ℝ) T) (hw : Compatible V W ι T u w) :
    (fun t => massOnV V W ι (rightReflection T u t)) =ᵐ[volume]
      (Icc (0 : ℝ) (2 * T)).indicator (reflectedDualH1 V T hT.le w).toFun := by
  have hr := rightReflection_congr_ae hw
  filter_upwards [hr] with t ht
  rw [reflection_commutes] at ht
  refine ht.trans ?_
  by_cases hm : t ∈ Icc (0 : ℝ) (2 * T)
  · simp only [rightReflection, indicator_of_mem hm]
    by_cases hc : t ≤ T
    · rw [ite_eq_left hc, reflectedDualH1_toFun_before V T hT.le w ⟨hm.1, hc⟩]
    · rw [ite_eq_right hc, reflectedDualH1_toFun_after V T hT.le w
        ⟨(not_le.mp hc).le, hm.2⟩]
  · simp only [rightReflection, indicator_of_notMem hm]

omit [CompleteSpace V] [CompleteSpace W] in
/-- The derivative of the averaged V curve is simultaneously the average of w'.
The signed reflected primitive supplies the derivative identity across the terminal time. -/
theorem averaged_mass_derivative (ι : V →L[ℝ] W) (T : ℝ) (hT : 0 < T)
    (u : timeL2 V T) (w : timeH1 (V →L[ℝ] ℝ) T) (hw : Compatible V W ι T u w)
    (h : ℝ) (hh : 0 < h) (hhT : h < T) (v : timeH1 V T)
    (hvd : v.deriv =ᵐ[timeMeasure T] fun t => h⁻¹ •
      (rightReflection T u (t + h) - rightReflection T u t)) :
    (fun t => massOnV V W ι (v.deriv t)) =ᵐ[timeMeasure T]
      reflectedDerivativeAverage T h w.deriv := by
  let wr := reflectedDualH1 V T hT.le w
  have hm := reflected_mass_primitive V W ι T hT u w hw
  have hms := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hm
  filter_upwards [hvd, ae_restrict_of_ae hm, ae_restrict_of_ae hms,
    ae_restrict_mem measurableSet_Icc] with t hd hm0 hmh ht
  have ht2 : t ∈ Icc (0 : ℝ) (2 * T) := ⟨ht.1, by linarith [ht.2]⟩
  have hth : t + h ∈ Icc (0 : ℝ) (2 * T) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hd, map_smul, map_sub, hm0, hmh, indicator_of_mem ht2, indicator_of_mem hth]
  change h⁻¹ • (wr.toFun (t + h) - wr.toFun t) =
    h⁻¹ • ∫ s in t..t + h, signedRightReflection T w.deriv s
  rw [wr.toFun_sub_toFun ht2 hth]
  congr 1
  exact integral_congr_time_ae (reflectedDualH1_deriv V T hT.le w) ht2 hth

omit [CompleteSpace W] in
/-- The full simultaneous approximation producer, with its literal positive mesh. -/
theorem approximation_producer : ApproximationContract V W := by
  classical
  intro ι T hT u w hw
  choose v hv hvd using fun h : ℝ => reflected_average_native T hT.le h u
  let vn : ℕ → timeH1 V T := fun n => v (mesh T n)
  have hd (n : ℕ) := averaged_mass_derivative V W ι T hT u w hw (mesh T n)
    (mesh_pos hT n) (mesh_lt hT n) (vn n) (hvd (mesh T n))
  have hvl := (reflected_average_L2_convergence T hT.le u v hv).comp (mesh_tendsto hT)
  have hext := signedRightReflection_memLp hT.le w.deriv
  have hrestrict : signedRightReflection T w.deriv =ᵐ[timeMeasure T] w.deriv := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact signedRightReflection_on w.deriv ht
  have hgl := (extensionAverageLp_tendsto hext w.deriv hrestrict).comp (mesh_tendsto hT)
  have heq (n : ℕ) :
      (massOnV V W ι).compLpL 2 (timeMeasure T) (vn n).deriv =
        extensionAverageLp (T := T) hext (mesh T n) := by
    apply Lp.ext
    exact ((massOnV V W ι).coeFn_compLpL (vn n).deriv).trans
      ((hd n).trans (extensionAverageLp_coe hext (mesh T n)).symm)
  refine ⟨vn, fun n t ht => hv (mesh T n) t ht, hd, hvl, ?_⟩
  exact hgl.congr' (Eventually.of_forall fun n => (heq n).symm)

/-- All eight analytic producers are actual proof dependencies, with no supplied frontier. -/
theorem analytic_frontier_producer : AnalyticFrontier V W :=
  ⟨reflection_producer V, approximation_producer V W,
    uniform_estimate_producer V W, difference_estimate_producer V W,
    product_limit_producer V, interval_limit_producer,
    continuous_limit_producer V W, energy_limit_producer V W⟩

/-- The original and stronger native trace, exact energy and uniqueness family. -/
theorem full_trace_producer : FullTraceFamily V W :=
  full_of_native V W (native_of_internal_producers V W
    (approximation_producer V W) (continuous_limit_producer V W) (energy_limit_producer V W))

end Pro.HilbertTriple
