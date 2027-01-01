import Continuation.DiracRadialIntegral.RadialSmoothness

/-! Spatial differentiation of the original weighted radial integral. -/
noncomputable section
open Set Filter
open scoped Topology
namespace MeasureTheory
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
private local instance : IsFiniteMeasure (volume : Measure (Icc (0 : ℝ) 1)) where
  measure_univ_lt_top := by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top

private theorem radialIntegral_eq_integral_subtype
    {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (f : E → F) (x : E) :
    radialIntegral k f x = ∫ s : Icc (0 : ℝ) 1, (s : ℝ) ^ k • f ((s : ℝ) • x) := by
  rw [integral_subtype measurableSet_Icc (fun s : ℝ => s ^ k • f (s • x)),
    integral_Icc_eq_integral_Ioc]
  exact intervalIntegral.integral_of_le zero_le_one

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A spatial derivative of the actual radial integral adds one radial weight. -/
theorem hasFDerivAt_radialIntegral (k : ℕ) {f : E → F} {U : Set E}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hf : ContDiffOn ℝ 1 f U)
    {x : E} (hx : x ∈ U) :
    HasFDerivAt (radialIntegral k f) (radialIntegral (k + 1) (fderiv ℝ f) x) x := by
  let A : E × ℝ → E := fun p => p.2 • p.1
  let Ω := A ⁻¹' U
  have hA : ContDiff ℝ 1 A := by fun_prop
  have hΩ : IsOpen Ω := hU.preimage hA.continuous
  have hF : ContDiffOn ℝ 1 (fun p : E × ℝ => f (p.2 • p.1)) Ω :=
    hf.comp hA.contDiffOn (fun _ hp => hp)
  have hpow : Integrable (fun r : Icc (0 : ℝ) 1 => (r : ℝ) ^ k) volume :=
    (continuous_subtype_val.pow k).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hpow continuous_subtype_val
    hΩ hF (fun r => hstar.smul_mem hx r.property.1 r.property.2)
  have hd (r : Icc (0 : ℝ) 1) :
      fderiv ℝ (fun y : E => f ((r : ℝ) • y)) x =
        (r : ℝ) • fderiv ℝ f ((r : ℝ) • x) := by
    have hfx := (hf.contDiffAt
      (hU.mem_nhds (hstar.smul_mem hx r.property.1 r.property.2))).differentiableAt one_ne_zero
    calc
      _ = (fderiv ℝ f ((r : ℝ) • x)).comp
          ((r : ℝ) • ContinuousLinearMap.id ℝ E) :=
        (hfx.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul (r : ℝ))).fderiv
      _ = _ := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
          ContinuousLinearMap.id_apply, map_smul]
  have ht : (∫ r : Icc (0 : ℝ) 1,
      (r : ℝ) ^ k • fderiv ℝ (fun y : E => f ((r : ℝ) • y)) x) =
      radialIntegral (k + 1) (fderiv ℝ f) x := by
    rw [radialIntegral_eq_integral_subtype]
    apply integral_congr_ae
    exact ae_of_all _ fun r => by
      dsimp only
      rw [hd, smul_smul, pow_succ]
  rw [ht] at h
  simpa only [← radialIntegral_eq_integral_subtype] using h

/-- The Frechet derivative of radial integration on an open star-convex domain. -/
theorem fderiv_radialIntegral (k : ℕ) {f : E → F} {U : Set E}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hf : ContDiffOn ℝ 1 f U)
    {x : E} (hx : x ∈ U) :
    fderiv ℝ (radialIntegral k f) x = radialIntegral (k + 1) (fderiv ℝ f) x :=
  (hasFDerivAt_radialIntegral k hU hstar hf hx).fderiv

end MeasureTheory
