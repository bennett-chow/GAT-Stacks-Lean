/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundTangentDistanceScale
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.TangentWindowTriangle
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AncientBlowdownCompactness
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.TangentScaleUniqueness

/-! # From isolation on one measured time window to rigidity at all blowdown scales

The compactness input retains the original pole and operates on arbitrary sequences
of scales. Parabolic self-similarity of the reference supplies the dyadic comparison.
-/
noncomputable section
open Set Filter Function MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped NNReal ENNReal Topology
namespace BryantBlueprint.SphericalEnd
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (x : F.Slice t)
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))

private def dilation (r : ℝ) : ℝ≥0 := if 0 < r then r.toNNReal else 1
private instance (r : ℝ) : NeZero (dilation r) := by
  by_cases hr : 0 < r
  · rw [dilation,ite_eq_left hr]
    exact ⟨(Real.toNNReal_pos.mpr hr).ne'⟩
  · rw [dilation,ite_eq_right hr]
    infer_instance

private theorem coe_dilation {r : ℝ} (hr : 0 < r) : (dilation r : ℝ) = r := by
  rw [dilation,ite_eq_left hr,Real.coe_toNNReal _ hr.le]

private theorem dilation_coe (c : ℝ≥0) [NeZero c] : dilation c = c :=
  NNReal.eq (coe_dilation (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne c))))

private def windowError (T r : ℝ) := F.tangentDistance t x Q (dilation r) T

private theorem windowError_coe (c : ℝ≥0) [NeZero c] (T : ℝ) :
    windowError F t x Q T c = F.tangentDistance t x Q c T := by
  unfold windowError
  congr 1
  exact dilation_coe c

private theorem windowError_dyadic (hI : Iic (t : ℝ) ⊆ I) (hQ : IsRoundShrinkingCylinder Q)
    {T r s : ℝ} (hT : 0 < T) (hr : 0 < r) (hs : s ∈ Icc (r / 2) r) :
    windowError F t x Q T s ≤ windowError F t x Q (4*T) r := by
  let a := dilation (s/r)
  have hs' : 0 < s := lt_of_lt_of_le (half_pos hr) hs.1
  have ha : (a : ℝ) = s/r := coe_dilation (div_pos hs' hr)
  have heq : a * dilation r = dilation s := by
    apply NNReal.eq
    rw [NNReal.coe_mul,ha,coe_dilation hr,coe_dilation hs',div_mul_cancel₀ _ hr.ne']
  have ha₁ : a ≤ 1 := by
    change (a:ℝ) ≤ 1
    rw [ha]
    exact (div_le_one hr).mpr hs.2
  have ha₂ : (1/2:ℝ) ≤ a := by
    rw [ha,le_div_iff₀ hr]
    linarith [hs.1]
  have hdepth : T/(a:ℝ)^2 ≤ 4*T := by
    apply (div_le_iff₀ (sq_pos_of_pos (ha₂.trans_lt' (by norm_num)))).mpr
    have hsquare := sq_nonneg ((a:ℝ)-1/2)
    nlinarith [mul_nonneg hT.le (sub_nonneg.mpr ha₂), mul_nonneg hT.le hsquare]
  unfold windowError
  calc
    _ = F.tangentDistance t x Q (a * dilation r) T := by congr 1; exact heq.symm
    _ = _ := tangentDistance_round_mul F t x hI hQ (dilation r) a T
    _ ≤ _ := ?_
  exact (mul_le_of_le_one_left' (by exact_mod_cast ha₁)).trans
    (tangentDistance_mono_depth F t x hI Q (dilation r) hdepth)

private theorem tendsto_positive_scales (c : ℕ → ℝ≥0) [∀ i, NeZero (c i)]
    (hc : Tendsto (fun i => (c i : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => (c i : ℝ)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨hc,.of_forall fun i =>
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne (c i)))⟩

/-- A measured round tangent which is isolated on one finite window among
the actual tangents at its pole is the unique measured blowdown there. -/
theorem tangentAtInfinity_isometric_of_finiteWindow_isolation
    (hI : Iic (t : ℝ) ⊆ I) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (hQ : IsRoundShrinkingCylinder Q) (htan : F.IsTangentFlowAtInfinity t x Q)
    {T : ℝ} (hT : 0 < T) {ε : ℝ≥0∞} (hε : 0 < ε)
    (hiso : ∀ V, F.IsTangentFlowAtInfinity t x V → modelWindowDistance V Q T ≤ ε →
      Nonempty (V.AEIsometry Q)) :
    ∀ V, F.IsTangentFlowAtInfinity t x V → Nonempty (V.AEIsometry Q) := by
  classical
  obtain ⟨c,hc,hc₀,hcQ⟩ := htan
  let := hc
  have seed : ∃ᶠ r in 𝓝[>] (0 : ℝ), windowError F t x Q T r < ε := by
    apply (tendsto_positive_scales c hc₀).frequently
    apply Eventually.frequently
    simpa only [windowError_coe] using (hcQ.2.1 T hT).eventually_lt_const hε
  have near (S : ℝ) (hS : 0 < S) : Tendsto (windowError F t x Q S)
      (𝓝[>] (0 : ℝ) ⊓ 𝓟 {r | windowError F t x Q T r < ε}) (𝓝 0) := by
    apply tendsto_of_subseq_tendsto
    intro y hy
    have hypos := tendsto_inf.mp hy |>.1
    have hyp : ∀ᶠ i in atTop, 0 < y i := hypos.eventually self_mem_nhdsWithin
    have hy₀ : Tendsto (fun i => (dilation (y i) : ℝ)) atTop (𝓝 0) :=
      (tendsto_nhdsWithin_iff.mp hypos).1.congr' (hyp.mono fun _ hi => (coe_dilation hi).symm)
    let l := fun i => dilation (y i)
    obtain ⟨σ,hσ,V,_,_,hv⟩ := exists_concentrated_tangent_subsequence F t hI hH x l
    have hvTan : F.IsTangentFlowAtInfinity t x V := ⟨l ∘ σ,
      fun i => inferInstanceAs (NeZero (dilation (y (σ i)))),
      hy₀.comp hσ.tendsto_atTop,hv⟩
    have hgood := hσ.tendsto_atTop.eventually ((tendsto_principal.mp (tendsto_inf.mp hy).2))
    have hbound : modelWindowDistance V Q T ≤ ε := by
      have ha := (hv.2.1 T hT).add (tendsto_const_nhds (x := ε))
      rw [zero_add] at ha
      apply le_of_tendsto_of_tendsto tendsto_const_nhds ha
      filter_upwards [hgood] with i hi
      exact (modelWindowDistance_le_via_blowdown F t x hI V Q (l (σ i)) T).trans
        (add_le_add_right (show F.tangentDistance t x Q (l (σ i)) T ≤ ε from hi.le) _)
    obtain ⟨e⟩ := hiso V hvTan hbound
    refine ⟨σ,(hv.2.1 S hS).congr fun i => ?_⟩
    exact tangentDistance_eq_of_measured_isometry F t x V Q (l (σ i)) e S
  have hall := tendsto_all_windows_of_scale_isolation (windowError F t x Q) hT hε seed near
    (fun _ hr _ hs => windowError_dyadic F t x Q hI hQ hT hr hs)
  rintro V ⟨l,hl,hl₀,hlV⟩
  let := hl
  apply hlV.nonempty_aeIsometry_same_scales _ hI
  refine ⟨hcQ.1,fun S hS => ?_,hlV.2.2⟩
  simpa only [comp_def,windowError_coe] using
    (hall S hS).comp (tendsto_positive_scales l hl₀)

end BryantBlueprint.SphericalEnd
