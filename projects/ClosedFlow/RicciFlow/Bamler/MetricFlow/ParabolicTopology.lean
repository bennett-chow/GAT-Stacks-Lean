/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.NaturalTopology
/-! # Parabolic neighborhoods in the natural topology
The strict time interior is open. Positive-radius parabolic balls are neighborhoods,
and form local neighborhood bases at left-accumulation times (journal 3.34(d)).
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- A strict-future region whose backward kernels lie in a fixed primal transport ball. -/
noncomputable def pastKernelBall (F : MetricFlow.{u} I) (s : I)
    (μ : ProbabilityMeasure (F.Slice s)) (A : ℝ≥0) : Set F.SpaceTime :=
  {x | ∃ h : s < x.time,
    wassersteinOnePrimal μ (F.kernelProbability s x.time h.le x.point) < (A : ℝ≥0∞)}

/-- Backward-kernel transport balls are open on the strict future of their base time. -/
theorem isOpen_pastKernelBall (F : MetricFlow.{u} I) (s : I)
    (μ : ProbabilityMeasure (F.Slice s)) (A : ℝ≥0) :
    IsOpen (F.pastKernelBall s μ A) := by
  intro x hx
  obtain ⟨hst, hcost⟩ := hx
  let c := (wassersteinOnePrimal μ (F.kernelProbability s x.time hst.le x.point)).toNNReal
  have hc : (c : ℝ≥0∞) =
      wassersteinOnePrimal μ (F.kernelProbability s x.time hst.le x.point) :=
    ENNReal.coe_toNNReal (ne_top_of_lt (hcost.trans ENNReal.coe_lt_top))
  have hcA : c < A := by exact_mod_cast (hc.trans_lt hcost)
  let δ : ℝ≥0 := (A - c) / 2
  have hδ : 0 < δ := div_pos (tsub_pos_iff_lt.mpr hcA) (by norm_num)
  have hmargin : c + δ < A := by
    have heq : c + (A - c) = A := add_tsub_cancel_of_le hcA.le
    dsimp [δ]
    nlinarith
  let ρ : ℝ≥0 := ⟨Real.sqrt (((x.time : ℝ) - s) / 2), Real.sqrt_nonneg _⟩
  have hρ : 0 < ρ := by
    have : (s : ℝ) < x.time := hst
    change 0 < Real.sqrt (((x.time : ℝ) - s) / 2)
    positivity
  have hρsq : (ρ : ℝ) ^ 2 = ((x.time : ℝ) - s) / 2 := by
    change Real.sqrt (((x.time : ℝ) - s) / 2) ^ 2 = ((x.time : ℝ) - s) / 2
    exact Real.sq_sqrt (by have : (s : ℝ) < x.time := hst; positivity)
  refine ⟨min δ ρ, lt_min hδ hρ, ?_⟩
  intro r hr hle hb y hy
  obtain ⟨hyl, _, hycost⟩ := hy
  have hsq : (r : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 2 :=
    pow_le_pow_left₀ r.coe_nonneg (by exact_mod_cast hle.trans (min_le_right _ _)) 2
  let b : I := ⟨(x.time : ℝ) - (r ^ 2 : ℝ≥0), hb⟩
  have hsb : s < b := by
    change (s : ℝ) < (x.time : ℝ) - (r ^ 2 : ℝ≥0)
    simp only [NNReal.coe_pow]
    have : (s : ℝ) < x.time := hst
    linarith
  have hby : b ≤ y.time := hyl
  have hbx : b ≤ x.time := sub_le_self _ (NNReal.coe_nonneg _)
  refine ⟨hsb.trans_le hby, ?_⟩
  have hcon := F.wassersteinOnePrimal_kernel_mono_of_terminal_times s b x.time y.time
    hsb.le hbx hby x.point y.point
  have hxy : wassersteinOnePrimal (F.kernelProbability s x.time hst.le x.point)
      (F.kernelProbability s y.time (hsb.trans_le hby).le y.point) ≤ (r : ℝ≥0∞) :=
    hcon.trans hycost.le
  have hsum : c + r < A := (add_le_add le_rfl (hle.trans (min_le_left _ _))).trans_lt hmargin
  calc
    wassersteinOnePrimal μ (F.kernelProbability s y.time (hsb.trans_le hby).le y.point)
      ≤ wassersteinOnePrimal μ (F.kernelProbability s x.time hst.le x.point) +
        wassersteinOnePrimal (F.kernelProbability s x.time hst.le x.point)
          (F.kernelProbability s y.time (hsb.trans_le hby).le y.point) :=
      wassersteinOnePrimal_triangle _ _ _
    _ ≤ (c : ℝ≥0∞) + r := by rw [hc]; exact add_le_add le_rfl hxy
    _ < (A : ℝ≥0∞) := by exact_mod_cast hsum

/-- Intersecting a parabolic ball with its strict time interval gives an open set. -/
theorem isOpen_parabolicBall_timeInterior (F : MetricFlow.{u} I) (x : F.SpaceTime)
    (r : ℝ≥0) (hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I) :
    IsOpen (F.parabolicBall x r hb ∩
      (fun y : F.SpaceTime => (y.time : ℝ)) ⁻¹'
        Ioo ((x.time : ℝ) - (r ^ 2 : ℝ≥0)) ((x.time : ℝ) + (r ^ 2 : ℝ≥0))) := by
  let s : I := ⟨(x.time : ℝ) - (r ^ 2 : ℝ≥0), hb⟩
  have hs : s ≤ x.time := sub_le_self _ (NNReal.coe_nonneg _)
  have heq : F.parabolicBall x r hb ∩
      (fun y : F.SpaceTime => (y.time : ℝ)) ⁻¹'
        Ioo ((x.time : ℝ) - (r ^ 2 : ℝ≥0)) ((x.time : ℝ) + (r ^ 2 : ℝ≥0)) =
    F.pastKernelBall s (F.kernelProbability s x.time hs x.point) r ∩
      (fun y : F.SpaceTime => (y.time : ℝ)) ⁻¹'
        Ioo ((x.time : ℝ) - (r ^ 2 : ℝ≥0)) ((x.time : ℝ) + (r ^ 2 : ℝ≥0)) := by
    ext y
    constructor
    · rintro ⟨⟨_, _, hc⟩, hl, hu⟩
      exact ⟨⟨hl, hc⟩, hl, hu⟩
    · rintro ⟨⟨hl, hc⟩, hl', hu⟩
      exact ⟨⟨hl.le, hu.le, hc⟩, hl', hu⟩
  rw [heq]
  exact (F.isOpen_pastKernelBall s _ r).inter
    (isOpen_Ioo.preimage F.continuous_time)

/-- Every defined positive-radius parabolic ball is a neighborhood of its center. -/
theorem parabolicBall_mem_nhds (F : MetricFlow.{u} I) (x : F.SpaceTime)
    (r : ℝ≥0) (hr : 0 < r) (hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I) :
    F.parabolicBall x r hb ∈ 𝓝 x := by
  refine mem_nhds_iff.mpr ⟨_, inter_subset_left, F.isOpen_parabolicBall_timeInterior x r hb, ?_⟩
  refine ⟨F.mem_parabolicNeighborhood_self x r (r ^ 2) (r ^ 2) hr hb, ?_⟩
  change (x.time : ℝ) - (r ^ 2 : ℝ≥0) < x.time ∧
    (x.time : ℝ) < (x.time : ℝ) + (r ^ 2 : ℝ≥0)
  have hpos : (0 : ℝ) < (r ^ 2 : ℝ≥0) := by exact_mod_cast pow_pos hr 2
  constructor <;> linarith

/-- At left-accumulation times the defined parabolic balls give a neighborhood basis. -/
theorem mem_nhds_iff_exists_parabolicBall (F : MetricFlow.{u} I) (x : F.SpaceTime)
    (ht : IsLeftAccumulationTime I x.time) (U : Set F.SpaceTime) :
    U ∈ 𝓝 x ↔ ∃ r : ℝ≥0, ∃ _ : 0 < r,
      ∃ hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I, F.parabolicBall x r hb ⊆ U := by
  constructor
  · intro hU
    obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
    obtain ⟨r, hr, hVr⟩ := (F.isOpen_natural_iff V).mp hV x hxV
    obtain ⟨r', hr', hle, hb⟩ := F.exists_parabolicRadius_le x ht r hr
    exact ⟨r', hr', hb, (hVr r' hr' hle hb).trans hVU⟩
  · rintro ⟨r, hr, hb, hsub⟩
    exact mem_of_superset (F.parabolicBall_mem_nhds x r hr hb) hsub

end Bamler.MetricFlow
