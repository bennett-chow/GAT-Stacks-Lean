/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelComparison
import Mathlib.Tactic.Linarith
/-! # Bamler's parabolic neighborhoods
Space-time uses an explicit carrier, ready for its natural topology.
Neighborhood membership uses actual backward kernels and primal transport.
Every base time required to exist is explicit; no intermediate time is assumed.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set
open scoped ENNReal NNReal
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- A point in a metric flow, with its time and position in that actual slice. -/
structure SpaceTime (F : MetricFlow.{u} I) where
  /-- The time of the point. -/
  time : I
  /-- The position in its time slice. -/
  point : F.Slice time
/-- The P-star neighborhood, with nonnegative radii and an explicit common base time. -/
noncomputable def parabolicNeighborhood (F : MetricFlow.{u} I) (x : SpaceTime F)
    (A Tminus Tplus : ℝ≥0) (hbase : (x.time : ℝ) - Tminus ∈ I) : Set (SpaceTime F) :=
  {y | ∃ hy : (⟨(x.time : ℝ) - Tminus,hbase⟩ : I) ≤ y.time,
    (y.time : ℝ) ≤ (x.time : ℝ) + Tplus ∧
    wassersteinOnePrimal
      (F.kernelProbability ⟨(x.time : ℝ) - Tminus,hbase⟩ x.time
        (show (x.time : ℝ) - Tminus ≤ x.time from sub_le_self _ Tminus.coe_nonneg) x.point)
      (F.kernelProbability ⟨(x.time : ℝ) - Tminus,hbase⟩ y.time hy y.point) < (A : ℝ≥0∞)}
/-- Increasing the spatial radius and both time radii enlarges the parabolic neighborhood. -/
theorem parabolicNeighborhood_mono (F : MetricFlow.{u} I) (x : SpaceTime F)
    {A₁ A₂ Tm₁ Tm₂ Tp₁ Tp₂ : ℝ≥0}
    (hA : A₁ ≤ A₂) (hm : Tm₁ ≤ Tm₂) (hp : Tp₁ ≤ Tp₂)
    (hbase₁ : (x.time : ℝ) - Tm₁ ∈ I) (hbase₂ : (x.time : ℝ) - Tm₂ ∈ I) :
    parabolicNeighborhood F x A₁ Tm₁ Tp₁ hbase₁ ⊆ parabolicNeighborhood F x A₂ Tm₂ Tp₂ hbase₂ := by
  rintro y ⟨hy,hupper,hcost⟩
  let s₁ : I := ⟨(x.time : ℝ) - Tm₁,hbase₁⟩
  let s₂ : I := ⟨(x.time : ℝ) - Tm₂,hbase₂⟩
  have h21 : s₂ ≤ s₁ := by
    change (x.time : ℝ) - Tm₂ ≤ (x.time : ℝ) - Tm₁
    exact sub_le_sub_left (by exact_mod_cast hm) _
  refine ⟨h21.trans hy,?_,?_⟩
  · have hp' : (Tp₁ : ℝ) ≤ Tp₂ := by exact_mod_cast hp
    linarith
  · exact ((F.wassersteinOnePrimal_kernel_mono_of_terminal_times s₂ s₁ x.time y.time h21
      (show s₁ ≤ x.time from sub_le_self _ Tm₁.coe_nonneg) hy x.point y.point).trans_lt
      hcost).trans_le (by exact_mod_cast hA)
/-- A zero spatial radius gives the empty parabolic neighborhood. -/
theorem parabolicNeighborhood_zero (F : MetricFlow.{u} I) (x : SpaceTime F)
    (Tm Tp : ℝ≥0) (hb : (x.time : ℝ) - Tm ∈ I) : parabolicNeighborhood F x 0 Tm Tp hb = ∅ := by
  ext y
  simp [parabolicNeighborhood]
/-- On the center slice, a zero-time parabolic neighborhood is the ordinary metric ball. -/
theorem mem_parabolicNeighborhood_zero_time_iff (F : MetricFlow.{u} I)
    (t : I) (x y : F.Slice t) (A : ℝ≥0) :
    (⟨t,y⟩ : SpaceTime F) ∈ parabolicNeighborhood F ⟨t,x⟩ A 0 0 (by simp) ↔
      dist x y < (A : ℝ) := by
  have hk (z : F.Slice t) (h : t ≤ t) : F.kernelProbability t t h z =
      (Measure.dirac z).toProbabilityMeasure := by
    apply Subtype.ext
    change F.kernel t t h z = Measure.dirac z
    rw [F.kernel_refl, ProbabilityTheory.Kernel.id_apply]
  have hd (s : I) (hs : s = t) (h : s ≤ t) :
      wassersteinOnePrimal (F.kernelProbability s t h x)
        (F.kernelProbability s t h y) = edist x y := by
    subst s
    rw [hk x h,hk y h,wassersteinOnePrimal_eq_wassersteinOne,wassersteinOne_dirac_dirac]
  constructor
  · rintro ⟨hy,_,hc⟩
    rw [hd _ (Subtype.ext (sub_zero _)) _] at hc
    simpa only [edist_dist, ENNReal.ofReal_lt_coe_iff dist_nonneg] using hc
  · intro h
    refine ⟨show (t : ℝ) - (0 : ℝ≥0) ≤ t by simp,by simp,?_⟩
    rw [hd _ (Subtype.ext (sub_zero _)) _]
    simpa only [edist_dist, ENNReal.ofReal_lt_coe_iff dist_nonneg] using h
/-- Two-center containment with enlarged target parameters,
without requiring an intermediate base time. -/
theorem parabolicNeighborhood_subset_of_mem_of_le (F : MetricFlow.{u} I) (x₁ x₂ : SpaceTime F)
    (A₁ A₂ Tm₁ Tm₂ Tp₁ Tp₂ A Tm Tp : ℝ≥0)
    (hA : A₁ + A₂ ≤ A) (hm : Tm₁ + Tm₂ ≤ Tm) (hp : Tp₁ + Tp₂ ≤ Tp)
    (hb₁ : (x₁.time : ℝ) - Tm₁ ∈ I) (hb₂ : (x₂.time : ℝ) - Tm₂ ∈ I)
    (hb : (x₂.time : ℝ) - Tm ∈ I)
    (h12 : x₁ ∈ parabolicNeighborhood F x₂ A₂ Tm₂ Tp₂ hb₂) :
    parabolicNeighborhood F x₁ A₁ Tm₁ Tp₁ hb₁ ⊆ parabolicNeighborhood F x₂ A Tm Tp hb := by
  have hm' : (Tm₁ : ℝ) + Tm₂ ≤ Tm := by exact_mod_cast hm
  have hp' : (Tp₁ : ℝ) + Tp₂ ≤ Tp := by exact_mod_cast hp
  rcases h12 with ⟨hlower,hupper,hcost⟩
  rintro y ⟨hylower,hyupper,hycost⟩
  let b₁ : I := ⟨(x₁.time : ℝ) - Tm₁,hb₁⟩
  let b₂ : I := ⟨(x₂.time : ℝ) - Tm₂,hb₂⟩
  let b : I := ⟨(x₂.time : ℝ) - Tm,hb⟩
  have hbb₁ : b ≤ b₁ := by
    change (x₂.time : ℝ) - Tm₂ ≤ x₁.time at hlower
    change (x₂.time : ℝ) - Tm ≤ (x₁.time : ℝ) - Tm₁
    linarith
  have hbb₂ : b ≤ b₂ := by
    change (x₂.time : ℝ) - Tm ≤ (x₂.time : ℝ) - Tm₂
    linarith [Tm₁.coe_nonneg]
  have hb₂x₂ : b₂ ≤ x₂.time := sub_le_self _ Tm₂.coe_nonneg
  have hb₁x₁ : b₁ ≤ x₁.time := sub_le_self _ Tm₁.coe_nonneg
  refine ⟨hbb₁.trans hylower,?_,?_⟩
  · linarith
  · have h21 := (F.wassersteinOnePrimal_kernel_mono_of_terminal_times
      b b₂ x₂.time x₁.time hbb₂ hb₂x₂ hlower x₂.point x₁.point).trans_lt hcost
    have h1y := (F.wassersteinOnePrimal_kernel_mono_of_terminal_times
      b b₁ x₁.time y.time hbb₁ hb₁x₁ hylower x₁.point y.point).trans_lt hycost
    calc
      _ ≤ wassersteinOnePrimal (F.kernelProbability b x₂.time (hbb₂.trans hb₂x₂) x₂.point)
          (F.kernelProbability b x₁.time (hbb₁.trans hb₁x₁) x₁.point) +
        wassersteinOnePrimal (F.kernelProbability b x₁.time (hbb₁.trans hb₁x₁) x₁.point)
          (F.kernelProbability b y.time (hbb₁.trans hylower) y.point) :=
        wassersteinOnePrimal_triangle _ _ _
      _ < (A₂ : ℝ≥0∞) + (A₁ : ℝ≥0∞) := ENNReal.add_lt_add h21 h1y
      _ = ((A₁ + A₂ : ℝ≥0) : ℝ≥0∞) := by simp [add_comm]
      _ ≤ (A : ℝ≥0∞) := by exact_mod_cast hA
/-- The zero-time parabolic neighborhood is exactly the image of the slice metric ball. -/
theorem parabolicNeighborhood_zero_time (F : MetricFlow.{u} I) (t : I) (x : F.Slice t) (A : ℝ≥0) :
    parabolicNeighborhood F ⟨t,x⟩ A 0 0 (by simp) =
      (fun y : F.Slice t => (⟨t,y⟩ : SpaceTime F)) '' Metric.ball x (A : ℝ) := by
  ext z
  constructor
  · intro hz
    have ht : z.time = t := by
      rcases hz with ⟨hl,hu,_⟩
      apply Subtype.ext
      have hl' : (t : ℝ) ≤ z.time := by simpa using hl
      have hu' : (z.time : ℝ) ≤ t := by simpa using hu
      exact le_antisymm hu' hl'
    cases z with
    | mk s y =>
      dsimp at ht
      subst s
      refine ⟨y,?_,rfl⟩
      simpa only [Metric.mem_ball,dist_comm] using
        (mem_parabolicNeighborhood_zero_time_iff F t x y A).mp hz
  · rintro ⟨y,hy,rfl⟩
    apply (mem_parabolicNeighborhood_zero_time_iff F t x y A).mpr
    simpa only [Metric.mem_ball,dist_comm] using hy
/-- A positive spatial radius puts the center in its parabolic neighborhood. -/
theorem mem_parabolicNeighborhood_self (F : MetricFlow.{u} I) (x : SpaceTime F)
    (A Tm Tp : ℝ≥0) (hA : 0 < A) (hb : (x.time : ℝ) - Tm ∈ I) :
    x ∈ parabolicNeighborhood F x A Tm Tp hb := by
  refine ⟨sub_le_self _ Tm.coe_nonneg,?_,?_⟩
  · exact le_add_of_nonneg_right Tp.coe_nonneg
  · rw [wassersteinOnePrimal_self]
    exact_mod_cast hA
/-- Membership reverses after the prescribed enlargement of the time parameters. -/
theorem mem_parabolicNeighborhood_reverse_of_le (F : MetricFlow.{u} I) (x₁ x₂ : SpaceTime F)
    (A₀ Tm₀ Tp₀ A Tm Tp : ℝ≥0)
    (hA : A₀ ≤ A) (hm : Tm₀ + Tp₀ ≤ Tm) (hp : Tm₀ ≤ Tp)
    (hb₀ : (x₂.time : ℝ) - Tm₀ ∈ I) (hb : (x₁.time : ℝ) - Tm ∈ I)
    (h12 : x₁ ∈ parabolicNeighborhood F x₂ A₀ Tm₀ Tp₀ hb₀) :
    x₂ ∈ parabolicNeighborhood F x₁ A Tm Tp hb := by
  rcases h12 with ⟨hl,hu,hcost⟩
  have hm' : (Tm₀ : ℝ) + Tp₀ ≤ Tm := by exact_mod_cast hm
  have hp' : (Tm₀ : ℝ) ≤ Tp := by exact_mod_cast hp
  let b₀ : I := ⟨(x₂.time : ℝ) - Tm₀,hb₀⟩
  let b : I := ⟨(x₁.time : ℝ) - Tm,hb⟩
  have hbb : b ≤ b₀ := by
    change (x₁.time : ℝ) - Tm ≤ (x₂.time : ℝ) - Tm₀
    linarith
  have hbx₂ : b₀ ≤ x₂.time := sub_le_self _ Tm₀.coe_nonneg
  refine ⟨hbb.trans hbx₂,?_,?_⟩
  · change (x₂.time : ℝ) - Tm₀ ≤ x₁.time at hl
    linarith
  · rw [wassersteinOnePrimal_comm]
    exact ((F.wassersteinOnePrimal_kernel_mono_of_terminal_times
      b b₀ x₂.time x₁.time hbb hbx₂ hl x₂.point x₁.point).trans_lt hcost).trans_le
      (by exact_mod_cast hA)
/-- A neighborhood based at the second center lies in the prescribed
enlarged neighborhood of the first. -/
theorem parabolicNeighborhood_subset_reverse_of_le (F : MetricFlow.{u} I) (x₁ x₂ : SpaceTime F)
    (A₀ Tm₀ Tp₀ A Tm Tp : ℝ≥0)
    (hA : 2 * A₀ ≤ A) (hm : Tm₀ + Tp₀ ≤ Tm) (hp : Tm₀ + Tp₀ ≤ Tp)
    (hb₀ : (x₂.time : ℝ) - Tm₀ ∈ I) (hb : (x₁.time : ℝ) - Tm ∈ I)
    (h12 : x₁ ∈ parabolicNeighborhood F x₂ A₀ Tm₀ Tp₀ hb₀) :
    parabolicNeighborhood F x₂ A₀ Tm₀ Tp₀ hb₀ ⊆ parabolicNeighborhood F x₁ A Tm Tp hb := by
  rcases h12 with ⟨hl,hu,hcost⟩
  rintro y ⟨hyl,hyu,hycost⟩
  have hm' : (Tm₀ : ℝ) + Tp₀ ≤ Tm := by exact_mod_cast hm
  have hp' : (Tm₀ : ℝ) + Tp₀ ≤ Tp := by exact_mod_cast hp
  let b₀ : I := ⟨(x₂.time : ℝ) - Tm₀,hb₀⟩
  let b : I := ⟨(x₁.time : ℝ) - Tm,hb⟩
  have hbb : b ≤ b₀ := by
    change (x₁.time : ℝ) - Tm ≤ (x₂.time : ℝ) - Tm₀
    linarith
  have hbx₂ : b₀ ≤ x₂.time := sub_le_self _ Tm₀.coe_nonneg
  refine ⟨hbb.trans hyl,?_,?_⟩
  · change (x₂.time : ℝ) - Tm₀ ≤ x₁.time at hl
    linarith
  · have h21 := (F.wassersteinOnePrimal_kernel_mono_of_terminal_times
      b b₀ x₂.time x₁.time hbb hbx₂ hl x₂.point x₁.point).trans_lt hcost
    have h2y := (F.wassersteinOnePrimal_kernel_mono_of_terminal_times
      b b₀ x₂.time y.time hbb hbx₂ hyl x₂.point y.point).trans_lt hycost
    rw [wassersteinOnePrimal_comm] at h21
    calc
      _ ≤ wassersteinOnePrimal
          (F.kernelProbability b x₁.time (hbb.trans hl) x₁.point)
          (F.kernelProbability b x₂.time (hbb.trans hbx₂) x₂.point) +
        wassersteinOnePrimal (F.kernelProbability b x₂.time (hbb.trans hbx₂) x₂.point)
          (F.kernelProbability b y.time (hbb.trans hyl) y.point) :=
        wassersteinOnePrimal_triangle _ _ _
      _ < (A₀ : ℝ≥0∞) + A₀ := ENNReal.add_lt_add h21 h2y
      _ = ((2 * A₀ : ℝ≥0) : ℝ≥0∞) := by simp [two_mul]
      _ ≤ (A : ℝ≥0∞) := by exact_mod_cast hA
/-- Overlapping neighborhoods give containment at any common earlier base time,
provided the target time window contains the source time window. -/
theorem parabolicNeighborhood_subset_of_overlap_of_time_bounds
    (F : MetricFlow.{u} I) (x₁ x₂ : F.SpaceTime)
    (A₁ A₂ Tm₁ Tm₂ Tp₁ Tp₂ A Tm Tp : ℝ≥0)
    (hA : 2 * A₁ + A₂ ≤ A) (hm : Tm₂ ≤ Tm)
    (hl : (x₂.time : ℝ) - Tm ≤ (x₁.time : ℝ) - Tm₁)
    (hu : (x₁.time : ℝ) + Tp₁ ≤ (x₂.time : ℝ) + Tp)
    (hb₁ : (x₁.time : ℝ) - Tm₁ ∈ I) (hb₂ : (x₂.time : ℝ) - Tm₂ ∈ I)
    (hb : (x₂.time : ℝ) - Tm ∈ I)
    (hinter : (parabolicNeighborhood F x₁ A₁ Tm₁ Tp₁ hb₁ ∩
      parabolicNeighborhood F x₂ A₂ Tm₂ Tp₂ hb₂).Nonempty) :
    parabolicNeighborhood F x₁ A₁ Tm₁ Tp₁ hb₁ ⊆
      parabolicNeighborhood F x₂ A Tm Tp hb := by
  obtain ⟨z,⟨hzl₁,_,hzc₁⟩,⟨hzl₂,_,hzc₂⟩⟩ := hinter
  rintro y ⟨hyl,hyu,hyc⟩
  let b₁ : I := ⟨(x₁.time : ℝ) - Tm₁,hb₁⟩
  let b₂ : I := ⟨(x₂.time : ℝ) - Tm₂,hb₂⟩
  let b : I := ⟨(x₂.time : ℝ) - Tm,hb⟩
  have hbb₁ : b ≤ b₁ := hl
  have hbb₂ : b ≤ b₂ := by
    change (x₂.time : ℝ) - Tm ≤ (x₂.time : ℝ) - Tm₂
    exact sub_le_sub_left (by exact_mod_cast hm) _
  have hb₁x : b₁ ≤ x₁.time := sub_le_self _ Tm₁.coe_nonneg
  have hb₂x : b₂ ≤ x₂.time := sub_le_self _ Tm₂.coe_nonneg
  refine ⟨hbb₁.trans hyl,?_,?_⟩
  · exact hyu.trans hu
  · have h2z := (F.wassersteinOnePrimal_kernel_mono_of_terminal_times
      b b₂ x₂.time z.time hbb₂ hb₂x hzl₂ x₂.point z.point).trans_lt hzc₂
    have h1z := (F.wassersteinOnePrimal_kernel_mono_of_terminal_times
      b b₁ x₁.time z.time hbb₁ hb₁x hzl₁ x₁.point z.point).trans_lt hzc₁
    have h1y := (F.wassersteinOnePrimal_kernel_mono_of_terminal_times
      b b₁ x₁.time y.time hbb₁ hb₁x hyl x₁.point y.point).trans_lt hyc
    rw [wassersteinOnePrimal_comm] at h1z
    calc
      _ ≤ wassersteinOnePrimal
          (F.kernelProbability b x₂.time (hbb₂.trans hb₂x) x₂.point)
          (F.kernelProbability b x₁.time (hbb₁.trans hb₁x) x₁.point) +
        wassersteinOnePrimal (F.kernelProbability b x₁.time (hbb₁.trans hb₁x) x₁.point)
          (F.kernelProbability b y.time (hbb₁.trans hyl) y.point) :=
        wassersteinOnePrimal_triangle _ _ _
      _ ≤ (wassersteinOnePrimal
          (F.kernelProbability b x₂.time (hbb₂.trans hb₂x) x₂.point)
          (F.kernelProbability b z.time (hbb₂.trans hzl₂) z.point) +
        wassersteinOnePrimal (F.kernelProbability b z.time (hbb₂.trans hzl₂) z.point)
          (F.kernelProbability b x₁.time (hbb₁.trans hb₁x) x₁.point)) +
        wassersteinOnePrimal (F.kernelProbability b x₁.time (hbb₁.trans hb₁x) x₁.point)
          (F.kernelProbability b y.time (hbb₁.trans hyl) y.point) :=
        add_le_add (wassersteinOnePrimal_triangle _ _ _) le_rfl
      _ < ((A₂ : ℝ≥0∞) + A₁) + A₁ := ENNReal.add_lt_add (ENNReal.add_lt_add h2z h1z) h1y
      _ = ((2 * A₁ + A₂ : ℝ≥0) : ℝ≥0∞) := by simp [two_mul,add_left_comm,add_comm]
      _ ≤ (A : ℝ≥0∞) := by exact_mod_cast hA
/-- Overlapping neighborhoods fit in the explicit enlarged spatial and temporal radii. -/
theorem parabolicNeighborhood_subset_of_overlap_of_le (F : MetricFlow.{u} I) (x₁ x₂ : F.SpaceTime)
    (A₁ A₂ Tm₁ Tm₂ Tp₁ Tp₂ A Tm Tp : ℝ≥0)
    (hA : 2 * A₁ + A₂ ≤ A) (hm : Tm₁ + Tp₁ + Tm₂ ≤ Tm)
    (hp : Tm₁ + Tp₁ + Tp₂ ≤ Tp)
    (hb₁ : (x₁.time : ℝ) - Tm₁ ∈ I) (hb₂ : (x₂.time : ℝ) - Tm₂ ∈ I)
    (hb : (x₂.time : ℝ) - Tm ∈ I)
    (hinter : (parabolicNeighborhood F x₁ A₁ Tm₁ Tp₁ hb₁ ∩
      parabolicNeighborhood F x₂ A₂ Tm₂ Tp₂ hb₂).Nonempty) :
    parabolicNeighborhood F x₁ A₁ Tm₁ Tp₁ hb₁ ⊆
      parabolicNeighborhood F x₂ A Tm Tp hb := by
  have hcopy := hinter
  obtain ⟨z,⟨hzl₁,hzu₁,_⟩,⟨hzl₂,hzu₂,_⟩⟩ := hcopy
  have hm' : (Tm₁ : ℝ) + Tp₁ + Tm₂ ≤ Tm := by exact_mod_cast hm
  have hp' : (Tm₁ : ℝ) + Tp₁ + Tp₂ ≤ Tp := by exact_mod_cast hp
  have hm₂ : Tm₂ ≤ Tm :=
    (show Tm₂ ≤ Tm₁ + Tp₁ + Tm₂ from le_add_of_nonneg_left bot_le).trans hm
  refine parabolicNeighborhood_subset_of_overlap_of_time_bounds
      F x₁ x₂ A₁ A₂ Tm₁ Tm₂ Tp₁ Tp₂ A Tm Tp
    hA hm₂ ?_ ?_ hb₁ hb₂ hb hinter
  · change (x₂.time : ℝ) - Tm₂ ≤ z.time at hzl₂
    linarith
  · change (x₁.time : ℝ) - Tm₁ ≤ z.time at hzl₁
    linarith
end Bamler.MetricFlow
