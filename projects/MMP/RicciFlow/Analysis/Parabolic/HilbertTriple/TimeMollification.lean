/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HilbertTriple.NativeStatement
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Steklov
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeWeakDual

/-! Actual reflected averages and the missing simultaneous approximation producer. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Pro.HilbertTriple
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Reflect across T and then extend by zero outside [0,2T]. -/
def rightReflection (T : ℝ) (f : ℝ → X) (t : ℝ) : X :=
  (Icc (0 : ℝ) (2 * T)).indicator (fun s => if s ≤ T then f s else f (2 * T - s)) t

/-- Derivative of the reflected primitive: the reflected branch has a minus sign. -/
def signedRightReflection (T : ℝ) (g : ℝ → X) (t : ℝ) : X :=
  (Icc (0 : ℝ) (2 * T)).indicator (fun s => if s ≤ T then g s else -g (2 * T - s)) t

/-- Every averaging interval stays within the reflected interval; δ decreases to zero. -/
def mesh (T : ℝ) (n : ℕ) : ℝ := T / (n + 2 : ℝ)

/-- Pointwise actual V-valued averages; never an already continuous W representative. -/
def reflectedAverage (T h : ℝ) (f : ℝ → X) (t : ℝ) : X :=
  steklovAverage h (rightReflection T f) t

/-- Actual averaged dual derivative. -/
def reflectedDerivativeAverage (T h : ℝ) (g : ℝ → X) (t : ℝ) : X :=
  steklovAverage h (signedRightReflection T g) t

omit [NormedSpace ℝ X] in
/-- The reflected function agrees with the original function on its interval. -/
@[simp] theorem rightReflection_on {T : ℝ} (f : ℝ → X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) : rightReflection T f t = f t := by
  have hm : t ∈ Icc (0 : ℝ) (2 * T) := ⟨ht.1, by linarith [ht.1, ht.2]⟩
  simp only [rightReflection, indicator_of_mem hm, ite_eq_left ht.2]

omit [NormedSpace ℝ X] in
/-- The signed reflection agrees with the derivative on the original interval. -/
@[simp] theorem signedRightReflection_on {T : ℝ} (f : ℝ → X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) : signedRightReflection T f t = f t := by
  have hm : t ∈ Icc (0 : ℝ) (2 * T) := ⟨ht.1, by linarith [ht.1, ht.2]⟩
  simp only [signedRightReflection, indicator_of_mem hm, ite_eq_left ht.2]

/-- A continuous linear map commutes with the actual reflected extension. -/
theorem reflection_commutes {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (T : ℝ) (f : ℝ → X) (t : ℝ) :
    rightReflection T (fun s => L (f s)) t = L (rightReflection T f t) := by
  by_cases ht : t ∈ Icc (0 : ℝ) (2 * T)
  · simp only [rightReflection, indicator_of_mem ht]
    split_ifs <;> rfl
  · simp only [rightReflection, indicator_of_notMem ht, map_zero]

/-- Every averaging mesh is strictly positive when the terminal time is positive. -/
theorem mesh_pos {T : ℝ} (hT : 0 < T) (n : ℕ) : 0 < mesh T n := by
  exact div_pos hT (by positivity)

/-- Every averaging mesh is strictly smaller than the terminal time. -/
theorem mesh_lt {T : ℝ} (hT : 0 < T) (n : ℕ) : mesh T n < T := by
  have hn : (1 : ℝ) < (n + 2 : ℝ) := by
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  exact (div_lt_self hT hn)

omit [NormedSpace ℝ X] in
/-- The actual extension is L2; reflection uses the measure-preserving map t ↦ 2T-t. -/
theorem rightReflection_memLp {T : ℝ} (hT : 0 ≤ T) (u : timeL2 X T) :
    MemLp (rightReflection T u) 2 volume := by
  classical
  let f : ℝ → X := (Icc (0 : ℝ) T).indicator u
  have hf : MemLp f 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc).mpr (Lp.memLp u)
  have hr : MemLp (fun t => f (2 * T - t)) 2 volume :=
    hf.comp_measurePreserving (volume.measurePreserving_sub_left (2 * T))
  have hp := MemLp.piecewise (s := Iic T) measurableSet_Iic
    (hf.restrict (Iic T)) (hr.restrict (Iic T)ᶜ)
  have heq : rightReflection T u = (Iic T).piecewise f (fun t => f (2 * T - t)) := by
    funext t
    by_cases ht : t ≤ T
    · by_cases h0 : 0 ≤ t
      · have hfull : t ∈ Icc (0 : ℝ) (2 * T) := ⟨h0, by linarith⟩
        simp [rightReflection, f, ht, h0, hfull]
      · have hfull : t ∉ Icc (0 : ℝ) (2 * T) := fun h => h0 h.1
        have horig : t ∉ Icc (0 : ℝ) T := fun h => h0 h.1
        simp [rightReflection, f, ht, hfull, horig]
    · by_cases h2 : t ≤ 2 * T
      · have hfull : t ∈ Icc (0 : ℝ) (2 * T) := ⟨by linarith, h2⟩
        have href : 2 * T - t ∈ Icc (0 : ℝ) T := ⟨by linarith, by linarith⟩
        simp [rightReflection, f, ht, hfull, href]
      · have hfull : t ∉ Icc (0 : ℝ) (2 * T) := fun h => h2 h.2
        have href : 2 * T - t ∉ Icc (0 : ℝ) T := by
          intro h
          linarith [h.1]
        simp [rightReflection, f, ht, hfull, href]
  rw [heq]
  exact hp

omit [NormedSpace ℝ X] in
/-- The signed derivative extension is also genuinely L2. -/
theorem signedRightReflection_memLp {T : ℝ} (hT : 0 ≤ T) (u : timeL2 X T) :
    MemLp (signedRightReflection T u) 2 volume := by
  classical
  have h := rightReflection_memLp hT u
  have hp := MemLp.piecewise (s := Iic T) measurableSet_Iic
    (h.restrict (Iic T)) (h.neg.restrict (Iic T)ᶜ)
  have heq : signedRightReflection T u =
      (Iic T).piecewise (rightReflection T u) (fun t => -rightReflection T u t) := by
    funext t
    by_cases ht : t ∈ Icc (0 : ℝ) (2 * T)
    · by_cases hc : t ≤ T <;> simp [signedRightReflection, rightReflection, ht, hc]
    · by_cases hc : t ≤ T <;> simp [signedRightReflection, rightReflection, ht, hc]
  rw [heq]
  exact hp

variable (V W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Actual reflected native H1 dual witness, defined from its initial value and derivative. -/
def reflectedDualH1 (T : ℝ) (hT : 0 ≤ T) (w : timeH1 (V →L[ℝ] ℝ) T) :
    timeH1 (V →L[ℝ] ℝ) (2 * T) :=
  timeH1.mk w.initial
    (((signedRightReflection_memLp hT w.deriv).restrict (Icc (0 : ℝ) (2 * T))).toLp _)

omit [CompleteSpace V] in
/-- The reflected native primitive retains the original dual initial value. -/
@[simp] theorem reflectedDualH1_initial (T : ℝ) (hT : 0 ≤ T)
    (w : timeH1 (V →L[ℝ] ℝ) T) : (reflectedDualH1 V T hT w).initial = w.initial := by
  exact timeH1.initial_mk _ _

omit [CompleteSpace V] in
/-- The native derivative of the reflected primitive is the signed reflection. -/
theorem reflectedDualH1_deriv (T : ℝ) (hT : 0 ≤ T) (w : timeH1 (V →L[ℝ] ℝ) T) :
    (reflectedDualH1 V T hT w).deriv =ᵐ[timeMeasure (2 * T)]
      signedRightReflection T w.deriv := by
  exact (((signedRightReflection_memLp hT w.deriv).restrict
    (Icc (0 : ℝ) (2 * T))).coeFn_toLp)

/-- Reflection has a genuine native H1 primitive; no endpoint W lift is assumed. -/
def ReflectionContract : Prop :=
  ∀ T : ℝ, 0 < T → ∀ w : timeH1 (V →L[ℝ] ℝ) T,
    ∃ wr : timeH1 (V →L[ℝ] ℝ) (2 * T),
      wr.initial = w.initial ∧
      (∀ t ∈ Icc (0 : ℝ) (2 * T),
        wr.toFun t = if t ≤ T then w.toFun t else w.toFun (2 * T - t)) ∧
      wr.deriv =ᵐ[timeMeasure (2 * T)] signedRightReflection T w.deriv

/-- Exact simultaneous graph-norm approximation. This is a new producer conclusion,
not a hypothesis in OriginalFamily or NativeContract. -/
def ApproximationContract : Prop :=
  ∀ (ι : V →L[ℝ] W) T, 0 < T →
  ∀ (u : timeL2 V T) (w : timeH1 (V →L[ℝ] ℝ) T),
    Compatible V W ι T u w → ∃ v : ℕ → timeH1 V T,
      (∀ n t, t ∈ Icc (0 : ℝ) T →
        (v n).toFun t = reflectedAverage T (mesh T n) u t) ∧
      (∀ n, (fun t => massOnV V W ι ((v n).deriv t)) =ᵐ[timeMeasure T]
        reflectedDerivativeAverage T (mesh T n) w.deriv) ∧
      Tendsto (fun n => (v n).toFunL2) atTop (𝓝 u) ∧
      Tendsto (fun n => (massOnV V W ι).compLpL 2 (timeMeasure T) (v n).deriv)
        atTop (𝓝 w.deriv)

/-- Existing pinned producer used unchanged once reflected extension is shown L2. -/
theorem average_has_native_H1 (T h : ℝ) (f : ℝ → X)
    (hf : MemLp (rightReflection T f) 2 volume) :
    ∃ v : timeH1 X T,
      (∀ t ∈ Icc (0 : ℝ) T, v.toFun t = reflectedAverage T h f t) ∧
      v.deriv =ᵐ[timeMeasure T] (fun t => h⁻¹ •
        (rightReflection T f (t + h) - rightReflection T f t)) := by
  exact exists_timeH1_steklovAverage hf h T
/-- Actual H1 approximants are now produced directly from the original timeL2 data. -/
theorem reflected_average_native (T : ℝ) (hT : 0 ≤ T)
    (h : ℝ) (u : timeL2 X T) :
    ∃ v : timeH1 X T,
      (∀ t ∈ Icc (0 : ℝ) T, v.toFun t = reflectedAverage T h u t) ∧
      v.deriv =ᵐ[timeMeasure T] (fun t => h⁻¹ •
        (rightReflection T u (t + h) - rightReflection T u t)) := by
  exact average_has_native_H1 T h u (rightReflection_memLp hT u)
/-- L2 convergence of reflected averages follows from the pinned whole-line Steklov
producer and restriction. This is a proof candidate, not a passed compiler gate. -/
theorem reflected_average_L2_convergence [CompleteSpace X] (T : ℝ) (hT : 0 ≤ T)
    (u : timeL2 X T) (v : ℝ → timeH1 X T)
    (hv : ∀ h t, t ∈ Icc (0 : ℝ) T →
      (v h).toFun t = reflectedAverage T h u t) :
    Tendsto (fun h => (v h).toFunL2) (𝓝[≠] 0) (𝓝 u) := by
  let hf := rightReflection_memLp hT u
  let F : Lp X 2 (volume : Measure ℝ) := hf.toLp _
  let R := LpToLpRestrictCLM ℝ X ℝ volume 2 (Icc (0 : ℝ) T)
  have hF : F =ᵐ[volume] rightReflection T u := hf.coeFn_toLp
  have hRu : R F = u := by
    apply Lp.ext
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ (Icc (0 : ℝ) T) F,
      ae_restrict_of_ae hF, ae_restrict_mem measurableSet_Icc] with t hr hf ht
    exact hr.trans (hf.trans (rightReflection_on u ht))
  have hlim := (R.continuous.tendsto F).comp (Lp.tendsto_steklovAverage F)
  rw [hRu] at hlim
  apply hlim.congr'
  filter_upwards [] with h
  apply Lp.ext
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ (Icc (0 : ℝ) T) (Lp.steklovAverage h F),
    ae_restrict_of_ae (Lp.coeFn_steklovAverage h F),
    coeFn_ofContinuousOn (v h).continuousOn_toFun,
    ae_restrict_mem measurableSet_Icc] with t hr havg hvrep ht
  change (R (Lp.steklovAverage h F)) t = (v h).toFunL2 t
  change ((LpToLpRestrictCLM ℝ X ℝ volume 2 (Icc (0 : ℝ) T))
    (Lp.steklovAverage h F)) t =
      (DifferentialGeometry.Analysis.Parabolic.TimeSobolev.ofContinuousOn
        (v h).continuousOn_toFun) t
  rw [hr, havg, hvrep, hv h t ht]
  exact steklovAverage_congr_ae hF h t

end Pro.HilbertTriple
