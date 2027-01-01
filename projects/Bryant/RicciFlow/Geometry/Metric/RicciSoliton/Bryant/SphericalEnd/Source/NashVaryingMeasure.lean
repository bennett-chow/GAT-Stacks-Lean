/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashTransfer
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Lower Fatou transfer under weak convergence in a common metric correspondence

Bounded Lipschitz lower approximations are constructed from the entire tail of
the source functions. This removes smooth chart Jacobians and partitions of unity
from the integration step of Bamler III, Theorem 15.45(a).
-/
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace BryantBlueprint
variable {Z : Type*} [PseudoMetricSpace Z] {Y : ℕ → Type*}
  (e : ∀ n, Y n → Z) (w : ∀ n, Y n → ℝ)

private def lowerCosts (n : ℕ) (z : Z) : Set ℝ :=
  insert (n : ℝ) {v | ∃ i, n ≤ i ∧ ∃ y : Y i, v = w i y + n*dist z (e i y)}

private def lowerEnvelope (n : ℕ) (z : Z) : ℝ := sInf (lowerCosts e w n z)

private theorem cost_nonneg (hw : ∀ i y, 0 ≤ w i y) (n : ℕ) (z : Z) :
    0 ∈ lowerBounds (lowerCosts e w n z) := by
  intro r hr
  rcases hr with rfl | ⟨i,_,y,rfl⟩
  · exact Nat.cast_nonneg n
  · exact add_nonneg (hw i y) (mul_nonneg (Nat.cast_nonneg n) dist_nonneg)

private theorem envelope_le (hw : ∀ i y, 0 ≤ w i y) {n : ℕ} {z : Z} {v : ℝ}
    (hv : v ∈ lowerCosts e w n z) : lowerEnvelope e w n z ≤ v :=
  csInf_le ⟨0,cost_nonneg e w hw n z⟩ hv

private theorem envelope_nonneg (hw : ∀ i y, 0 ≤ w i y) (n : ℕ) (z : Z) :
    0 ≤ lowerEnvelope e w n z :=
  le_csInf (insert_nonempty ..) (cost_nonneg e w hw n z)

private theorem envelope_lipschitz (hw : ∀ i y, 0 ≤ w i y) (n : ℕ) :
    LipschitzWith n (lowerEnvelope e w n) := by
  have hle (x y : Z) : lowerEnvelope e w n x - n*dist x y ≤ lowerEnvelope e w n y := by
    apply le_csInf (insert_nonempty ..)
    intro r hr
    rcases hr with rfl | ⟨i,hi,z,rfl⟩
    · exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) dist_nonneg)).trans
        (envelope_le e w hw (mem_insert ..))
    · have h := envelope_le e w hw (mem_insert_of_mem _
        (show w i z+n*dist x (e i z) ∈ {v | ∃ j, n ≤ j ∧ ∃ y, v = w j y+n*dist x (e j y)}
          from ⟨i,hi,z,rfl⟩))
      have htri := mul_le_mul_of_nonneg_left (dist_triangle x y (e i z))
        (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)
      linarith only [h,htri]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,abs_le]
  have h := hle y x
  rw [dist_comm y x] at h
  simp only [NNReal.coe_natCast]
  exact ⟨by linarith only [h],by linarith only [hle x y]⟩

private theorem eventually_le_envelope {z : Z} {a : ℝ} (hw : ∀ i y, 0 ≤ w i y)
    (h : ∃ δ > 0, ∀ᶠ i in atTop, ∀ y : Y i, dist z (e i y) < δ → a ≤ w i y) :
    ∀ᶠ n in atTop, a ≤ lowerEnvelope e w n z := by
  obtain ⟨δ,hδ,h⟩ := h
  obtain ⟨i,hi⟩ := eventually_atTop.mp h
  obtain ⟨k,hk⟩ := exists_nat_ge (max a (a/δ))
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop k] with n hn hkn
  have hnk : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have han := ((le_max_right a (a/δ)).trans (hk.trans hnk))
  have hbig := (div_le_iff₀ hδ).mp han
  apply le_csInf (insert_nonempty ..)
  intro v hv
  rcases hv with rfl | ⟨j,hj,y,rfl⟩
  · exact (le_max_left _ _).trans (hk.trans hnk)
  · by_cases hdist : dist z (e j y) < δ
    · exact (hi j (hn.trans hj) y hdist).trans
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) dist_nonneg))
    · exact (hbig.trans (mul_le_mul_of_nonneg_left (le_of_not_gt hdist)
        (Nat.cast_nonneg n))).trans (le_add_of_nonneg_left (hw j y))

/-- Lower convergence for integrals on different probability spaces. The varying functions are
bounded below and satisfy the lower-limit inequality locally at almost every limit point.
Only convergence against bounded Lipschitz tests is needed in the ambient metric space. -/
theorem eventually_integral_gt_of_embedded_weak_convergence
    {X : Type*} [MeasurableSpace X] [∀ i, MeasurableSpace (Y i)]
    (ν : ProbabilityMeasure X) (μ : ∀ i, ProbabilityMeasure (Y i)) (j : X → Z)
    (hj : ∀ F : Z → ℝ, Continuous F → Measurable (F ∘ j))
    (he : ∀ i (F : Z → ℝ), Continuous F → Measurable (F ∘ e i))
    (hweak : ∀ (F : Z → ℝ), (∃ K : ℝ≥0, LipschitzWith K F) →
      (∃ B : ℝ, ∀ z, |F z| ≤ B) →
      Tendsto (fun i => ∫ y, F (e i y) ∂(μ i)) atTop (𝓝 (∫ x, F (j x) ∂ν)))
    (f : X → ℝ) (hf : Integrable f ν.toMeasure) (hw : ∀ i, Integrable (w i) (μ i).toMeasure)
    {b : ℝ} (hfloor : ∀ i y, b ≤ w i y)
    (hlocal : ∀ᵐ x ∂ν.toMeasure, ∀ a < f x, ∃ δ > 0, ∀ᶠ i in atTop,
      ∀ y : Y i, dist (j x) (e i y) < δ → a ≤ w i y)
    {q : ℝ} (hq : q < ∫ x, f x ∂ν) : ∀ᶠ i in atTop, q < ∫ y, w i y ∂(μ i) := by
  let v := fun i y => w i y - b
  have hv (i : ℕ) (y : Y i) : 0 ≤ v i y := sub_nonneg.mpr (hfloor i y)
  let F := lowerEnvelope e v
  have hF (n : ℕ) : LipschitzWith n (F n) := envelope_lipschitz e v hv n
  have hB (n : ℕ) (z : Z) : |F n z| ≤ n := by
    rw [abs_of_nonneg (envelope_nonneg e v hv n z)]
    exact envelope_le e v hv (mem_insert ..)
  let f₀ := fun x => f x-b
  have hf₀ : Integrable f₀ ν.toMeasure := hf.sub (integrable_const b)
  let h := fun n x => min (f₀ x) (F n (j x))
  have hmeas (n : ℕ) : AEStronglyMeasurable (h n) ν.toMeasure :=
    (hf₀.aemeasurable.min ((hj _ (hF n).continuous).aemeasurable)).aestronglyMeasurable
  have hnorm (n : ℕ) (x : X) : ‖h n x‖ ≤ ‖f₀ x‖ := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
    exact ⟨le_min (neg_abs_le _) ((neg_nonpos.mpr (abs_nonneg _)).trans
      (envelope_nonneg e v hv n _)),(min_le_left ..).trans (le_abs_self _)⟩
  have hpt : ∀ᵐ x ∂ν.toMeasure, Tendsto (fun n => h n x) atTop (𝓝 (f₀ x)) := by
    filter_upwards [hlocal] with x hx
    apply tendsto_order.mpr
    refine ⟨fun a ha => ?_,fun a ha => Eventually.of_forall fun n => (min_le_left ..).trans_lt ha⟩
    obtain ⟨c,hac,hcf⟩ := exists_between ha
    have hc : c+b < f x := by change c < f x-b at hcf; linarith
    obtain ⟨δ,hδ,H⟩ := hx _ hc
    have HH := eventually_le_envelope e v hv (z := j x) (a := c) ⟨δ,hδ,H.mono
      (fun i hi y hy => by dsimp only [v]; linarith only [hi y hy])⟩
    exact HH.mono fun n hn => lt_min ha (hac.trans_le hn)
  have ht := tendsto_integral_of_dominated_convergence (bound := fun x => ‖f₀ x‖) hmeas hf₀.norm
    (fun n => Eventually.of_forall (hnorm n)) hpt
  have hq₀ : q-b < ∫ x, f₀ x ∂ν := by
    change q-b < ∫ x, f x-b ∂ν
    rw [integral_sub hf (integrable_const b),integral_const,probReal_univ,one_smul]
    exact sub_lt_sub_right hq _
  obtain ⟨n,hn⟩ := (ht.eventually_const_lt hq₀).exists
  have hFi (m : ℕ) : Integrable (F m ∘ j) ν.toMeasure := Integrable.of_bound
    ((hj _ (hF m).continuous).aestronglyMeasurable) m (Eventually.of_forall (fun x => hB m (j x)))
  have hFi' (m i : ℕ) : Integrable (F m ∘ e i) (μ i).toMeasure := Integrable.of_bound
    ((he i _ (hF m).continuous).aestronglyMeasurable) m
      (Eventually.of_forall (fun y => hB m (e i y)))
  have hlow := hn.trans_le (integral_mono ((hf₀.norm).mono' (hmeas n) (Eventually.of_forall
    (hnorm n))) (hFi n) (fun x => min_le_right (f₀ x) (F n (j x))))
  filter_upwards [(hweak (F n) ⟨n,hF n⟩ ⟨n,hB n⟩).eventually_const_lt hlow,
    eventually_ge_atTop n] with i hi hni
  have hle (y : Y i) : F n (e i y) ≤ v i y := by
    apply envelope_le e v hv
    exact Or.inr ⟨i,hni,y,by simp⟩
  have hlin := hi.trans_le (integral_mono (hFi' n i) ((hw i).sub (integrable_const b)) hle)
  change q-b < ∫ y, w i y-b ∂(μ i) at hlin
  rwa [integral_sub (hw i) (integrable_const b),integral_const,probReal_univ,one_smul,
    sub_lt_sub_iff_right] at hlin

/-- Hereditary convergence of evaluations gives a uniform lower estimate on a small ambient
ball. This permits use of an atlas defined by sequences converging within a correspondence. -/
theorem local_lower_bound_of_subsequence_evaluations {z : Z} {c : ℝ}
    (h : ∀ (κ : ℕ → ℕ), StrictMono κ → ∀ (y : ∀ n, Y (κ n)),
      Tendsto (fun n => e (κ n) (y n)) atTop (𝓝 z) →
      ∀ a < c, ∀ᶠ n in atTop, a ≤ w (κ n) (y n)) :
    ∀ a < c, ∃ δ > 0, ∀ᶠ i in atTop, ∀ y : Y i, dist z (e i y) < δ → a ≤ w i y := by
  intro a ha
  by_contra! hn
  have hbad (n : ℕ) : ∃ i ≥ n, ∃ y : Y i, dist z (e i y) < 1 / ((n : ℝ) + 1) ∧ w i y < a :=
    frequently_atTop.mp (hn (1 / ((n : ℝ) + 1)) (by positivity)) n
  choose i hi y hy hw using hbad
  obtain ⟨σ, hσ, hκ⟩ := strictMono_subseq_of_id_le hi
  have ht : Tendsto (fun n => e (i n) (y n)) atTop (𝓝 z) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp_rw [dist_comm _ z]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hy n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hh := h (i ∘ σ) hκ (fun n => y (σ n)) (ht.comp hσ.tendsto_atTop) a ha
  obtain ⟨n,hn⟩ := hh.exists
  exact (hw (σ n)).not_ge hn

end BryantBlueprint
