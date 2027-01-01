/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TangentFlowLimit

/-! # A measured tangent diagonal retaining scale-dependent observations

This is the fixed-pole diagonal of Bamler II, journal Theorem 6.24, with two
selected index sequences. The triangle estimate on a single stage is from
the proof in `TangentFlowLimit`. Selecting the physical indices after the
tangent scales allows any eventual finite-stage observation to be retained
alongside the same prescribed measured tangent.
-/
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
universe u
noncomputable section
namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}

/-- Choose original indices as well as tangent scales, preserving a prescribed
observation at every selected stage and one compact-window correspondence. -/
theorem exists_pointed_tangent_with_observations (hI : (I none).OrdConnected)
    {t : ℝ} (ht : ∀ o, t ∈ (P o).times) (xs : ∀ o, (P o).flow.Slice ⟨t, ht o⟩)
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]
    (hQ : (P none).IsTangentFlowAlong ⟨t, ht none⟩ (xs none) Q scale)
    (hpast : ∀ a < t, (∃ a' < a, a' ∈ I none) → ∀ ha : Icc a t ⊆ I none, ∀ ε : ℝ≥0∞, 0 < ε →
      ∀ᶠ n in atTop, ∃ hn : Icc a t ⊆ I (some n) ∩ Iic t,
        fDistance (((P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n))).restrict hn)
          (((P none).pointedPast ⟨t, ht none⟩ (xs none)).restrict fun _ hs => ⟨ha hs, hs.2⟩)
          ∅ < ε)
    (obs : ℕ → ℕ → ℕ → Prop) (hobs : ∀ m, ∀ᶠ k in atTop, ∀ᶠ i in atTop, obs m k i) :
    ∃ ρ κ : ℕ → ℕ, StrictMono ρ ∧ Tendsto κ atTop atTop ∧ (∀ n, obs n (κ n) (ρ n)) ∧
      ∃ D : Correspondence.{u, u} (fun o => (rescaledPairFamily
          (fun n => (P (some (ρ n))).pointedPast ⟨t, ht (some (ρ n))⟩ (xs (some (ρ n)))) t Q
          (fun n => scale (κ n)) o).flow) (Iic 0),
        (∀ s, CompleteSpace (D.Space s)) ∧ (∀ s, TopologicalSpace.SeparableSpace (D.Space s)) ∧
        D.times none = Q.times ∧
        ConvergesWithinOnCompacts (rescaledPairFamily
          (fun n => (P (some (ρ n))).pointedPast ⟨t, ht (some (ρ n))⟩ (xs (some (ρ n)))) t Q
          (fun n => scale (κ n))) D ∅ := by
  classical
  -- the density condition forces the ambient windows into the limit interval
  have hW := IsTangentFlowAlong.eventually_Icc_subset hQ hI
  -- depths and errors of the stages
  let T : ℕ → ℝ := fun m => (m : ℝ) + 1
  have hT (m : ℕ) : 0 < T m := by positivity
  let δ : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal (1 / ((m : ℝ) + 1))
  have hδ (m : ℕ) : 0 < δ m := ENNReal.ofReal_pos.mpr Nat.one_div_pos_of_nat
  have hδtend : Tendsto δ atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [ENNReal.ofReal_zero] at this
  -- the scale of each stage: the limit pair is `δ/2`-close to `Q` on `[-T, 0]`, and the window
  -- of depth `2T` lies in the limit interval, giving the window of depth `T` room on the left
  have hk (m : ℕ) : ∃ k, m ≤ k ∧
      ((P none).pointedPast ⟨t, ht none⟩ (xs none)).pastTangentDistance t Q (scale k) (T m) <
        δ m / 2 ∧ Icc (t - 2 * T m / (scale k : ℝ) ^ 2) t ⊆ I none ∧
          ∀ᶠ i in atTop, obs m k i := by
    apply Filter.Eventually.exists (f := atTop)
    filter_upwards [eventually_ge_atTop m, (hQ.2.1 (T m) (hT m)).eventually
      (gt_mem_nhds (ENNReal.half_pos (hδ m).ne')), hW (2 * T m) (by positivity), hobs m]
      with k hk hclose hwin hp
    exact ⟨hk, hclose, hwin, hp⟩
  choose kk hkk using hk
  -- the source indices of each stage: the rescaled source pairs are `δ`-close to `Q`
  have hN (m : ℕ) : ∃ N, ∀ n ≥ N, ∃ hR : Icc (-T m) 0 ⊆
      parabolicTimes (I (some n) ∩ Iic t) (scale (kk m)) (-((scale (kk m) : ℝ) ^ 2 * t)),
      fDistance ((((P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n))).shiftRescale t
        (scale (kk m))).restrict hR) (Q.restrict fun _ hs => hs.2) ∅ < δ m := by
    set c := scale (kk m)
    have hc : (0 : ℝ) < (c : ℝ) ^ 2 := pow_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr
      (NeZero.ne c))) 2
    have hTc : 0 < T m / (c : ℝ) ^ 2 := div_pos (hT m) hc
    have hat : t - T m / (c : ℝ) ^ 2 < t := sub_lt_self _ hTc
    have hroom : t - 2 * T m / (c : ℝ) ^ 2 < t - T m / (c : ℝ) ^ 2 := by
      rw [mul_div_assoc]
      linarith
    have hwin : Icc (t - T m / (c : ℝ) ^ 2) t ⊆ I none :=
      (Icc_subset_Icc_left hroom.le).trans (hkk m).2.2.1
    have hε : 0 < δ m / 2 / (c : ℝ≥0∞) :=
      ENNReal.div_pos (ENNReal.half_pos (hδ m).ne').ne' ENNReal.coe_ne_top
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hpast _ hat
      ⟨_, hroom, (hkk m).2.2.1 ⟨le_rfl, by linarith⟩⟩ hwin _ hε)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hn', hd⟩ := hN n hn
    refine ⟨Icc_subset_shiftTimes (c := c) (T := t) (T m) hn', ?_⟩
    refine (fDistance_shiftRescale_restrict_le
      ((P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n)))
      ((P none).pointedPast ⟨t, ht none⟩ (xs none)) Q t c hn'
      (fun _ hs => ⟨hwin hs, hs.2⟩)).trans_lt ?_
    refine (ENNReal.add_lt_add ?_ (hkk m).2.1).trans_eq (ENNReal.add_halves (δ m))
    rw [mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.mpr (NeZero.ne c)))
      (Or.inl ENNReal.coe_ne_top)).mp hd
  have hp (m : ℕ) : ∀ᶠ i in atTop, obs m (kk m) i ∧
      ∃ hR : Icc (-T m) 0 ⊆ parabolicTimes (I (some i) ∩ Iic t)
        (scale (kk m)) (-((scale (kk m) : ℝ)^2*t)),
      fDistance ((((P (some i)).pointedPast ⟨t, ht (some i)⟩ (xs (some i))).shiftRescale t
        (scale (kk m))).restrict hR) (Q.restrict fun _ hs => hs.2) ∅ < δ m :=
    ((hkk m).2.2.2).and (eventually_atTop.mpr (hN m))
  obtain ⟨ρ, hρ, hstage⟩ := Filter.extraction_forall_of_eventually hp
  refine ⟨ρ, kk, hρ, tendsto_atTop_mono (fun m => (hkk m).1) tendsto_id,
    fun m => (hstage m).1, ?_⟩
  refine exists_convergesWithinOnCompacts _ (ordConnected_Iic : (Iic (0 : ℝ)).OrdConnected) ∅
    fun a b hab ε hε => ?_
  filter_upwards [hδtend.eventually (gt_mem_nhds hε), eventually_ge_atTop ⌈-a⌉₊]
    with m hεm hma
  obtain ⟨hR, hd⟩ := (hstage m).2
  have hsub : Icc a b ⊆ Icc (-T m) 0 := fun s hs => by
    have h₁ := Nat.le_ceil (-a)
    have h₂ : ((⌈-a⌉₊ : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hma
    exact ⟨by dsimp only [T]; linarith [hs.1], hab hs⟩
  exact ⟨hsub.trans hR, ((fDistance_restrict_le_of_subset _ Q hR (fun _ hs => hs.2) hsub
    measurableSet_Icc ∅).trans_lt hd).trans hεm⟩

end Bamler.MetricFlowPair
