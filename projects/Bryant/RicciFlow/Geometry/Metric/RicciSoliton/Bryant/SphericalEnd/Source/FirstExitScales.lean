/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-! # Selecting the first failing scale above a long interval of good earlier dilations -/
open Set Filter Topology
open scoped ENNReal
namespace BryantBlueprint.SphericalEnd

/-- If good intervals of arbitrarily large fixed multiplicative width and failing
scales both occur arbitrarily close to zero, a sequence of failures can be seen
from scales for which each smaller fixed dilation by at most one half is good.
No continuity of the test in the dilation parameter is needed. -/
theorem exists_first_exit_above_good_scales (P : ℝ → Prop)
    (hbad : ∃ᶠ r in 𝓝[>] (0 : ℝ), ¬ P r)
    (hseed : ∀ n : ℕ, ∃ᶠ b in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc b (((n : ℝ)+2)*b), P s) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ (∀ n, 0 < r n ∧ ¬P (r n)) ∧
      ∀ a : ℝ, 0 < a → a ≤ 1/2 → ∀ᶠ n in atTop, P (a * r n) := by
  classical
  have pick (n : ℕ) : ∃ r : ℝ, 0 < r ∧ r < 1/((n : ℝ)+1) ∧ ¬ P r ∧
      ∀ s ∈ Icc (r/((n : ℝ)+2)) (r/2), P s := by
    let L := (n : ℝ)+2
    have hL : 0 < L := by dsimp [L]; positivity
    obtain ⟨c,hc,hc₀,hc₁⟩ := (hbad.and_eventually
      (Ioo_mem_nhdsGT (Nat.one_div_pos_of_nat (n := n) : (0:ℝ) < 1/((n:ℝ)+1)))).exists
    obtain ⟨b,hb,hb₀,hbc⟩ := ((hseed n).and_eventually (Ioo_mem_nhdsGT hc₀)).exists
    let S := {x : ℝ | x ∈ Icc b c ∧ ¬P x}
    have hne : S.Nonempty := ⟨c,⟨hbc.le,le_rfl⟩,hc⟩
    have hbd : BddBelow S := ⟨b,fun _ hx => hx.1.1⟩
    have hlower : L*b ≤ sInf S := le_csInf hne (fun w hw => by
      by_contra! hh
      exact hw.2 (hb w ⟨hw.1.1,hh.le⟩))
    have hpos : 0 < sInf S := (mul_pos hL hb₀).trans_le hlower
    obtain ⟨r,hr,hr'⟩ := exists_lt_of_csInf_lt hne (show sInf S < 2*sInf S by linarith)
    refine ⟨r,hb₀.trans_le hr.1.1,hr.1.2.trans_lt hc₁,hr.2,?_⟩
    intro s hs
    have hbr : L*b ≤ r := hlower.trans (csInf_le hbd hr)
    have hbs : b ≤ s := ((le_div_iff₀ hL).mpr ((mul_comm b L).trans_le hbr)).trans hs.1
    have hsc : s ≤ c := (hs.2.trans (by linarith only [hb₀.trans_le hr.1.1] : r/2 ≤ r)).trans hr.1.2
    by_contra hn
    have hmin := csInf_le hbd (show s ∈ S from ⟨⟨hbs,hsc⟩,hn⟩)
    linarith only [hr',hs.2,hmin]
  choose r hr hrl hf he using pick
  refine ⟨r,squeeze_zero (fun n => (hr n).le) (fun n => (hrl n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat,fun n => ⟨hr n,hf n⟩,?_⟩
  intro a ha ha₁
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1/a)] with n hn
  apply he n
  constructor
  · have h : 1/a ≤ (n:ℝ)+2 := by linarith
    have hm : 1 ≤ a*((n:ℝ)+2) := by simpa only [mul_comm] using (div_le_iff₀ ha).mp h
    apply (div_le_iff₀ (show 0 < (n:ℝ)+2 by positivity)).mpr
    have hw := mul_le_mul_of_nonneg_right hm (hr n).le
    linarith only [show (a*((n:ℝ)+2))*r n = (a*r n)*((n:ℝ)+2) by ring,hw]
  · simpa only [one_div,div_eq_inv_mul,mul_one] using mul_le_mul_of_nonneg_right ha₁ (hr n).le

end BryantBlueprint.SphericalEnd
