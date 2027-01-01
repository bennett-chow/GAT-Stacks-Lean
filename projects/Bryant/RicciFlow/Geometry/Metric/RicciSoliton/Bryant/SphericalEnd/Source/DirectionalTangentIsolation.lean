/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FiniteWindowIsolation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.DilatedTangent
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstExitScales

/-! # Tangent uniqueness from detection on earlier dilations

First-exit scales turn a single round tangent into long intervals of close physical
dilations. The rigidity input only needs information on dilations toward the ancient end.
-/
noncomputable section
open Set Filter Function MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped NNReal ENNReal Topology
namespace BryantBlueprint.SphericalEnd
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (x : F.Slice t)
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))

/-- A uniform window cost on the original scales passes to their prescribed tangent. -/
theorem windowDistance_le_of_eventual_cost (hI : Iic (t : ℝ) ⊆ I)
    {c : ℕ → ℝ≥0} [∀ n, NeZero (c n)] (V : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (hv : F.IsTangentFlowAlong t x V c) {T : ℝ} (hT : 0 < T) {δ : ℝ≥0∞}
    (he : ∀ᶠ n in atTop, F.tangentDistance t x Q (c n) T ≤ δ) :
    modelWindowDistance V Q T ≤ δ := by
  have ha := (hv.2.1 T hT).add (tendsto_const_nhds (x := δ))
  rw [zero_add] at ha
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ha
  exact he.mono fun n hn => (modelWindowDistance_le_via_blowdown F t x hI V Q (c n) T).trans
    (add_le_add le_rfl hn)

private def CloseAt (T : ℝ) (δ : ℝ≥0∞) (r : ℝ) : Prop :=
  ∀ (c : ℝ≥0) (_ : NeZero c), (c : ℝ) = r → F.tangentDistance t x Q c T < δ

/-- Exact round scaling controls a whole fixed multiplicative interval of original
physical dilations around every sufficiently accurate stage of the seed. -/
private theorem seed_good_intervals (hI : Iic (t : ℝ) ⊆ I) (hQ : IsRoundShrinkingCylinder Q)
    (htan : F.IsTangentFlowAtInfinity t x Q) {T : ℝ} (hT : 0 < T) {δ : ℝ≥0∞} (hδ : 0 < δ)
    (n : ℕ) : ∃ᶠ b in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc b (((n : ℝ)+2)*b), CloseAt F t x Q T δ s := by
  obtain ⟨c,hc,hz,ht⟩ := htan
  let := hc
  have hcpos (k : ℕ) : 0 < (c k : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne _))
  have hlim : Tendsto (fun k => (c k : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz,.of_forall hcpos⟩
  let L : ℝ≥0 := (n:ℝ≥0)+2
  have hε := ENNReal.Tendsto.const_mul (ht.2.1 T hT) (Or.inr (ENNReal.coe_ne_top (r := L)))
  rw [mul_zero] at hε
  apply hlim.frequently
  apply Eventually.frequently
  filter_upwards [hε.eventually_lt_const hδ] with k hk s hs y hy heq
  let := hy
  let a := y/(c k)
  let : NeZero a := ⟨div_ne_zero (NeZero.ne y) (NeZero.ne _)⟩
  have hid : a*c k = y := div_mul_cancel₀ _ (NeZero.ne _)
  have ha : (1:ℝ) ≤ a := by
    change 1 ≤ (y:ℝ)/(c k : ℝ)
    exact (one_le_div (hcpos k)).mpr (heq ▸ hs.1)
  have hbound : a ≤ L := by
    apply (div_le_iff₀ (show 0 < c k from NNReal.coe_pos.mp (hcpos k))).mpr
    change (y : ℝ) ≤ (L : ℝ)*(c k : ℝ)
    simpa only [L,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_ofNat,heq] using hs.2
  have hdepth : T/(a:ℝ)^2 ≤ T :=
    div_le_self hT.le (one_le_pow₀ ha)
  have hco := tangentDistance_round_mul F t x hI hQ (c k) a T
  have hcoy : F.tangentDistance t x Q y T =
      (a : ℝ≥0∞) * F.tangentDistance t x Q (c k) (T / (a : ℝ)^2) := by
    simpa only [hid] using hco
  rw [hcoy]
  apply lt_of_le_of_lt _ hk
  exact mul_le_mul' (by exact_mod_cast hbound) (tangentDistance_mono_depth F t x hI Q _ hdepth)

/-- Suppose a property of tangents is detected near the seed in one finite
measured window, and a tangent possessing the property at every sufficiently
early dilation is the round model. Then every tangent of the pole is round.
The scale selection only requires rigidity starting from the ancient direction. -/
theorem tangentAtInfinity_isometric_of_past_dilations
    (hI : Iic (t : ℝ) ⊆ I) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (hQ : IsRoundShrinkingCylinder Q) (htan : F.IsTangentFlowAtInfinity t x Q)
    (G : MetricFlowPair.{u} (Iic (0 : ℝ)) → Prop) {T : ℝ} (hT : 0 < T)
    {δ : ℝ≥0∞} (hδ : 0 < δ)
    (hnear : ∀ V, F.IsTangentFlowAtInfinity t x V → modelWindowDistance V Q T ≤ δ → G V)
    (hpast : ∀ V, F.IsTangentFlowAtInfinity t x V →
      (∀ (a : ℝ≥0) (_ : NeZero a), (a : ℝ) ≤ 1 / 2 → G (dilatedPast V a)) →
        Nonempty (V.AEIsometry Q)) :
    ∀ V, F.IsTangentFlowAtInfinity t x V → Nonempty (V.AEIsometry Q) := by
  let good := CloseAt F t x Q T δ
  have detect {c : ℕ → ℝ≥0} [∀ n, NeZero (c n)] {V : MetricFlowPair.{u} (Iic (0 : ℝ))}
      (hv : F.IsTangentFlowAlong t x V c) (hz : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0))
      (hg : ∀ a : ℝ, 0 < a → a ≤ 1/2 → ∀ᶠ n in atTop, good (a*(c n : ℝ))) :
      Nonempty (V.AEIsometry Q) := by
    apply hpast V ⟨c,fun _ => inferInstance,hz,hv⟩
    intro a ha ha₁
    let := ha
    have ht := tangentAlong_dilatedPast F t x hI hv a
    have hz' : Tendsto (fun n => ((a*c n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
      simpa only [NNReal.coe_mul,mul_zero] using hz.const_mul (a:ℝ)
    apply hnear _ ⟨_,fun _ => inferInstance,hz',ht⟩
    apply windowDistance_le_of_eventual_cost F t x Q hI _ ht hT
    exact (hg a (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne _))) ha₁).mono
      fun n hn => (hn _ inferInstance (NNReal.coe_mul ..)).le
  have hall : ∀ᶠ r in 𝓝[>] (0 : ℝ), good r := by
    by_contra hb
    obtain ⟨r,hz,hr,hsmall⟩ := exists_first_exit_above_good_scales good (not_eventually.mp hb)
      (seed_good_intervals F t x Q hI hQ htan hT hδ)
    let l (i : ℕ) : ℝ≥0 := ⟨r i,(hr i).1.le⟩
    let : ∀ i, NeZero (l i) := fun i => ⟨NNReal.coe_ne_zero.mp (hr i).1.ne'⟩
    obtain ⟨σ,hσ,V,_,_,hv⟩ := exists_concentrated_tangent_subsequence F t hI hH x l
    let : ∀ n, NeZero ((l ∘ σ) n) := fun n => (inferInstance : NeZero (l (σ n)))
    have hlim := hz.comp hσ.tendsto_atTop
    obtain ⟨e⟩ := detect hv hlim (fun a ha h => hσ.tendsto_atTop.eventually (hsmall a ha h))
    have hcost := (hv.2.1 T hT).congr fun i =>
      tangentDistance_eq_of_measured_isometry F t x V Q (l (σ i)) e T
    obtain ⟨i,hi⟩ := (hcost.eventually_lt_const hδ).exists
    apply (hr (σ i)).2
    intro y _ hy
    have hident : y = l (σ i) := NNReal.eq hy
    simpa only [hident] using hi
  rintro V ⟨c,hc,hz,hv⟩
  let := hc
  apply detect hv hz
  intro a ha _
  have hlim : Tendsto (fun n => a*(c n : ℝ)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using hz.const_mul a,.of_forall fun n => mul_pos ha
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne (c n))))⟩
  exact hlim.eventually hall

end BryantBlueprint.SphericalEnd
