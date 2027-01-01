import RicciFlow.VolumeDichotomy.HighPowerEstimates
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Compact

/-! # Uniform high-power estimates from the three normalized scalar limits -/
open Filter Set Topology
namespace RicciFlow.VolumeDichotomy

/-- The 3/8 margin persists in every limit, including T or S tending to infinity. -/
theorem normalizedHighPowerH_limit_lower {S T L R : ℕ → ℝ} {H : ℝ}
    (hS : ∀ n, 4 ≤ S n) (hT : ∀ n, 4 ≤ T n)
    (hL : Tendsto L atTop (𝓝 0)) (hR : Tendsto R atTop (𝓝 1))
    (hH : Tendsto (fun n => normalizedHighPowerH (T n) (S n) (L n) (R n)) atTop (𝓝 H)) :
    3 / 8 ≤ H := by
  have h := hR.eventually (lt_mem_nhds (by norm_num : (1/4:ℝ) < 1))
  have hlow : Tendsto (fun n => 3/8 - 2*|L n| - (1-R n)/2) atTop (𝓝 (3/8)) := by
    convert ((tendsto_const_nhds.sub (hL.abs.const_mul 2)).sub
      ((tendsto_const_nhds.sub hR).div_const 2)) using 1
    norm_num
  apply le_of_tendsto_of_tendsto hlow hH
  filter_upwards [h] with n hn
  exact normalizedHighPowerH_lower (hS n) (hT n) le_rfl (d := 1 - R n) (by linarith) (by linarith)

/-- Sequential form of the compactness argument in (high-power). A common bound
and the two limiting sign conditions give the cutoffs in the manuscript's order. -/
theorem highPowerReaction_along_bounded_data {X : Type*} {l : Filter X} [l.IsCountablyGenerated]
    (D H G : X → ℝ) {B : ℝ} (hb : ∀ᶠ x in l, |D x| ≤ B ∧ |H x| ≤ B ∧ |G x| ≤ B)
    (hlim : ∀ (x : ℕ → X), Tendsto x atTop l → ∀ d h g : ℝ,
      Tendsto (D ∘ x) atTop (𝓝 d) → Tendsto (H ∘ x) atTop (𝓝 h) →
      Tendsto (G ∘ x) atTop (𝓝 g) → d ≤ 0 ∧ (d = 0 → 3/8 ≤ h ∧ g = 0)) :
    ∃ p₀ C : ℝ, 0 < p₀ ∧ 0 < C ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ →
      ∀ᶠ x in l, highPowerReaction p (D x) (H x) (G x) ≤ -p/8 ∧
        |highPowerReaction p (D x) (H x) (G x)| ≤ C := by
  let F (x : X) : ℝ × ℝ × ℝ := (D x, H x, G x)
  let K := {z | MapClusterPt z l F}
  let box := (Icc (-B) B) ×ˢ (Icc (-B) B) ×ˢ (Icc (-B) B)
  have hc : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hbox : ∀ᶠ x in l, F x ∈ box :=
    hb.mono fun x hx => ⟨abs_le.mp hx.1, abs_le.mp hx.2.1, abs_le.mp hx.2.2⟩
  have hK : IsCompact K := hc.of_isClosed_subset isClosed_setOfPred_clusterPt
    (fun _ h => hc.isClosed.mem_of_mapClusterPt h hbox)
  have hF : Tendsto F l (𝓝ˢ K) := hc.tendsto_nhdsSet_of_mapClusterPt hbox (fun _ _ h => h)
  have hproperties (z : ℝ × ℝ × ℝ) (hz : z ∈ K) :
      z.1 ≤ 0 ∧ (z.1 = 0 → 3/8 ≤ z.2.1 ∧ z.2.2 = 0) := by
    obtain ⟨x, hFx, hx⟩ := MapClusterPt.exists_seq_tendsto hz
    change Tendsto (fun n => (D (x n), H (x n), G (x n))) atTop (𝓝 z) at hFx
    exact hlim x hx _ _ _ ((continuous_fst.tendsto z).comp hFx)
      (((continuous_fst.comp continuous_snd).tendsto z).comp hFx)
      (((continuous_snd.comp continuous_snd).tendsto z).comp hFx)
  obtain ⟨p₀, C, hp₀, hC, hend⟩ := highPowerReaction_near_compact_limits hK Prod.fst
    (fun z => z.2.1) (fun z => z.2.2) continuous_fst (continuous_fst.comp continuous_snd)
    (continuous_snd.comp continuous_snd) (fun z hz => (hproperties z hz).1)
    (fun z hz => (hproperties z hz).2)
  exact ⟨p₀, C, hp₀, hC, fun p hp hp' => hF.eventually (hend p hp hp')⟩

end RicciFlow.VolumeDichotomy
