import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.Pointed
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Realizing all pairwise limiting distances of chosen compact parameterizations in a GH limit. -/
noncomputable section
open Set Filter Metric
open scoped Topology NNReal ENNReal
namespace Metric

/-- Compact parameterized neighborhoods with a common Lipschitz bound have an actual
limit map on the same parameter set. All prescribed pairwise limits hold for this map,
and the original covered metric ball remains covered. -/
theorem TendstoPointedGromovHausdorff.exists_realizing_parameter_map
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] {o : ∀ i, X i}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] {p : Y}
    (hlim : TendstoPointedGromovHausdorff X o p)
    {K : Type*} [MetricSpace K] [CompactSpace K] (z₀ : K) (f : ∀ i, K → X i)
    (hf : ∀ i, f i z₀ = o i) {C : ℝ≥0} (hlip : ∀ i, LipschitzWith C (f i))
    {A ρ : ℝ} (hA : ∀ i z, dist (f i z) (o i) ≤ A) (hρ : 0 < ρ)
    (hcov : ∀ i, ball (o i) ρ ⊆ range (f i)) (D : K → K → ℝ≥0∞)
    (hD : ∀ a b, Tendsto (fun i => edist (f i a) (f i b)) atTop (𝓝 (D a b))) :
    ∃ F : K → Y, F z₀ = p ∧ LipschitzWith C F ∧ (∀ a b, edist (F a) (F b) = D a b) ∧
      ball p ρ ⊆ range F := by
  classical
  let : Nonempty K := ⟨z₀⟩
  let R := A + ρ + 2
  have hA₀ : 0 ≤ A := dist_nonneg.trans (hA 0 z₀)
  have hR : 0 < R := by dsimp [R]; linarith
  let δ (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hδ (n) : 0 < δ n := by dsimp [δ]; positivity
  have hδ₁ (n) : δ n ≤ 1 := by
    dsimp [δ]; exact div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hδ₀ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have happ (n : ℕ) : ∃ i ≥ n, ∃ a : ball (o i) R → Y,
      a ⟨o i, mem_ball_self hR⟩ = p ∧
      (∀ z w, |dist (a z) (a w) - dist z w| ≤ δ n) ∧
      ∀ y ∈ ball p (R - δ n), ∃ z, dist (a z) y ≤ δ n :=
    ((eventually_ge_atTop n).and (hlim R hR _ (hδ n))).exists
  choose k hk a ha hd hdense using happ
  have hkTop : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  let b (n : ℕ) (z : K) : ball (o (k n)) R :=
    ⟨f (k n) z, (hA _ _).trans_lt (by dsimp [R]; linarith)⟩
  let F (n : ℕ) (z : K) := a n (b n z)
  have hb (n) : F n z₀ = p := by
    have he : b n z₀ = ⟨o (k n), mem_ball_self hR⟩ := Subtype.ext (hf _)
    exact (congrArg (a n) he).trans (ha n)
  have he (n z w) : |dist (F n z) (F n w) - dist (f (k n) z) (f (k n) w)| ≤ δ n :=
    hd n (b n z) (b n w)
  have hu (n z w) : dist (F n z) (F n w) ≤ C * dist z w + δ n := by
    linarith [(abs_le.mp (he n z w)).2, (hlip (k n)).dist_le_mul z w]
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hδU := hδ₀.mono_left hU
  have hc (z : K) : ∃ y : Y, Tendsto (fun n => F n z) U (𝓝 y) := by
    have hbounded : ∀ n, F n z ∈ closedBall p (A + 1) := by
      intro n
      have hh := (abs_le.mp (he n z z₀)).2
      rw [hb, hf] at hh
      change dist _ _ ≤ A + 1
      linarith [hA (k n) z, hδ₁ n]
    have hmem : ∀ᶠ n in (U : Filter ℕ), F n z ∈ closedBall p (A + 1) :=
      Filter.Eventually.of_forall hbounded
    obtain ⟨y, _, hy⟩ := (isCompact_closedBall p (A + 1)).ultrafilter_le_nhds'
      (U.map fun n => F n z) hmem
    exact ⟨y, hy⟩
  choose T hT using hc
  have hlipT : LipschitzWith C T := LipschitzWith.of_dist_le_mul fun z w => by
    have hh := le_of_tendsto_of_tendsto ((hT z).dist (hT w))
      (hδU.const_add (C * dist z w)) (Eventually.of_forall fun n => hu n z w)
    simpa only [add_zero] using hh
  refine ⟨T, tendsto_nhds_unique (hT z₀) (by simpa only [hb] using
    (tendsto_const_nhds (f := (U : Filter ℕ)) (x := p))), hlipT, ?_, ?_⟩
  · intro z w
    have hh : Tendsto (fun n => dist (f (k n) z) (f (k n) w)) U (𝓝 (dist (T z) (T w))) := by
      apply ((hT z).dist (hT w)).congr_dist
      apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hδU
      rw [Real.dist_eq]; exact he n z w
    have hED : Tendsto (fun n => edist (f (k n) z) (f (k n) w)) U (𝓝 (edist (T z) (T w))) := by
      simpa only [edist_dist, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp hh
    exact tendsto_nhds_unique hED (((hD z w).comp hkTop).mono_left hU)
  · intro y hy
    have hyt : dist y p < ρ := hy
    have hv : ∀ᶠ n in atTop, ∃ z, dist (F n z) y ≤ δ n := by
      have hsmall : Tendsto (fun n => 2 * δ n) atTop (𝓝 0) := by simpa using hδ₀.const_mul 2
      filter_upwards [hsmall.eventually_lt_const (sub_pos.mpr hyt)] with n hn
      obtain ⟨v, hv⟩ := hdense n y (show y ∈ ball p (R - δ n) from by
        change dist y p < A + ρ + 2 - δ n
        linarith [hδ₁ n])
      have hh := (abs_le.mp (hd n v ⟨_, mem_ball_self hR⟩)).1
      rw [ha] at hh
      change -(δ n) ≤ dist (a n v) p - dist (v : X (k n)) (o (k n)) at hh
      have hvr : v.val ∈ ball (o (k n)) ρ := by
        change dist (v : X (k n)) (o (k n)) < ρ
        linarith [dist_triangle (a n v) y p]
      obtain ⟨z, hz⟩ := hcov _ hvr
      exact ⟨z, (congrArg (fun v' => dist (a n v') y) (Subtype.ext hz : b n z = v)).le.trans hv⟩
    let z (n : ℕ) := Classical.epsilon (fun z : K => dist (F n z) y ≤ δ n)
    have hzi : ∀ᶠ n in (U : Filter ℕ), dist (F n (z n)) y ≤ δ n :=
      hU (hv.mono fun _ hi => Classical.epsilon_spec hi)
    let w := (U.map z).lim
    have hw' : Tendsto z U (𝓝 w) := (U.map z).le_nhds_lim
    have hh : Tendsto (fun n => dist w (z n)) U (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := w)).dist hw'
    refine ⟨w, dist_le_zero.mp ?_⟩
    have hh' := le_of_tendsto_of_tendsto ((hT w).dist (tendsto_const_nhds (x := y)))
      (((hh.const_mul (C : ℝ)).add hδU).add hδU) (by
        filter_upwards [hzi] with n hn
        exact (dist_triangle _ (F n (z n)) _).trans (add_le_add (hu n w (z n)) hn))
    simpa using hh'

end Metric
