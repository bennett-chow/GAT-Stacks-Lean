import RicciFlow.CheegerNaber2015.CodimensionTwo.LimitCoordinates.PointedParameters

/-! Uniform subsequential limits of bounded maps with a vanishing additive Lipschitz error. -/
noncomputable section
open Metric Filter Set
open scoped Topology NNReal
namespace Metric

/-- Additive Lipschitz control with error tending to zero gives uniform
compactness on a compact parameter space, even for discontinuous GH maps. -/
theorem exists_tendstoUniformly_subseq_of_additive_lipschitz
    {K Y : Type*} [MetricSpace K] [CompactSpace K] [MetricSpace Y] [ProperSpace Y]
    (f : ℕ → K → Y) (y : Y) {A : ℝ} (hA : ∀ i x, dist (f i x) y ≤ A)
    {C : ℝ≥0} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ i x z, dist (f i x) (f i z) ≤ C * dist x z + δ i) :
    ∃ (σ : ℕ → ℕ) (F : K → Y), StrictMono σ ∧ LipschitzWith C F ∧
      TendstoUniformly (fun i => f (σ i)) F atTop := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hδU := hδ.mono_left hU
  have hc (x : K) : ∃ z : Y, Tendsto (fun i => f i x) U (𝓝 z) := by
    have hm : ∀ᶠ i in (U : Filter ℕ), f i x ∈ closedBall y A :=
      Eventually.of_forall fun i => hA i x
    obtain ⟨z, _, hz⟩ := (isCompact_closedBall y A).ultrafilter_le_nhds' (U.map fun i => f i x) hm
    exact ⟨z, hz⟩
  choose F hF using hc
  have hLip : LipschitzWith C F := LipschitzWith.of_dist_le_mul fun x z => by
    have hh := le_of_tendsto_of_tendsto ((hF x).dist (hF z)) (hδU.const_add (C * dist x z))
      (Eventually.of_forall fun i => h i x z)
    simpa only [add_zero] using hh
  have huni (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in (U : Filter ℕ), ∀ x, dist (f i x) (F x) < ε := by
    by_contra! hbad
    obtain ⟨_, x₀, _⟩ := hbad.exists
    let : Nonempty K := ⟨x₀⟩
    let x (j : ℕ) : K := Classical.epsilon (fun x => ε ≤ dist (f j x) (F x))
    have hbadx : ∀ᶠ j in (U : Filter ℕ), ε ≤ dist (f j (x j)) (F (x j)) :=
      hbad.mono (fun j hj => Classical.epsilon_spec hj)
    let z := (U.map x).lim
    have hx : Tendsto x U (𝓝 z) := (U.map x).le_nhds_lim
    have hr : Tendsto (fun j => dist (x j) z) U (𝓝 0) := by
      simpa using hx.dist (tendsto_const_nhds (x := z))
    have hfar : ∀ᶠ j in (U : Filter ℕ),
        ε ≤ (C * dist (x j) z + δ j) + dist (f j z) (F z) + C * dist (x j) z := by
      filter_upwards [hbadx] with j hj
      calc
        ε ≤ dist (f j (x j)) (F (x j)) := hj
        _ ≤ dist (f j (x j)) (f j z) + dist (f j z) (F z) + dist (F z) (F (x j)) :=
          dist_triangle4 _ _ _ _
        _ ≤ _ := by rw [dist_comm (F z)]; gcongr; exacts [h j (x j) z, hLip.dist_le_mul _ _]
    have hz : Tendsto (fun j => dist (f j z) (F z)) U (𝓝 0) := by
      simpa using (hF z).dist (tendsto_const_nhds (x := F z))
    have hh := ge_of_tendsto
      (((hr.const_mul (C:ℝ)).add hδU).add hz |>.add (hr.const_mul (C:ℝ))) hfar
    exact hε.not_ge (by simpa using hh)
  let u (j : ℕ) := 1 / ((j : ℝ) + 1)
  have hu (j : ℕ) : 0 < u j := by dsimp [u]; positivity
  have hu0 : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨σ, hσ, hs⟩ := extraction_forall_of_frequently (fun j =>
    ((huni _ (hu j)).frequently.filter_mono hU))
  refine ⟨σ, F, hσ, hLip, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [hu0.eventually_lt_const hε] with j hj
  exact fun x => by rw [dist_comm]; exact (hs j x).trans hj

end Metric
