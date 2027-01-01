/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.FiniteDimensional.Coercivity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Detecting the axis from Ricci and the energy on compact cylinder patches

The only unit vectors in the kernel of cylinder Ricci are the two signed
axial vectors. These lemmas turn this observation into uniform convergence on
a connected compact patch for the gradients of approximating potentials.
-/

open Set Filter Metric
open scoped Topology
noncomputable section
namespace BryantBlueprint.SphericalEnd

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {K : Set X} {G R : ℕ → X → ((E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ)}
  {g r : X → ((E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ)} {v : ℕ → X → E × ℝ}

private theorem tendsto_eval {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : ℕ → A →L[ℝ] B} {x : ℕ → A}
    {L : A →L[ℝ] B} {a : A} (hf : Tendsto f atTop (𝓝 L)) (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n => f n (x n)) atTop (𝓝 (L a)) :=
  isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp (hf.prodMk_nhds hx)

private theorem bounded_of_energy (hK : IsCompact K) (hg : ContinuousOn g K)
    (hp : ∀ x ∈ K, ∀ w, w ≠ 0 → 0 < g x w w)
    (hG : TendstoUniformlyOn G g atTop K)
    (hE : TendstoUniformlyOn (fun n x => G n x (v n x) (v n x)) (fun _ => 1) atTop K) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K, ‖v n x‖ ≤ B := by
  obtain ⟨C, hC, hc⟩ := hg.exists_uniform_bilin_quadratic_bounds hK hp
  have hCp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hδ : 0 < C⁻¹ / 2 := by positivity
  refine ⟨4 * C + 1, ?_⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff (F := G)).mp hG _ hδ,
    Metric.tendstoUniformlyOn_iff.mp hE 1 zero_lt_one] with n hn he
  intro x hx
  let w := v n x
  have hdiff := (g x - G n x).le_opNorm₂ w w
  have hm : ‖g x - G n x‖ ≤ C⁻¹ / 2 := by
    exact (dist_eq_norm (g x) (G n x)) ▸ (hn x hx).le
  have hd : (g x w w - G n x w w) ≤ (C⁻¹ / 2) * ‖w‖ ^ 2 := by
    calc _ ≤ ‖(g x - G n x) w w‖ := le_abs_self _
         _ ≤ ‖g x - G n x‖ * ‖w‖ * ‖w‖ := hdiff
         _ ≤ _ := by simpa only [pow_two, mul_assoc] using
             mul_le_mul_of_nonneg_right hm (sq_nonneg ‖w‖)
  have henergy : G n x w w < 2 := by
    have hh := he x hx
    rw [Real.dist_eq, abs_lt] at hh
    linarith
  have hsmall : C⁻¹ * ‖w‖ ^ 2 ≤ 4 := by nlinarith [(hc x hx w).1]
  have hsq : ‖w‖ ^ 2 ≤ 4 * C := by
    rwa [← div_eq_inv_mul, div_le_iff₀ hCp] at hsmall
  change ‖w‖ ≤ 4 * C + 1
  nlinarith [sq_nonneg (‖w‖ - 1)]

private theorem axis_alternatives (hK : IsCompact K) (hg : ContinuousOn g K)
    (hp : ∀ x ∈ K, ∀ w, w ≠ 0 → 0 < g x w w) (hr : ContinuousOn r K)
    (hgax : ∀ x ∈ K, ∀ t : ℝ, g x (0, t) (0, t) = t ^ 2)
    (hk : ∀ x ∈ K, ∀ w, r x w = 0 → w.1 = 0)
    (hG : TendstoUniformlyOn G g atTop K) (hR : TendstoUniformlyOn R r atTop K)
    (hE : TendstoUniformlyOn (fun n x => G n x (v n x) (v n x)) (fun _ => 1) atTop K)
    (hker : TendstoUniformlyOn (fun n x => R n x (v n x)) (fun _ => 0) atTop K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, dist (v n x) (0, 1) < ε ∨ dist (v n x) (0, -1) < ε := by
  obtain ⟨B, hB⟩ := bounded_of_energy hK hg hp hG hE
  by_contra h
  have hbad (i : ℕ) : ∃ n ≥ i, ∃ x ∈ K, ε ≤ dist (v n x) (0, 1) ∧
      ε ≤ dist (v n x) (0, -1) := by
    by_contra! hn
    apply h
    filter_upwards [eventually_ge_atTop i] with n hni x hx
    exact or_iff_not_imp_left.mpr fun h' => hn n hni x hx (not_lt.mp h')
  choose n hn x hx hd using hbad
  have hn' := tendsto_atTop_mono hn tendsto_id
  let Q := fun i => (x i, v (n i) (x i))
  have hQ : ∀ᶠ i in atTop, Q i ∈ K ×ˢ closedBall (0 : E × ℝ) B := by
    filter_upwards [hn'.eventually hB] with i hi
    exact ⟨hx i, by simpa using hi _ (hx i)⟩
  obtain ⟨⟨a, w⟩, haw, σ, hσ, hlim⟩ := (hK.prod (isCompact_closedBall _ _)).tendsto_subseq'
    hQ.frequently
  have ha := haw.1
  have hxs : Tendsto (x ∘ σ) atTop (𝓝[K] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim.fst_nhds, Eventually.of_forall fun i => hx _⟩
  have hvs : Tendsto (fun i => v (n (σ i)) (x (σ i))) atTop (𝓝 w) := hlim.snd_nhds
  have hnσ := hn'.comp hσ.tendsto_atTop
  have hgl := (hG.seq_tendstoUniformlyOn _ hnσ).tendsto_comp (hg a ha) hxs
  have hrl := (hR.seq_tendstoUniformlyOn _ hnσ).tendsto_comp (hr a ha) hxs
  have hel := (hE.seq_tendstoUniformlyOn _ hnσ).tendsto_comp continuousWithinAt_const hxs
  have hkl := (hker.seq_tendstoUniformlyOn _ hnσ).tendsto_comp continuousWithinAt_const hxs
  have heq : g a w w = 1 := tendsto_nhds_unique (tendsto_eval (tendsto_eval hgl hvs) hvs) hel
  have hkill : r a w = 0 := tendsto_nhds_unique (tendsto_eval hrl hvs) hkl
  rcases w with ⟨u, t⟩
  have hu := hk a ha (u, t) hkill
  change u = 0 at hu
  subst u
  rw [hgax a ha] at heq
  have ht : t = 1 ∨ t = -1 := by
    have hf : (t - 1) * (t + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hf with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases ht with rfl | rfl
  · have hh := (hvs.dist tendsto_const_nhds).eventually_lt_const
      (by simpa using hε : dist ((0, (1 : ℝ)) : E × ℝ) (0, 1) < ε)
    obtain ⟨i, hi⟩ := hh.exists
    exact (hd (σ i)).1.not_gt hi
  · have hh := (hvs.dist tendsto_const_nhds).eventually_lt_const
      (by simpa using hε : dist ((0, (-1 : ℝ)) : E × ℝ) (0, -1) < ε)
    obtain ⟨i, hi⟩ := hh.exists
    exact (hd (σ i)).2.not_gt hi

/-- On a connected compact cylinder patch, the two possible signs cannot
alternate in space. Along one subsequence the same sign works everywhere. -/
theorem exists_uniform_signed_axis (hK : IsCompact K) (hconn : IsPreconnected K)
    {o : X} (ho : o ∈ K) (hg : ContinuousOn g K)
    (hp : ∀ x ∈ K, ∀ w, w ≠ 0 → 0 < g x w w) (hr : ContinuousOn r K)
    (hgax : ∀ x ∈ K, ∀ t : ℝ, g x (0, t) (0, t) = t ^ 2)
    (hk : ∀ x ∈ K, ∀ w, r x w = 0 → w.1 = 0)
    (hG : TendstoUniformlyOn G g atTop K) (hR : TendstoUniformlyOn R r atTop K)
    (hv : ∀ n, ContinuousOn (v n) K)
    (hE : TendstoUniformlyOn (fun n x => G n x (v n x) (v n x)) (fun _ => 1) atTop K)
    (hker : TendstoUniformlyOn (fun n x => R n x (v n x)) (fun _ => 0) atTop K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ t : ℝ, (t = 1 ∨ t = -1) ∧
      TendstoUniformlyOn (fun n => v (σ n)) (fun _ => (0, t)) atTop K := by
  let u : E × ℝ := (0, 1)
  let w : E × ℝ := (0, -1)
  have hd : dist u w = 2 := by norm_num [u, w, Prod.dist_eq, Real.dist_eq]
  have both {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
      ∀ᶠ n in atTop, ((∀ x ∈ K, v n x ∈ ball u δ) ∨ (∀ x ∈ K, v n x ∈ ball w δ)) := by
    filter_upwards [axis_alternatives hK hg hp hr hgax hk hG hR hE hker hδ] with n hn
    have hi := hconn.image (v n) (hv n)
    have sub : v n '' K ⊆ ball u δ ∪ ball w δ := by
      rintro _ ⟨x, hx, rfl⟩
      exact hn x hx
    have d : Disjoint (ball u δ) (ball w δ) := ball_disjoint_ball (hd ▸ (by linarith))
    by_cases h₀ : (v n '' K ∩ ball u δ).Nonempty
    · exact Or.inl fun x hx => hi.subset_left_of_subset_union isOpen_ball isOpen_ball d sub h₀
        ⟨x, hx, rfl⟩
    · refine Or.inr fun x hx => (sub ⟨x, hx, rfl⟩).resolve_left ?_
      exact fun h' => h₀ ⟨_, ⟨x, hx, rfl⟩, h'⟩
  have disj : Disjoint (ball u 1) (ball w 1) := ball_disjoint_ball (by rw [hd]; norm_num)
  by_cases H : ∃ᶠ n in atTop, v n o ∈ ball u 1
  · obtain ⟨σ, hσ, hs⟩ := extraction_of_frequently_atTop H
    refine ⟨σ, hσ, 1, Or.inl rfl, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
    intro ε hε
    let δ := min ε 1
    have hδ : 0 < δ := lt_min hε zero_lt_one
    filter_upwards [hσ.tendsto_atTop.eventually (both hδ (min_le_right ..))] with n hn
    rcases hn with hu | hw
    · intro x hx
      rw [dist_comm]
      exact (hu x hx : dist (v (σ n) x) u < δ).trans_le (min_le_left ..)
    · exact False.elim (Set.disjoint_left.mp disj (hs n)
        (ball_subset_ball (min_le_right ..) (hw o ho)))
  · have he := not_frequently.mp H
    refine ⟨id, strictMono_id, -1, Or.inr rfl, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
    intro ε hε
    let δ := min ε 1
    have hδ : 0 < δ := lt_min hε zero_lt_one
    filter_upwards [he, both hδ (min_le_right ..)] with n hn hh
    rcases hh with hu | hw
    · exact False.elim (hn (ball_subset_ball (min_le_right ..) (hu o ho)))
    · intro x hx
      rw [dist_comm]
      exact (hw x hx : dist (v n x) w < δ).trans_le (min_le_left ..)

end BryantBlueprint.SphericalEnd
