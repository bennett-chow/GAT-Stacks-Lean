/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRegularConcentration
import Mathlib.Topology.ContinuousMap.Compact

/-! # The terminal dual distance from moving distance tests -/
noncomputable section
open Filter Set
open scoped Topology
namespace DifferentialGeometry.PDE.RicciFlow
variable {X : Type*} [MetricSpace X]

/-- The dual distance for the given set of terminal evaluations. -/
def nativeHeatGap (Y : Set (X → ℝ)) (x y : X) : ℝ :=
  sSup (insert 0 {r : ℝ | ∃ f ∈ Y, dist (f x) (f y) = r})

variable [CompactSpace X]

/-- Proper distances are only used on regular pairs. The proper comparison
for a fixed test and the moving test at a fixed center are separate limits. -/
def nativeHeatDistanceContract (G : Set X) : Prop :=
  Dense G → ∀ (a T : ℝ) (d : ℝ → G → G → ℝ)
    (Y : ℝ → Set (X → ℝ)) (H : ℝ → G → X → ℝ), a < T →
    (∀ t ∈ Ioo a T, ∀ z, H t z ∈ Y t) →
    (∀ t ∈ Ioo a T, ∀ z, d t z z = 0 ∧ ∀ w, 0 ≤ d t z w) →
    (∀ s ∈ Ioo a T, ∀ f ∈ Y s, LipschitzWith 1 f ∧ ∀ x y : G, ∃ v : ℝ → ℝ,
      Tendsto v (𝓝[<] T) (𝓝 (dist (f x) (f y))) ∧ ∀ᶠ t in 𝓝[<] T, v t ≤ d t x y) →
    (∀ x y : G, Tendsto (fun t => H t x y - d t x y) (𝓝[<] T) (𝓝 0)) →
    ∃ J : X → C(X, ℝ), LipschitzWith 1 J ∧
      (∀ x y, J x y = dist (J x) (J y)) ∧
      (∀ x y : G, Tendsto (fun t => d t x y) (𝓝[<] T) (𝓝 (dist (J x) (J y)))) ∧
      (∀ s ∈ Ioo a T, ∀ f ∈ Y s, ∀ x y, dist (f x) (f y) ≤ dist (J x) (J y)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T, ∀ x, ∃ z : G,
        ∀ y, |H t z y - dist (J x) (J y)| ≤ ε) ∧
      TendstoUniformly (fun t (p : X × X) => nativeHeatGap (Y t) p.1 p.2)
        (fun p => dist (J p.1) (J p.2)) (𝓝[<] T)

omit [MetricSpace X] [CompactSpace X] in
private lemma gap_upper {Y : Set (X → ℝ)} {x y : X} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ f ∈ Y, dist (f x) (f y) ≤ b) : nativeHeatGap Y x y ≤ b := by
  apply csSup_le (insert_nonempty _ _)
  rintro r (rfl | ⟨f, hf, rfl⟩)
  · exact hb
  · exact h f hf

omit [CompactSpace X] in
private lemma gap_bounds {Y : Set (X → ℝ)} (h : ∀ f ∈ Y, LipschitzWith 1 f) (x y : X) :
    0 ≤ nativeHeatGap Y x y ∧ nativeHeatGap Y x y ≤ dist x y ∧
    ∀ f ∈ Y, dist (f x) (f y) ≤ nativeHeatGap Y x y := by
  have hb (f) (hf : f ∈ Y) : dist (f x) (f y) ≤ dist x y := by
    simpa using (h f hf).dist_le_mul x y
  have hbd : BddAbove (insert 0 {r : ℝ | ∃ f ∈ Y, dist (f x) (f y) = r}) := by
    refine ⟨dist x y, ?_⟩
    rintro r (rfl | ⟨f, hf, rfl⟩)
    · exact dist_nonneg
    · exact hb f hf
  exact ⟨le_csSup hbd (mem_insert _ _), gap_upper dist_nonneg hb,
    fun f hf => le_csSup hbd (Or.inr ⟨f, hf, rfl⟩)⟩

private lemma gap_profiles {Y : Set (X → ℝ)} (h : ∀ f ∈ Y, LipschitzWith 1 f) :
    ∃ J : X → C(X, ℝ), LipschitzWith 1 J ∧ (∀ x y, J x y = dist (J x) (J y)) ∧
      ∀ x y, dist (J x) (J y) = nativeHeatGap Y x y := by
  let δ := nativeHeatGap Y
  have hb := gap_bounds h
  have ht (x y z : X) : δ x z ≤ δ x y + δ y z := by
    refine gap_upper (add_nonneg (hb x y).1 (hb y z).1) ?_
    intro f hf
    exact (dist_triangle (f x) (f y) (f z)).trans
      (add_le_add ((hb x y).2.2 f hf) ((hb y z).2.2 f hf))
  have hs (x y : X) : δ x y ≤ δ y x := by
    refine gap_upper (hb y x).1 fun f hf => ?_
    rw [dist_comm]
    exact (hb y x).2.2 f hf
  have hd (x y z : X) : dist (δ x z) (δ y z) ≤ δ x y := by
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨sub_le_iff_le_add.mpr (ht x y z),
      (sub_le_iff_le_add.mpr (ht y x z)).trans (hs y x)⟩
  have hl (x : X) : LipschitzWith 1 (δ x) := by
    refine LipschitzWith.mk_one fun y z => ?_
    rw [le_antisymm (hs x y) (hs y x), le_antisymm (hs x z) (hs z x)]
    exact (hd y z x).trans (hb y z).2.1
  let J (x : X) : C(X, ℝ) := ⟨δ x, (hl x).continuous⟩
  have he (x y : X) : dist (J x) (J y) = δ x y := by
    refine le_antisymm ((ContinuousMap.dist_le (hb x y).1).mpr (hd x y)) ?_
    have he' : dist (δ x y) (δ y y) ≤ dist (J x) (J y) :=
      ContinuousMap.dist_apply_le_dist (f := J x) (g := J y) y
    have hz : δ y y = 0 := le_antisymm ((hb y y).2.1.trans (dist_self _).le) (hb y y).1
    rwa [Real.dist_eq, hz, sub_zero, abs_of_nonneg (hb x y).1] at he'
  exact ⟨J, LipschitzWith.mk_one fun x y => (he x y).le.trans (hb x y).2.1,
    fun x y => (he x y).symm, he⟩

omit [CompactSpace X] in
private lemma pair_limit {G : Set X} {a T : ℝ} (ha : a < T) (d : ℝ → G → G → ℝ)
    (H : ℝ → G → X → ℝ) {U : Set (X → ℝ)}
    (hu : ∀ f ∈ U, LipschitzWith 1 f) (hh : ∀ s ∈ Ioo a T, ∀ z, H s z ∈ U)
    (h0 : ∀ t ∈ Ioo a T, ∀ z, d t z z = 0 ∧ ∀ w, 0 ≤ d t z w)
    (hv : ∀ f ∈ U, ∀ x y : G, ∃ v : ℝ → ℝ,
      Tendsto v (𝓝[<] T) (𝓝 (dist (f x) (f y))) ∧ ∀ᶠ t in 𝓝[<] T, v t ≤ d t x y)
    (hm : ∀ x y : G, Tendsto (fun t => H t x y - d t x y) (𝓝[<] T) (𝓝 0))
    (x y : G) : Tendsto (fun t => d t x y) (𝓝[<] T) (𝓝 (nativeHeatGap U x y)) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    by_cases h : r < 0
    · filter_upwards [Ioo_mem_nhdsLT ha] with t ht
      exact h.trans_le ((h0 t ht x).2 y)
    have htest : ∃ f ∈ U, r < dist (f x) (f y) := by
      by_contra! he
      exact hr.not_ge (gap_upper (le_of_not_gt h) he)
    obtain ⟨f, hf, he⟩ := htest
    obtain ⟨v, hlim, hb⟩ := hv f hf x y
    filter_upwards [hlim.eventually (lt_mem_nhds he), hb] with t hlt hle
    exact hlt.trans_le hle
  · intro r hr
    have hlim : Tendsto (fun t => (H t x x - d t x x) - (H t x y - d t x y))
        (𝓝[<] T) (𝓝 0) := by simpa using (hm x x).sub (hm x y)
    filter_upwards [Ioo_mem_nhdsLT ha,
      hlim.eventually (gt_mem_nhds (sub_pos.mpr hr))] with t ht he
    have hb' := (gap_bounds hu x y).2.2 (H t x) (hh t ht x)
    rw [dist_comm, Real.dist_eq] at hb'
    linarith only [le_trans (le_abs_self _) hb', he, (h0 t ht x).1]

private lemma oriented_profiles {G : Set X} (hG : Dense G) {a T : ℝ} (ha : a < T)
    (J : X → C(X, ℝ)) (hJ : LipschitzWith 1 J) (H : ℝ → G → X → ℝ)
    (hh : ∀ t ∈ Ioo a T, ∀ z, LipschitzWith 1 (H t z))
    (hu : ∀ z w : G, Tendsto (fun t => H t z w) (𝓝[<] T) (𝓝 (dist (J z) (J w))))
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in 𝓝[<] T, ∀ x, ∃ z : G,
      ∀ y, |H t z y - dist (J x) (J y)| ≤ ε := by
  have he : 0 < ε / 4 := by positivity
  obtain ⟨N, hN⟩ := (isCompact_univ : IsCompact (univ : Set X)).elim_finite_subcover
    (fun z : G => Metric.ball (z : X) (ε / 4)) (fun _ => Metric.isOpen_ball)
    (fun x _ => by
      obtain ⟨z, hz, hx⟩ := Metric.mem_closure_iff.mp (hG x) _ he
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, hx⟩)
  have net (x : X) : ∃ z : G, z ∈ N ∧ dist x (z : X) < ε / 4 := by
    obtain ⟨z, hz, hx⟩ := mem_iUnion₂.mp (hN (mem_univ x))
    exact ⟨z, hz, Metric.mem_ball.mp hx⟩
  have hall : ∀ᶠ t in 𝓝[<] T, ∀ z ∈ N, ∀ w ∈ N,
      dist (H t z w) (dist (J z) (J w)) < ε / 4 := by
    refine (eventually_all_finset N).mpr fun z _ => (eventually_all_finset N).mpr fun w _ => ?_
    exact Metric.tendsto_nhds.mp (hu z w) _ he
  filter_upwards [Ioo_mem_nhdsLT ha, hall] with t ht hall'
  intro x
  obtain ⟨z, hz, hx⟩ := net x
  refine ⟨z, fun y => ?_⟩
  obtain ⟨w, hw, hy⟩ := net y
  have h1 : dist (H t z y) (H t z w) ≤ dist y (w : X) := by
    simpa using (hh t ht z).dist_le_mul y w
  have h2 : dist (J x) (J z) ≤ dist x (z : X) := by simpa using hJ.dist_le_mul x z
  have h3 : dist (J y) (J w) ≤ dist y (w : X) := by simpa using hJ.dist_le_mul y w
  have h4 := abs_dist_sub_le (J x) (J z) (J y)
  have h5 := abs_dist_sub_le (J y) (J w) (J z)
  rw [dist_comm (J y), dist_comm (J w)] at h5
  have h6 := hall' z hz w hw
  rw [Real.dist_eq] at h1 h6
  rw [abs_le] at h1 h4 h5 ⊢
  rw [abs_lt] at h6
  constructor <;> linarith only [hx, hy, h1, h2, h3, h4, h5, h6]

/-- The same profiles recover both the proper distances and the dual limit.
The orienting center can be selected before the second endpoint. -/
theorem native_heat_distance (G : Set X) : nativeHeatDistanceContract G := by
  intro hG a T d Y H ha hY h0 hv hm
  let U := {f : X → ℝ | ∃ s ∈ Ioo a T, f ∈ Y s}
  have hu : ∀ f ∈ U, LipschitzWith 1 f := by
    rintro f ⟨s, hs, hf⟩
    exact (hv s hs f hf).1
  obtain ⟨J, hJ, hj, he⟩ := gap_profiles hu
  have hd (x y : G) : Tendsto (fun t => d t x y) (𝓝[<] T) (𝓝 (dist (J x) (J y))) := by
    rw [he]
    refine pair_limit ha d H hu (fun s hs z => ⟨s, hs, hY s hs z⟩) h0 ?_ hm x y
    rintro f ⟨s, hs, hf⟩
    exact (hv s hs f hf).2
  have hb (s) (hs : s ∈ Ioo a T) (f) (hf : f ∈ Y s) (x y : X) :
      dist (f x) (f y) ≤ dist (J x) (J y) := by
    rw [he]
    exact (gap_bounds hu x y).2.2 f ⟨s, hs, hf⟩
  have hp := oriented_profiles hG ha J hJ H (fun t ht z => (hv t ht _ (hY t ht z)).1)
    (fun z w => by simpa only [sub_add_cancel, zero_add] using (hm z w).add (hd z w))
  refine ⟨J, hJ, hj, hd, hb, hp, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Ioo_mem_nhdsLT ha, hp (ε / 4) (by positivity)] with t ht ht'
  rintro ⟨x, y⟩
  obtain ⟨z, hz⟩ := ht' x
  have hx := hz x
  rw [dist_self, sub_zero] at hx
  have he' := gap_upper dist_nonneg (fun f hf => hb t ht f hf x y)
  have hlow := (gap_bounds (Y := Y t) (fun f hf => (hv t ht f hf).1) x y).2.2 _ (hY t ht z)
  rw [dist_comm, Real.dist_eq] at hlow
  change dist (dist (J x) (J y)) (nativeHeatGap (Y t) x y) < ε
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr he')]
  linarith only [le_trans (le_abs_self _) hlow, (abs_le.mp (hz y)).1,
    (abs_le.mp hx).2, hε]

end DifferentialGeometry.PDE.RicciFlow
end
