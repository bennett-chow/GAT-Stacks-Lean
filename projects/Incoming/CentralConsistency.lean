/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the outgoing central comparison.
-/
import CentralBounds
import RicciFlow.Analysis.Elliptic.UniformGrid

/-! # The central implicit grid uses its own regular values

Start the positive-time comparison at the first node past a small
positive time. At that node use the affine lower estimate and the
prescribed-flow upper estimate. No approximating trajectory is needed.
-/

open Set Filter Real
open scoped Topology

namespace MMPCheck

variable {X : Type*} {F : ℝ × X → ℝ} {B C T b : ℝ} {n : ℕ}

/-- Control the difference at any early node using the continuous lower
clock and the uniform trace of the prescribed flow. -/
theorem central_near_zero (n : ℕ) (B C : ℝ)
    (trace : TendstoUniformly (fun s x => F (s, x)) (fun x => F (0, x)) (𝓝[>] 0))
    {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Ioo 0 r, ∀ x : X, ∀ z : ℝ,
      F (0, x) - s * B + lowerClock n C s ≤ z →
      z ≤ F (s, x) + 2 * n * s → |z - F (s, x)| ≤ ε := by
  have h₀ : Tendsto (fun s => lowerClock n C s - s * B) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun s => lowerClock n C s - s * B) :=
      (continuous_lowerClock n C).sub (continuous_id'.mul continuous_const)
    simpa only [lowerClock_zero, zero_mul, sub_zero] using
      (h.tendsto 0).mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have h₁ : Tendsto (fun s : ℝ => 2 * (n : ℝ) * s) (𝓝[>] 0) (𝓝 0) := by
    have hz : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using hz.const_mul (2 * (n : ℝ))
  have h₂ := Metric.tendstoUniformly_iff.mp trace _ (half_pos he)
  obtain ⟨r, hr, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((h₀.eventually (lt_mem_nhds (neg_lt_zero.mpr (half_pos he)))).and
      ((h₁.eventually (gt_mem_nhds he)).and h₂))
  refine ⟨r, hr, ?_⟩
  intro s hs x z hlo hup
  obtain ⟨l, h, tr⟩ := sub hs
  have eq := tr x
  rw [Real.dist_eq] at eq
  rw [abs_le]
  constructor <;> linarith only [l, h, abs_lt.mp eq, hlo, hup]

variable [TopologicalSpace X]

/-- Compact-uniform convergence at the fixed final time. The node bounds
are the conclusions of central_grid_bounds. The regular step uses local
disk equations for these same nodes on the chosen common open. -/
theorem central_grid_comparison {D : ℝ × X → ℝ} {ℓ : X → ℝ} {M : ℝ}
    (n : ℕ) (B C : ℝ) (hT : 0 < T) (hb : T < b)
    (reg : Complex.HasRegularTimes b F D)
    (bound : ∀ s ∈ Ico 0 b, ∀ x, |F (s, x)| ≤ M)
    (trace : TendstoUniformly (fun s x => F (s, x)) (fun x => F (0, x)) (𝓝[>] 0))
    (pole : Continuous ℓ) (neg : ∀ x, ℓ x ≤ 0) (compact : ∀ r, IsCompact {x | r ≤ ℓ x})
    {K : Set X} (hk : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {N : ℕ} {s : ℕ → ℝ} {u : ℕ → X → ℝ},
      s 0 = 0 → s N = T → (∀ j < N, s j < s (j + 1) ∧ s (j + 1) - s j < δ) →
      (∀ j ≤ N, Continuous (u j)) →
      (∀ j ≤ N, ∀ x, F (0, x) - s j * B + lowerClock n C (s j) ≤ u j x ∧
        u j x ≤ F (s j, x) + 2 * n * s j) →
      (∀ k ≤ N, ∀ j ∈ Ico k N, Complex.HasRegularTimeStep n b (s k) (s j) (s (j + 1))
        F D ℓ (u j) (u (j + 1))) →
      ∀ x ∈ K, |u N x - F (T, x)| ≤ ε := by
  obtain ⟨r, hr, early⟩ := central_near_zero n B C trace (half_pos he)
  obtain ⟨l, hl, hs⟩ := exists_between (lt_min hT hr)
  have hlT := (lt_min_iff.mp hs).1
  have hlr := (lt_min_iff.mp hs).2
  have h₀ := hT.trans hb
  let f := fun s => s * B - lowerClock n C s
  have cf : Continuous f := (continuous_id'.mul continuous_const).sub (continuous_lowerClock n C)
  obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) cf.continuousOn
  let L := M + |f z| + 2 * n * T
  have hpos : 0 ≤ 2 * (n : ℝ) * T := by positivity
  have big : M ≤ L := by unfold L; linarith only [abs_nonneg (f z), hpos]
  have bnd (t) (ht : t ∈ Ioo 0 b) (x : X) : |F (t, x)| ≤ L :=
    (bound t ⟨ht.1.le, ht.2⟩ x).trans big
  obtain ⟨h, hh, cmp⟩ := reg.grid_error bnd pole neg compact hk hl hb h₀ n (half_pos he)
  refine ⟨min h (r - l), lt_min hh (sub_pos.mpr hlr), ?_⟩
  intro N s u start stop fine cont est step
  have mono := (strictMonoOn_Iic_of_lt_succ (fun j hj => (fine j hj).1)).monotoneOn
  have times (j) (hj : j ≤ N) : s j ∈ Icc 0 T := by
    constructor
    · rw [← start]
      exact mono (Nat.zero_le N) hj (Nat.zero_le j)
    rw [← stop]
    exact mono hj (mem_Iic.mpr le_rfl) hj
  obtain ⟨k, hkN, lo, hi⟩ := exists_node_in_Ico
    (show s 0 < l by rwa [start]) (show l ≤ s N by rw [stop]; exact hlT.le)
    (fun j hj => (lt_min_iff.mp (fine j hj).2).2)
  have init (x) := early (s k) ⟨hl.trans_le lo, by linarith only [hi]⟩ x (u k x)
    (est k hkN x).1 (est k hkN x).2
  have regular : Complex.IsRegularGrid n b L F D ℓ (N - k)
      (fun j => s (k + j)) (fun j => u (k + j)) := by
    refine ⟨fun j hj => cont (k + j) (by omega), ?_, ?_⟩
    · intro j hj x
      have le : k + j ≤ N := by omega
      have ts := times (k + j) le
      obtain ⟨low, up⟩ := est (k + j) le x
      have bot := (abs_le.mp (bound 0 ⟨le_rfl, h₀⟩ x)).1
      have top := (abs_le.mp (bound _ ⟨ts.1, ts.2.trans_lt hb⟩ x)).2
      have hlow := (hz ts).trans (le_abs_self (f z))
      have hup := mul_le_mul_of_nonneg_left ts.2 (by positivity : 0 ≤ 2 * (n : ℝ))
      change |u (k + j) x| ≤ L
      rw [abs_le]
      unfold L
      change s (k + j) * B - lowerClock n C (s (k + j)) ≤ |f z| at hlow
      constructor
      · linarith only [hpos, low, bot, hlow]
      linarith only [abs_nonneg (f z), top, up, hup]
    intro j hj
    exact step k hkN (k + j) ⟨by omega, by omega⟩
  have last := cmp regular lo (by rw [Nat.add_sub_of_le hkN, stop])
    (fun j hj => by
      have hstep := fine (k + j) (by omega)
      exact ⟨hstep.1, (lt_min_iff.mp hstep.2).1⟩) (half_pos he).le init
  simpa only [Nat.add_sub_of_le hkN, stop, add_halves] using last

end MMPCheck
