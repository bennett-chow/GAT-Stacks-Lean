import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Simultaneous vanishing volume-drop windows at a prescribed sequence of tangent scales. -/
noncomputable section
open Set Filter
open scoped Topology
namespace DifferentialGeometry.FourManifold

/-- For bounded monotone source profiles one can retain a subsequence of any given
shrinking scales. On a single source subsequence, each increasingly wide window has
eventually small variation. Both its width and its tolerance are specified before taking
the source diagonal. -/
theorem exists_pinched_windows_at_prescribed_scales (P : ℕ → ℝ → ℝ)
    (hm : ∀ i, MonotoneOn (P i) (Ioi 0)) {B : ℝ}
    (hb : ∀ i r, 0 < r → r ≤ 1 → P i r ∈ Icc 0 B)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hr₀ : Tendsto r atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ α : ℕ → ℕ, StrictMono α ∧ ∃ e : ℕ → ℝ,
      Tendsto e atTop (𝓝 0) ∧ ∀ i, r (α i) ≤ 1 ∧ ∀ᶠ k in atTop,
        P (φ k) (((i:ℝ)+1)*r (α i)) - P (φ k) (r (α i)/((i:ℝ)+1)) ≤ e i := by
  let L (i : ℕ) := (i:ℝ)+1
  let s (i : ℕ) := 1 / L i
  have hL (i : ℕ) : 1 ≤ L i := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hp (i : ℕ) : 0 < L i := zero_lt_one.trans_le (hL i)
  have hs (i : ℕ) : 0 < s i := one_div_pos.mpr (hp i)
  have hs₁ (i : ℕ) : s i ≤ 1 := (div_le_one (hp i)).mpr (hL i)
  have hs₀ : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsA : Antitone s := fun i j hij => one_div_le_one_div_of_le (hp i)
    (by dsimp [L]; gcongr)
  obtain ⟨F,hF,φ,hφ,H⟩ := (isCompact_pi_infinite (fun _ : ℕ =>
    (isCompact_Icc : IsCompact (Icc (0:ℝ) B)))).tendsto_subseq
    (fun k i => hb k (s i) (hs i) (hs₁ i))
  have hconv i : Tendsto (fun k => P (φ k) (s i)) atTop (𝓝 (F i)) :=
    (tendsto_pi_nhds.mp H) i
  have hanti : Antitone F := fun i j hij => le_of_tendsto_of_tendsto' (hconv j) (hconv i)
    (fun k => hm (φ k) (hs j) (hs i) (hsA hij))
  have hlim := tendsto_atTop_ciInf hanti (show BddBelow (range F) from
    ⟨0,fun _ ⟨i,hi⟩ => hi ▸ (hF i).1⟩)
  have hscale (i : ℕ) : ∀ᶠ k in atTop, L i * r k ≤ s i := by
    have h := (hr₀.const_mul (L i)).eventually_lt_const (show L i * 0 < s i by simpa using hs i)
    exact h.mono fun _ h' => h'.le
  obtain ⟨α,hα,hfit⟩ := extraction_forall_of_eventually hscale
  have hbot i : ∃ j : ℕ, i ≤ j ∧ s j ≤ r (α i) / L i :=
    ((eventually_ge_atTop i).and
      ((hs₀.eventually_lt_const (div_pos (hr _) (hp i))).mono fun _ h => h.le)).exists
  choose j hj hlow using hbot
  have hjtop : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  let e (i : ℕ) := F i - F (j i) + s i
  have hzero : Tendsto e atTop (𝓝 0) := by
    simpa only [e,Function.comp_apply,sub_self,zero_add] using (hlim.sub (hlim.comp hjtop)).add hs₀
  refine ⟨φ,hφ,α,hα,e,hzero,?_⟩
  intro i
  have hscale' : r (α i) ≤ L i * r (α i) := le_mul_of_one_le_left (hr _).le (hL i)
  refine ⟨hscale'.trans ((hfit i).trans (hs₁ i)),?_⟩
  have hnear := ((hconv i).sub (hconv (j i))).eventually_lt_const 
    (show F i - F (j i) < e i from lt_add_of_pos_right _ (hs i))
  filter_upwards [hnear] with k hk
  exact (sub_le_sub (hm _ (mul_pos (hp i) (hr _)) (hs i) (hfit i))
    (hm _ (hs _) (div_pos (hr _) (hp i)) (hlow i))).trans hk.le

end DifferentialGeometry.FourManifold
