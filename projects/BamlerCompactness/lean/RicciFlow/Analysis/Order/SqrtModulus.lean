/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Order.CountableDiscontinuities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
/-! # Countable discontinuities from a one-sided square-root modulus -/
open Set Filter
open scoped Topology
namespace Real
private lemma sqrtModulus_le_linear {H k h : ℝ} (hH : 0 ≤ H) (hk : 0 < k) (hh : 0 ≤ h) :
    Real.sqrt (H * h) ≤ k * h + H / (4 * k) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have he : (4 * k) * (H / (4 * k)) = H := mul_div_cancel₀ _ (by positivity)
  have heh := congrArg (fun x : ℝ => x * h) he
  nlinarith [sq_nonneg (k * h - H / (4 * k))]
/-- The future infimum envelope after adding a linear function. -/
noncomputable def forwardSqrtEnvelope {I : Set ℝ} (f : I → ℝ) (k : ℝ) (t : I) : ℝ :=
  sInf ((fun s : I => f s + k * s) '' {s : I | t ≤ s})
private lemma forwardSqrtEnvelope_set_nonempty {I : Set ℝ} (f : I → ℝ) (k : ℝ) (t : I) :
    ((fun s : I => f s + k * s) '' {s : I | t ≤ s}).Nonempty :=
  ⟨_,⟨t,by exact le_refl t,rfl⟩⟩
private lemma forwardSqrtEnvelope_lower_bound {I : Set ℝ} (f : I → ℝ) {H k : ℝ}
    (hH : 0 ≤ H) (hk : 0 < k)
    (hmod : ∀ s t : I, s ≤ t → f s ≤ f t + Real.sqrt (H * ((t : ℝ) - s)))
    (t : I) :
    ∀ y ∈ ((fun s : I => f s + k * s) '' {s : I | t ≤ s}),
      f t + k * t - H / (4 * k) ≤ y := by
  rintro y ⟨s,hts,rfl⟩
  have hm := hmod t s hts
  have hs := sqrtModulus_le_linear hH hk (sub_nonneg.mpr hts)
  linarith
/-- The monotone envelope approximates f plus the linear function with error H/(4k). -/
lemma forwardSqrtEnvelope_bounds {I : Set ℝ} (f : I → ℝ) {H k : ℝ}
    (hH : 0 ≤ H) (hk : 0 < k)
    (hmod : ∀ s t : I, s ≤ t → f s ≤ f t + Real.sqrt (H * ((t : ℝ) - s)))
    (t : I) :
    f t + k * t - H / (4 * k) ≤ forwardSqrtEnvelope f k t ∧
      forwardSqrtEnvelope f k t ≤ f t + k * t := by
  have hlo := forwardSqrtEnvelope_lower_bound f hH hk hmod t
  exact ⟨le_csInf (forwardSqrtEnvelope_set_nonempty f k t) hlo,
    csInf_le ⟨_,hlo⟩ ⟨t,by exact le_refl t,rfl⟩⟩
/-- The future envelope is monotone on any original real time subset. -/
lemma forwardSqrtEnvelope_monotone {I : Set ℝ} (f : I → ℝ) {H k : ℝ}
    (hH : 0 ≤ H) (hk : 0 < k)
    (hmod : ∀ s t : I, s ≤ t → f s ≤ f t + Real.sqrt (H * ((t : ℝ) - s))) :
    Monotone (forwardSqrtEnvelope f k) := by
  intro s t hst
  apply le_csInf (forwardSqrtEnvelope_set_nonempty f k t)
  rintro y ⟨q,htq,rfl⟩
  exact csInf_le ⟨_,forwardSqrtEnvelope_lower_bound f hH hk hmod s⟩ ⟨q,hst.trans htq,rfl⟩
end Real
namespace Real
/-- A square-root one-sided modulus gives countably many discontinuities on
any real subset, via uniform approximation by monotone envelopes minus linear functions. -/
theorem countable_not_continuousAt_of_sqrt_modulus {I : Set ℝ} (f : I → ℝ)
    {H : ℝ} (hH : 0 ≤ H)
    (hmod : ∀ s t : I, s ≤ t → f s ≤ f t + Real.sqrt (H * ((t : ℝ) - s))) :
    {t | ¬ ContinuousAt f t}.Countable := by
  let M (n : ℕ) := forwardSqrtEnvelope f ((n : ℝ) + 1)
  have hM (n : ℕ) : Monotone (M n) := forwardSqrtEnvelope_monotone f hH (by positivity) hmod
  have hcount : (⋃ n : ℕ, {t | ¬ ContinuousAt (M n) t}).Countable :=
    Set.countable_iUnion (fun n => (hM n).countable_not_continuousAt_subtype_real)
  apply hcount.mono
  intro t ht
  by_contra houtside
  apply ht
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (H / ε)
  let k : ℝ := (n : ℝ) + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hsmall : H / (4 * k) < ε / 4 := by
    apply (div_lt_iff₀ (by positivity : 0 < 4 * k)).mpr
    have hn' : H < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
    dsimp [k]
    nlinarith
  have hmc : ContinuousAt (M n) t := by
    by_contra hbad
    exact houtside (mem_iUnion.mpr ⟨n,hbad⟩)
  let g : I → ℝ := fun x => M n x - k * x
  have hgc : ContinuousAt g t := hmc.sub
    (continuous_const.mul continuous_subtype_val).continuousAt
  have hdist (x : I) : dist (f x) (g x) ≤ H / (4 * k) := by
    have hb := forwardSqrtEnvelope_bounds f hH hk hmod x
    change f x + k * x - H / (4 * k) ≤ M n x ∧ M n x ≤ f x + k * x at hb
    rw [Real.dist_eq,abs_of_nonneg (show 0 ≤ f x - g x by dsimp [g]; linarith)]
    dsimp [g]
    linarith
  obtain ⟨δ,hδ,hg⟩ := Metric.continuousAt_iff.mp hgc (ε / 2) (half_pos hε)
  refine ⟨δ,hδ,?_⟩
  intro x hx
  have hh := hg hx
  have htri := (dist_triangle (f x) (g x) (f t)).trans
    (add_le_add le_rfl (dist_triangle (g x) (g t) (f t)))
  rw [dist_comm (g t) (f t)] at htri
  linarith [hdist x,hdist t]
end Real

namespace Real
/-- Pointwise limits retain the common one-sided square-root modulus and therefore
have at most countably many discontinuities on the original real time subset. -/
theorem countable_not_continuousAt_of_tendsto_sqrt_modulus {I : Set ℝ}
    (f : ℕ → I → ℝ) (D : I → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hmod : ∀ n, ∀ s t : I, s ≤ t →
      f n s ≤ f n t + Real.sqrt (H * ((t : ℝ) - s)))
    (hlim : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (D t))) :
    {t | ¬ ContinuousAt D t}.Countable := by
  apply countable_not_continuousAt_of_sqrt_modulus D hH
  intro s t hst
  exact le_of_tendsto_of_tendsto (hlim s) ((hlim t).add tendsto_const_nhds)
    (Filter.Eventually.of_forall (fun n => hmod n s t hst))
end Real
