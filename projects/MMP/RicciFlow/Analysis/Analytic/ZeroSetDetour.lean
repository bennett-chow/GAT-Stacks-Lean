/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Normed.Module.CountableDetour
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactness.Lindelof

/-!
# Quantitative complex-line detours from analytic equations

The identity principle gives a discrete, hence countable, zero set on a
preconnected region when an analytic function is nonzero at one point.
This supplies the obstacle set for short two-segment detours around common
analytic zeros; the two endpoints may use different nonvanishing equations.
-/

open Set Filter Topology

/-- An analytic function nonzero at one point has countably many zeros on a
preconnected region in a second-countable normed field. -/
theorem AnalyticOnNhd.countable_zeroSet_of_ne
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SecondCountableTopology 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {U : Set 𝕜} {f : 𝕜 → E}
    (hf : AnalyticOnNhd 𝕜 f U) (hU : IsPreconnected U)
    {a : 𝕜} (ha : a ∈ U) (hne : f a ≠ 0) : {z ∈ U | f z = 0}.Countable := by
  have he := (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected hU).resolve_left
    (fun h ↦ hne (h ha))
  have hd : IsDiscrete ({z | f z = 0} ∩ U) := isDiscrete_of_codiscreteWithin he
  have hc : ({z | f z = 0} ∩ U).Countable :=
    IsLindelof.of_coe.countable_of_isDiscrete hd
  simpa only [inter_comm, ofPred_and, ofPred_mem_eq] using hc

/-- Common analytic zeros on a complex line admit arbitrarily short polygonal detours
inside the original open convex region. -/
theorem Complex.exists_segment_detour_avoiding_common_zeros
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set ℂ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (f : ι → ℂ → E) (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U)
    (hna : ∃ i, f i a ≠ 0) (hnb : ∃ i, f i b ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ U \ {w | ∀ i, f i w = 0},
      segment ℝ a z ⊆ U \ {w | ∀ i, f i w = 0} ∧
      segment ℝ z b ⊆ U \ {w | ∀ i, f i w = 0} ∧
      dist a z + dist z b < dist a b + ε := by
  obtain ⟨i, hi⟩ := hna
  obtain ⟨j, hj⟩ := hnb
  let s : Set ℂ := {z ∈ U | ∀ k, f k z = 0}
  have hs : s.Countable := by
    apply Set.Countable.mono (s₂ := {z ∈ U | f i z = 0})
      (fun _ hz ↦ ⟨hz.1, hz.2 i⟩)
    exact (hf i).countable_zeroSet_of_ne hconv.isPreconnected ha hi
  have hdim : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have h := hs.exists_segment_detour hdim hU hconv
    (a := a) (b := b) ⟨ha, fun h ↦ hi (h.2 i)⟩ ⟨hb, fun h ↦ hj (h.2 j)⟩ hε
  have he : U \ s = U \ {w | ∀ k, f k w = 0} := by
    ext z
    simp only [s, Set.mem_sdiff, mem_ofPred_eq]
    tauto
  rwa [he] at h

/-- Common analytic zero sets admit arbitrarily short detours in the original complex normed
space. Countability is needed only on the complex line through the endpoints. -/
theorem Complex.exists_segment_detour_avoiding_analytic_zeros
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    (f : ι → E → F) (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    {a b : E} (ha : a ∈ U) (hb : b ∈ U)
    (hna : ∃ i, f i a ≠ 0) (hnb : ∃ i, f i b ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ U \ {w | ∀ i, f i w = 0},
      segment ℝ a z ⊆ U \ {w | ∀ i, f i w = 0} ∧
      segment ℝ z b ⊆ U \ {w | ∀ i, f i w = 0} ∧
      dist a z + dist z b < dist a b + ε := by
  have ha' : a ∈ U \ {w | ∀ i, f i w = 0} :=
    ⟨ha, fun h ↦ hna.elim (fun i hi ↦ hi (h i))⟩
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨a, ha', by simpa using ha', by simpa using ha', by simpa using hε⟩
  let L : ℂ →ᵃ[ℝ] E :=
    (((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (b - a)).restrictScalars ℝ).toAffineMap +
      AffineMap.const ℝ ℂ a
  have hL (t : ℂ) : L t = t • (b - a) + a := rfl
  have hL0 : L 0 = a := by simp [hL]
  have hL1 : L 1 = b := by simp [hL]
  have hLa : AnalyticOnNhd ℂ L (L ⁻¹' U) := by
    change AnalyticOnNhd ℂ (fun t : ℂ ↦ t • (b - a) + a) _
    fun_prop
  have hLo : IsOpen (L ⁻¹' U) := hU.preimage (by
    change Continuous (fun t : ℂ ↦ t • (b - a) + a)
    fun_prop)
  have hn : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  obtain ⟨t, ht, hleft, hright, hlen⟩ :=
    Complex.exists_segment_detour_avoiding_common_zeros hLo (hconv.affine_preimage L)
      (fun i ↦ f i ∘ L) (fun i ↦ (hf i).comp hLa (fun _ h ↦ h))
      (a := 0) (b := 1) (by simpa [hL0] using ha) (by simpa [hL1] using hb)
      (by simpa [hL0] using hna) (by simpa [hL1] using hnb) (div_pos hε hn)
  have hsegment (x y : ℂ)
      (hxy : segment ℝ x y ⊆ L ⁻¹' U \ {w | ∀ i, (f i ∘ L) w = 0}) :
      segment ℝ (L x) (L y) ⊆ U \ {w | ∀ i, f i w = 0} := by
    rw [← image_segment]
    rintro q ⟨r, hr, rfl⟩
    exact hxy hr
  have hd (x y : ℂ) : dist (L x) (L y) = dist x y * ‖b - a‖ := by
    simp only [dist_eq_norm, hL, add_sub_add_right_eq_sub, ← sub_smul, norm_smul]
  refine ⟨L t, ht, ?_, ?_, ?_⟩
  · simpa only [hL0] using hsegment 0 t hleft
  · simpa only [hL1] using hsegment t 1 hright
  rw [← hL0, ← hL1, hd, hd, hd]
  have h := mul_lt_mul_of_pos_right hlen hn
  simpa only [add_mul, div_mul_cancel₀ _ hn.ne'] using h
