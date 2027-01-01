import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linter.Lint
import Mathlib.Tactic.LinearCombination

/-!
# When dN is a scalar multiple of dP

A connected open parameter domain suffices. The hypotheses in the final
dichotomy include immersion, unit length and orthogonality.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/

noncomputable section
open Function Filter Module
open scoped Topology RealInnerProductSpace

namespace UmbilicPatch

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P N : E → V} {f : E → ℝ} {p : E} {U : Set E}

theorem directional (hN : ContDiffAt ℝ 2 N p) (x y : E) :
    fderiv ℝ (fun q => fderiv ℝ N q y) p x = fderiv ℝ (fderiv ℝ N) p x y := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ N) p := hN.fderiv_right (by norm_num)
  rw [((h1.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) y p)).fderiv]
  simp

theorem differentiate (hP : ContDiffAt ℝ 2 P p) (hN : ContDiffAt ℝ 2 N p)
    (hf : DifferentiableAt ℝ f p)
    (h : ∀ᶠ q in 𝓝 p, ∀ y, fderiv ℝ N q y = f q • fderiv ℝ P q y) (x y : E) :
    fderiv ℝ (fderiv ℝ N) p x y =
      f p • fderiv ℝ (fderiv ℝ P) p x y + fderiv ℝ f p x • fderiv ℝ P p y := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ P) p := hP.fderiv_right (by norm_num)
  have hd := (h1.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) y p)
  have e : (fun q => fderiv ℝ N q y) =ᶠ[𝓝 p] fun q => f q • fderiv ℝ P q y :=
    h.mono fun _ hq => hq y
  rw [← directional hN, ((hf.hasFDerivAt.smul hd).congr_of_eventuallyEq e).fderiv]
  simp

theorem symmetry (hP : ContDiffAt ℝ 2 P p) (hN : ContDiffAt ℝ 2 N p)
    (hf : DifferentiableAt ℝ f p) (hi : Injective (fderiv ℝ P p))
    (h : ∀ᶠ q in 𝓝 p, ∀ y, fderiv ℝ N q y = f q • fderiv ℝ P q y) (x y : E) :
    fderiv ℝ f p x • y = fderiv ℝ f p y • x := by
  have e := hN.isSymmSndFDerivAt (by simp) x y
  rw [differentiate hP hN hf h, differentiate hP hN hf h,
    hP.isSymmSndFDerivAt (by simp) x y] at e
  apply hi
  rw [map_smul, map_smul]
  exact add_left_cancel e

theorem independent {α : E → ℝ} {x y : E} (hi : LinearIndependent ℝ ![x,y])
    (h : α x • y = α y • x) : α x = 0 := by
  obtain ⟨hy,hxy⟩ := linearIndependent_fin2.mp hi
  change y ≠ 0 at hy
  change ∀ a : ℝ, a • y ≠ x at hxy
  by_cases hn : α y = 0
  · rw [hn, zero_smul] at h
    exact (smul_eq_zero.mp h).resolve_right hy
  · apply False.elim
    apply hxy ((α y)⁻¹ * α x)
    rw [mul_smul, h, inv_smul_smul₀ hn]

theorem vanishing (hd : 1 < finrank ℝ E) (hP : ContDiffAt ℝ 2 P p)
    (hN : ContDiffAt ℝ 2 N p) (hf : DifferentiableAt ℝ f p)
    (hi : Injective (fderiv ℝ P p))
    (h : ∀ᶠ q in 𝓝 p, ∀ y, fderiv ℝ N q y = f q • fderiv ℝ P q y) :
    fderiv ℝ f p = 0 := by
  ext x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨y,hy⟩ := exists_linearIndependent_pair_of_one_lt_finrank hd hx
  exact independent (α := fderiv ℝ f p) hy (symmetry hP hN hf hi h x y)

theorem line_example (x y : ℝ) :
    fderiv ℝ (fun t : ℝ => t) 0 x • y = fderiv ℝ (fun t : ℝ => t) 0 y • x ∧
    fderiv ℝ (fun t : ℝ => t) 0 (1 : ℝ) ≠ 0 := by
  simp [mul_comm]

section Connected

variable (ho : IsOpen U) (hc : IsPreconnected U)
    (hP : ∀ p ∈ U, ContDiffAt ℝ 2 P p) (hN : ∀ p ∈ U, ContDiffAt ℝ 2 N p)

include ho hc hP hN

theorem constant (hd : 1 < finrank ℝ E) (hf : DifferentiableOn ℝ f U)
    (hi : ∀ p ∈ U, Injective (fderiv ℝ P p))
    (h : ∀ q ∈ U, ∀ y, fderiv ℝ N q y = f q • fderiv ℝ P q y) :
    ∃ k, ∀ p ∈ U, f p = k := by
  apply ho.exists_is_const_of_fderiv_eq_zero hc hf
  intro p hp
  exact vanishing hd (hP p hp) (hN p hp) (hf.differentiableAt (ho.mem_nhds hp))
    (hi p hp) (Filter.eventually_of_mem (ho.mem_nhds hp) fun q hq => h q hq)

theorem fixed_vector {k : ℝ}
    (h : ∀ q ∈ U, ∀ y, fderiv ℝ N q y = k • fderiv ℝ P q y) :
    ∃ b : V, ∀ p ∈ U, N p - k • P p = b := by
  have hp : DifferentiableOn ℝ P U := fun p u =>
    ((hP p u).differentiableAt (by norm_num)).differentiableWithinAt
  have hn : DifferentiableOn ℝ N U := fun p u =>
    ((hN p u).differentiableAt (by norm_num)).differentiableWithinAt
  apply ho.exists_is_const_of_fderiv_eq_zero hc (hn.sub (hp.const_smul k))
  intro p u
  have dp := hp.differentiableAt (ho.mem_nhds u)
  have dn := hn.differentiableAt (ho.mem_nhds u)
  rw [fderiv_sub dn (dp.const_smul k), fderiv_const_smul dp k]
  change _ = (0 : E →L[ℝ] V)
  rw [sub_eq_zero]
  ext y
  exact h p u y

omit hN in
theorem height {b : V} (h : ∀ p ∈ U, ∀ y, ⟪fderiv ℝ P p y, b⟫ = 0) :
    ∃ t : ℝ, ∀ p ∈ U, ⟪P p, b⟫ = t := by
  have H : DifferentiableOn ℝ (fun q => ⟪P q, b⟫) U := fun p u =>
    (((hP p u).differentiableAt (by norm_num)).inner ℝ
      (differentiableAt_const b)).differentiableWithinAt
  apply ho.exists_is_const_of_fderiv_eq_zero hc H
  intro p u
  ext y
  rw [fderiv_inner_apply ℝ ((hP p u).differentiableAt (by norm_num))
    (differentiableAt_const b)]
  simp [h p u y]

omit ho hc hP hN [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem radius {b : V} {k : ℝ} (hk : k ≠ 0)
    (hb : N p - k • P p = b) (hu : ‖N p‖ = 1) :
    ‖P p - (-k⁻¹ • b)‖ = |k|⁻¹ := by
  have e : P p - (-k⁻¹ • b) = k⁻¹ • N p := by
    rw [← hb, neg_smul, sub_neg_eq_add, smul_sub, inv_smul_smul₀ hk]
    abel
  rw [e, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_inv]

theorem classification (hd : 1 < finrank ℝ E) (hne : U.Nonempty)
    (hf : DifferentiableOn ℝ f U)
    (hi : ∀ p ∈ U, Injective (fderiv ℝ P p))
    (h : ∀ q ∈ U, ∀ y, fderiv ℝ N q y = f q • fderiv ℝ P q y)
    (hu : ∀ p ∈ U, ‖N p‖ = 1)
    (ht : ∀ p ∈ U, ∀ y, ⟪fderiv ℝ P p y, N p⟫ = 0) :
    (∃ b : V, ‖b‖ = 1 ∧ ∃ t : ℝ, ∀ p ∈ U, ⟪P p, b⟫ = t) ∨
      ∃ c : V, ∃ r : ℝ, 0 < r ∧ ∀ p ∈ U, ‖P p - c‖ = r := by
  obtain ⟨k,hk⟩ := constant ho hc hP hN hd hf hi h
  have e : ∀ q ∈ U, ∀ y, fderiv ℝ N q y = k • fderiv ℝ P q y := by
    intro q u y
    rw [h q u y, hk q u]
  obtain ⟨b,hb⟩ := fixed_vector ho hc hP hN e
  by_cases hz : k = 0
  · have hn : ∀ p ∈ U, N p = b := by simpa [hz] using hb
    obtain ⟨x,hx⟩ := hne
    refine Or.inl ⟨b, (hn x hx).symm ▸ hu x hx, height ho hc hP ?_⟩
    intro p u y
    rw [← hn p u, ht p u y]
  · exact Or.inr ⟨-k⁻¹ • b, |k|⁻¹, by positivity, fun p u =>
      radius hz (hb p u) (hu p u)⟩

end Connected

end UmbilicPatch
