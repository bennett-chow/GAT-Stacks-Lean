import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# An abstract McKean–Singer identity

Separable real Hilbert spaces `H₁, H₂` with operators `T₁, T₂` whose diagonal sums over every
countable Hilbert basis are `τ₁, τ₂`. If `Tⱼ = 1` on finite-dimensional subspaces `Vⱼ` and an
isometry `U : V₁ᗮ ≃ V₂ᗮ` matches the diagonal values `⟪T₂ U w, U w⟫ = ⟪T₁ w, w⟫`, then
`τ₁ − τ₂ = dim V₁ − dim V₂`.
-/

noncomputable section

open Set Filter Topology Submodule
open scoped InnerProductSpace

namespace IndexTheory

namespace AbstractMS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Orthonormal families in a separable space are countable. -/
theorem countable_of_orthonormal [TopologicalSpace.SeparableSpace H] {ι : Type*} {v : ι → H}
    (hv : Orthonormal ℝ v) : Countable ι := by
  have hdist : ∀ i j, i ≠ j → dist (v i) (v j) ^ 2 = 2 := by
    intro i j hij
    rw [dist_eq_norm, norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]
    norm_num
  have h := Set.PairwiseDisjoint.countable_of_isOpen (a := (univ : Set ι))
    (s := fun i => Metric.ball (v i) (1 / 2))
    (fun i _ j _ hij => by
      refine Set.disjoint_left.mpr fun z hz1 hz2 => ?_
      have h1 : dist (v i) (v j) < 1 := by
        calc dist (v i) (v j) ≤ dist (v i) z + dist z (v j) := dist_triangle _ _ _
          _ < 1 / 2 + 1 / 2 := add_lt_add (by rw [dist_comm]; exact hz1) hz2
          _ = 1 := by norm_num
      have h2 := hdist i j hij
      nlinarith [dist_nonneg (x := v i) (y := v j)])
    (fun i _ => Metric.isOpen_ball)
    (fun i _ => ⟨v i, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩)
  exact Set.countable_univ_iff.mp h

/-- A vector orthogonal to every element of a Hilbert basis vanishes. -/
theorem eq_zero_of_forall_inner_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (b : HilbertBasis ι ℝ E) (x : E) (h : ∀ i, ⟪b i, x⟫_ℝ = 0) : x = 0 := by
  have hs := b.hasSum_repr x
  have h0 : (fun i => b.repr x i • b i) = fun _ => (0 : E) := by
    ext i; rw [b.repr_apply_apply, h i, zero_smul]
  rw [h0] at hs
  exact hs.unique hasSum_zero

variable (V : Submodule ℝ H) [FiniteDimensional ℝ V]

/-- The orthonormal family obtained by joining an orthonormal basis of `V` with a family in `Vᗮ`. -/
def joinFamily {ι : Type*} (c : ι → Vᗮ) : Fin (Module.finrank ℝ V) ⊕ ι → H :=
  Sum.elim (fun j => ((stdOrthonormalBasis ℝ V j : V) : H)) (fun i => ((c i : Vᗮ) : H))

theorem orthonormal_joinFamily {ι : Type*} (c : ι → Vᗮ) (hc : Orthonormal ℝ c) :
    Orthonormal ℝ (joinFamily V c) := by
  classical
  rw [orthonormal_iff_ite]
  have hb := (stdOrthonormalBasis ℝ V).orthonormal
  rw [orthonormal_iff_ite] at hb
  have hc' := hc
  rw [orthonormal_iff_ite] at hc'
  rintro (a | a) (b | b)
  · simp only [joinFamily, Sum.elim_inl, Sum.inl.injEq]
    rw [← Submodule.coe_inner, hb a b]
  · simp only [joinFamily, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false]
    exact Submodule.inner_right_of_mem_orthogonal (stdOrthonormalBasis ℝ V a).2 (c b).2
  · simp only [joinFamily, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false]
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (stdOrthonormalBasis ℝ V b).2 (c a).2
  · simp only [joinFamily, Sum.elim_inr, Sum.inr.injEq]
    rw [← Submodule.coe_inner, hc' a b]

theorem orthogonal_span_joinFamily {ι : Type*} (c : ι → Vᗮ)
    (hcomp : ∀ g : Vᗮ, (∀ i, ⟪(c i : H), (g : H)⟫_ℝ = 0) → g = 0) :
    (span ℝ (Set.range (joinFamily V c)))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro h hh
  rw [Submodule.mem_orthogonal] at hh
  have hv : ∀ a, ⟪joinFamily V c a, h⟫_ℝ = 0 := fun a =>
    hh _ (subset_span ⟨a, rfl⟩)
  have hV : h ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hu' : (⟨u, hu⟩ : V) = ∑ j, ⟪stdOrthonormalBasis ℝ V j, ⟨u, hu⟩⟫_ℝ •
        stdOrthonormalBasis ℝ V j := ((stdOrthonormalBasis ℝ V).sum_repr' _).symm
    have hu2 : u = ∑ j, ⟪stdOrthonormalBasis ℝ V j, ⟨u, hu⟩⟫_ℝ •
        ((stdOrthonormalBasis ℝ V j : V) : H) := by
      have := congrArg (fun w : V => (w : H)) hu'
      simpa using this
    rw [hu2, sum_inner]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [real_inner_smul_left]
    have := hv (Sum.inl j)
    simp only [joinFamily, Sum.elim_inl] at this
    rw [this, mul_zero]
  have h0 := hcomp ⟨h, hV⟩ (fun i => hv (Sum.inr i))
  rw [Submodule.mem_bot]
  exact congrArg Subtype.val h0

/-- The Hilbert basis obtained by joining an orthonormal basis of `V` with a complete orthonormal
family of `Vᗮ`. -/
def joinBasis [CompleteSpace H] {ι : Type*} (c : ι → Vᗮ) (hc : Orthonormal ℝ c)
    (hcomp : ∀ g : Vᗮ, (∀ i, ⟪(c i : H), (g : H)⟫_ℝ = 0) → g = 0) :
    HilbertBasis (Fin (Module.finrank ℝ V) ⊕ ι) ℝ H :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_joinFamily V c hc)
    (orthogonal_span_joinFamily V c hcomp)

theorem coe_joinBasis [CompleteSpace H] {ι : Type*} (c : ι → Vᗮ) (hc : Orthonormal ℝ c)
    (hcomp : ∀ g : Vᗮ, (∀ i, ⟪(c i : H), (g : H)⟫_ℝ = 0) → g = 0) :
    ⇑(joinBasis V c hc hcomp) = joinFamily V c :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end AbstractMS

section Main
open AbstractMS

universe u

/-- **Abstract McKean–Singer.** Let `T₁, T₂` be operators on separable real Hilbert spaces whose
diagonal sums over every countable Hilbert basis are `τ₁, τ₂`. If `Tⱼ v = v` on finite-dimensional
subspaces `Vⱼ` and a linear isometry `U : V₁ᗮ ≃ V₂ᗮ` preserves the diagonal values,
`⟪T₂ (U w), U w⟫ = ⟪T₁ w, w⟫`, then `τ₁ − τ₂ = dim V₁ − dim V₂`. -/
theorem AbstractMS.mckean_singer {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [TopologicalSpace.SeparableSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (T₁ : H₁ →L[ℝ] H₁) (T₂ : H₂ →L[ℝ] H₂) (τ₁ τ₂ : ℝ)
    (htr₁ : ∀ (ι : Type u) [Countable ι] (e : HilbertBasis ι ℝ H₁),
      HasSum (fun i => ⟪T₁ (e i), e i⟫_ℝ) τ₁)
    (htr₂ : ∀ (ι : Type u) [Countable ι] (e : HilbertBasis ι ℝ H₂),
      HasSum (fun i => ⟪T₂ (e i), e i⟫_ℝ) τ₂)
    (V₁ : Submodule ℝ H₁) [FiniteDimensional ℝ V₁] (hV₁ : ∀ v ∈ V₁, T₁ v = v)
    (V₂ : Submodule ℝ H₂) [FiniteDimensional ℝ V₂] (hV₂ : ∀ v ∈ V₂, T₂ v = v)
    (U : V₁ᗮ ≃ₗᵢ[ℝ] V₂ᗮ)
    (hU : ∀ w : V₁ᗮ, ⟪T₂ (U w : H₂), (U w : H₂)⟫_ℝ = ⟪T₁ (w : H₁), (w : H₁)⟫_ℝ) :
    τ₁ - τ₂ = (Module.finrank ℝ V₁ : ℝ) - Module.finrank ℝ V₂ := by
  obtain ⟨w, c, -⟩ := exists_hilbertBasis ℝ (V₁ᗮ)
  have : Countable w := countable_of_orthonormal c.orthonormal
  have hcomp₁ : ∀ g : V₁ᗮ, (∀ i, ⟪((c i : V₁ᗮ) : H₁), (g : H₁)⟫_ℝ = 0) → g = 0 := fun g hg =>
    eq_zero_of_forall_inner_eq_zero c g fun i => by rw [Submodule.coe_inner]; exact hg i
  set c₂ : w → V₂ᗮ := fun i => U (c i)
  have hc₂ : Orthonormal ℝ c₂ := c.orthonormal.comp_linearIsometryEquiv U
  have hcomp₂ : ∀ g : V₂ᗮ, (∀ i, ⟪((c₂ i : V₂ᗮ) : H₂), (g : H₂)⟫_ℝ = 0) → g = 0 := by
    intro g hg
    have h0 : U.symm g = 0 := eq_zero_of_forall_inner_eq_zero c (U.symm g) fun i => by
      rw [← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply, Submodule.coe_inner]
      exact hg i
    simpa using congrArg U h0
  set e₁ := joinBasis V₁ (fun i => c i) c.orthonormal hcomp₁
  set e₂ := joinBasis V₂ c₂ hc₂ hcomp₂
  have h₁ := htr₁ _ e₁
  have h₂ := htr₂ _ e₂
  -- the finite parts
  have hfin₁ : ∀ j, ⟪T₁ (e₁ (Sum.inl j)), e₁ (Sum.inl j)⟫_ℝ = 1 := by
    intro j
    rw [coe_joinBasis]
    simp only [joinFamily, Sum.elim_inl]
    rw [hV₁ _ (stdOrthonormalBasis ℝ V₁ j).2, ← Submodule.coe_inner,
      real_inner_self_eq_norm_sq, (stdOrthonormalBasis ℝ V₁).orthonormal.1 j, one_pow]
  have hfin₂ : ∀ j, ⟪T₂ (e₂ (Sum.inl j)), e₂ (Sum.inl j)⟫_ℝ = 1 := by
    intro j
    rw [coe_joinBasis]
    simp only [joinFamily, Sum.elim_inl]
    rw [hV₂ _ (stdOrthonormalBasis ℝ V₂ j).2, ← Submodule.coe_inner,
      real_inner_self_eq_norm_sq, (stdOrthonormalBasis ℝ V₂).orthonormal.1 j, one_pow]
  have hinf : ∀ i, ⟪T₂ (e₂ (Sum.inr i)), e₂ (Sum.inr i)⟫_ℝ =
      ⟪T₁ (e₁ (Sum.inr i)), e₁ (Sum.inr i)⟫_ℝ := by
    intro i
    rw [coe_joinBasis, coe_joinBasis]
    simp only [joinFamily, Sum.elim_inr, c₂]
    exact hU (c i)
  set t := ∑' i, ⟪T₁ (e₁ (Sum.inr i)), e₁ (Sum.inr i)⟫_ℝ
  have hs₁ : Summable fun i => ⟪T₁ (e₁ (Sum.inr i)), e₁ (Sum.inr i)⟫_ℝ :=
    h₁.summable.comp_injective Sum.inr_injective
  have hs₂ : Summable fun i => ⟪T₂ (e₂ (Sum.inr i)), e₂ (Sum.inr i)⟫_ℝ :=
    h₂.summable.comp_injective Sum.inr_injective
  have hL₁ : HasSum ((fun a => ⟪T₁ (e₁ a), e₁ a⟫_ℝ) ∘ Sum.inl) (Module.finrank ℝ V₁ : ℝ) := by
    have h := hasSum_fintype ((fun a => ⟪T₁ (e₁ a), e₁ a⟫_ℝ) ∘ Sum.inl)
    have hval : ∑ j, ((fun a => ⟪T₁ (e₁ a), e₁ a⟫_ℝ) ∘ Sum.inl) j = Module.finrank ℝ V₁ := by
      simp only [Function.comp_apply, hfin₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rwa [hval] at h
  have hL₂ : HasSum ((fun a => ⟪T₂ (e₂ a), e₂ a⟫_ℝ) ∘ Sum.inl) (Module.finrank ℝ V₂ : ℝ) := by
    have h := hasSum_fintype ((fun a => ⟪T₂ (e₂ a), e₂ a⟫_ℝ) ∘ Sum.inl)
    have hval : ∑ j, ((fun a => ⟪T₂ (e₂ a), e₂ a⟫_ℝ) ∘ Sum.inl) j = Module.finrank ℝ V₂ := by
      simp only [Function.comp_apply, hfin₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rwa [hval] at h
  have hR₁ : HasSum ((fun a => ⟪T₁ (e₁ a), e₁ a⟫_ℝ) ∘ Sum.inr) t := hs₁.hasSum
  have hR₂ : HasSum ((fun a => ⟪T₂ (e₂ a), e₂ a⟫_ℝ) ∘ Sum.inr) t := by
    have h := hs₁.hasSum
    convert h using 1
    ext i
    exact hinf i
  have k₁ := hL₁.sum hR₁
  have k₂ := hL₂.sum hR₂
  rw [h₁.unique k₁, h₂.unique k₂]
  ring

end Main

end IndexTheory
