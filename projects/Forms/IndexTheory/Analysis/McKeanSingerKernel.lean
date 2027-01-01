import IndexTheory.Analysis.McKeanSingerMultiplicity

/-!
# McKean–Singer without injectivity

`AbstractMSMult.trace_sub_eq_of_finrank_eq` asks the two compact self-adjoint operators to be
injective. Here we drop that. A compact self-adjoint `T` maps `H` into `(ker T)ᗮ`, and its
restriction `restr` to `(ker T)ᗮ` is compact, self-adjoint and injective. A Hilbert basis of
`(ker T)ᗮ` together with one of `ker T` is a Hilbert basis of `H`, and the `ker T` part adds `0` to
the diagonal sum. The eigenspaces for `μ ≠ 0` are the same for `T` and `restr`.
-/

noncomputable section

open Module.End Set
open scoped InnerProductSpace

namespace IndexTheory

namespace AbstractMSKer

section One

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The orthogonal complement of the kernel. -/
abbrev KC (T : H →L[ℝ] H) : Submodule ℝ H := (LinearMap.ker (T : H →ₗ[ℝ] H))ᗮ

theorem completeSpace_KC (T : H →L[ℝ] H) : CompleteSpace (KC T) :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

omit [CompleteSpace H] in
theorem separableSpace_KC [TopologicalSpace.SeparableSpace H] (T : H →L[ℝ] H) :
    TopologicalSpace.SeparableSpace (KC T) :=
  (TopologicalSpace.IsSeparable.of_separableSpace (KC T : Set H)).separableSpace

theorem mem_KC {T : H →L[ℝ] H} (hs : IsSelfAdjoint T) (x : H) : T x ∈ KC T := by
  rw [Submodule.mem_orthogonal]
  intro z hz
  have h := hs.isSymmetric z x
  simp only [ContinuousLinearMap.coe_coe] at h
  have : T z = 0 := hz
  rw [← h, this, inner_zero_left]

/-- The restriction of `T` to `(ker T)ᗮ`. -/
def restr {T : H →L[ℝ] H} (hs : IsSelfAdjoint T) : KC T →L[ℝ] KC T :=
  (T.comp (KC T).subtypeL).codRestrict (KC T) fun x => mem_KC hs x

@[simp]
theorem coe_restr {T : H →L[ℝ] H} (hs : IsSelfAdjoint T) (x : KC T) :
    ((restr hs x : KC T) : H) = T x := rfl

theorem restr_isCompact {T : H →L[ℝ] H} (hc : IsCompactOperator T) (hs : IsSelfAdjoint T) :
    IsCompactOperator (restr hs) :=
  (hc.comp_clm (KC T).subtypeL).codRestrict (V := KC T) (fun x => mem_KC hs x)
    (Submodule.isClosed_orthogonal _)

theorem restr_isSelfAdjoint {T : H →L[ℝ] H} (hs : IsSelfAdjoint T) :
    IsSelfAdjoint (restr hs) := by
  have := completeSpace_KC T
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, Submodule.coe_inner, coe_restr]
  exact hs.isSymmetric x y

theorem restr_injective {T : H →L[ℝ] H} (hs : IsSelfAdjoint T) :
    Function.Injective (restr hs) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  have h1 : (x : H) ∈ LinearMap.ker (T : H →ₗ[ℝ] H) := by
    have := congrArg (fun y : KC T => (y : H)) hx
    simpa using this
  have h2 := Submodule.inner_right_of_mem_orthogonal h1 x.2
  exact Subtype.ext (inner_self_eq_zero.mp h2)

/-- For `μ ≠ 0` the eigenspaces of `T` and of `restr` correspond. -/
theorem map_eigenspace_restr {T : H →L[ℝ] H} (hs : IsSelfAdjoint T) {μ : ℝ} (hμ : μ ≠ 0) :
    (eigenspace (restr hs).toLinearMap μ).map (KC T).subtype = eigenspace T.toLinearMap μ := by
  ext x
  simp only [Submodule.mem_map, mem_eigenspace_iff, Submodule.subtype_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have := congrArg (fun z : KC T => (z : H)) hy
    simpa using this
  · intro hx
    have hmem : x ∈ KC T := by
      have : x = μ⁻¹ • T x := by
        rw [ContinuousLinearMap.coe_coe] at hx
        rw [hx, smul_smul, inv_mul_cancel₀ hμ, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (mem_KC hs x)
    refine ⟨⟨x, hmem⟩, Subtype.ext ?_, rfl⟩
    simpa using hx

theorem finrank_eigenspace_restr {T : H →L[ℝ] H} (hs : IsSelfAdjoint T) {μ : ℝ} (hμ : μ ≠ 0) :
    Module.finrank ℝ (eigenspace (restr hs).toLinearMap μ) =
      Module.finrank ℝ (eigenspace T.toLinearMap μ) := by
  rw [← map_eigenspace_restr hs hμ, Submodule.finrank_map_subtype_eq]

/-- A vector orthogonal to a Hilbert basis is zero. -/
theorem eq_zero_of_inner_basis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (e : HilbertBasis ι ℝ E) {y : E} (hy : ∀ i, ⟪e i, y⟫_ℝ = 0) : y = 0 := by
  have h : e.repr y = 0 := by
    ext i
    rw [e.repr_apply_apply, hy]
    rfl
  exact e.repr.injective (by rw [h, map_zero])

omit [CompleteSpace H] in
/-- A vector of `H` orthogonal to a Hilbert basis of a subspace `K` is orthogonal to `K`. -/
theorem mem_orthogonal_of_basis {K : Submodule ℝ H} {ι : Type*} (e : HilbertBasis ι ℝ K) {z : H}
    (hz : ∀ i, ⟪((e i : K) : H), z⟫_ℝ = 0) : z ∈ Kᗮ := by
  rw [Submodule.mem_orthogonal']
  intro y hy
  have hsum := (e.hasSum_repr ⟨y, hy⟩).mapL ((innerSL ℝ z).comp K.subtypeL)
  have h0 : (fun i => ((innerSL ℝ z).comp K.subtypeL) (e.repr ⟨y, hy⟩ i • e i)) = fun _ => 0 := by
    funext i
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, Submodule.subtypeL_apply,
      Submodule.coe_smul, innerSL_apply_apply, inner_smul_right]
    rw [real_inner_comm, hz i, mul_zero]
  rw [h0] at hsum
  have := hsum.unique hasSum_zero
  simpa using this

/-- **The trace over `(ker T)ᗮ`**: the diagonal sums of `restr` over every countable Hilbert basis
are those of `T`. -/
theorem restr_hasSum [TopologicalSpace.SeparableSpace H] {T : H →L[ℝ] H} (hs : IsSelfAdjoint T)
    {τ : ℝ}
    (htr : ∀ (ι : Type) [Countable ι] (e : HilbertBasis ι ℝ H),
      HasSum (fun i => ⟪T (e i), e i⟫_ℝ) τ)
    (ι : Type) [Countable ι] (e : HilbertBasis ι ℝ (KC T)) :
    HasSum (fun i => ⟪restr hs (e i), e i⟫_ℝ) τ := by
  classical
  have hker : IsClosed (LinearMap.ker (T : H →ₗ[ℝ] H) : Set H) := T.isClosed_ker
  have := completeSpace_KC T
  have : CompleteSpace (LinearMap.ker (T : H →ₗ[ℝ] H)) := hker.completeSpace_coe
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ (LinearMap.ker (T : H →ₗ[ℝ] H))
  have hw : Countable w := AbstractMS.countable_of_orthonormal (b.orthonormal.comp_linearIsometry
    (LinearMap.ker (T : H →ₗ[ℝ] H)).subtypeₗᵢ)
  let κ : Type := Shrink.{0} w
  let σ : κ ≃ w := (equivShrink.{0} w).symm
  have hκ : Countable κ := σ.injective.countable
  set v : ι ⊕ κ → H := Sum.elim (fun i => ((e i : KC T) : H))
    (fun k => ((b (σ k) : LinearMap.ker (T : H →ₗ[ℝ] H)) : H)) with hv
  have hcross : ∀ i k,
      ⟪((e i : KC T) : H), ((b (σ k) : LinearMap.ker (T : H →ₗ[ℝ] H)) : H)⟫_ℝ = 0 :=
    fun i k => Submodule.inner_left_of_mem_orthogonal (b (σ k)).2 (e i).2
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro (i | k) (j | l)
    · simp only [hv, Sum.elim_inl]
      rw [← Submodule.coe_inner, orthonormal_iff_ite.mp e.orthonormal i j]
      simp
    · simp [hv, hcross]
    · simp [hv, real_inner_comm, hcross]
    · simp only [hv, Sum.elim_inr]
      rw [← Submodule.coe_inner, orthonormal_iff_ite.mp b.orthonormal (σ k) (σ l)]
      simp
  have hsp : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hz' : ∀ k, ⟪v k, z⟫_ℝ = 0 := fun k =>
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self k)) hz
    have h1 : z ∈ (KC T)ᗮ := mem_orthogonal_of_basis e fun i => hz' (Sum.inl i)
    rw [KC, Submodule.orthogonal_orthogonal] at h1
    have h2 : (⟨z, h1⟩ : LinearMap.ker (T : H →ₗ[ℝ] H)) = 0 := by
      refine eq_zero_of_inner_basis b fun k => ?_
      rw [Submodule.coe_inner]
      have := hz' (Sum.inr (σ.symm k))
      simpa [hv, σ] using this
    simpa using congrArg Subtype.val h2
  set E := HilbertBasis.mkOfOrthogonalEqBot hon hsp
  have hE : ⇑E = v := HilbertBasis.coe_mkOfOrthogonalEqBot hon hsp
  have h := htr (ι ⊕ κ) E
  rw [hE] at h
  have hinj : Function.Injective (Sum.inl : ι → ι ⊕ κ) := Sum.inl_injective
  rw [← hinj.hasSum_iff] at h
  · convert h using 1
    funext i
    simp [hv, Submodule.coe_inner]
  · rintro (i | k) hk
    · exact absurd ⟨i, rfl⟩ hk
    · have : T ((b (σ k) : LinearMap.ker (T : H →ₗ[ℝ] H)) : H) = 0 := (b (σ k)).2
      simp [hv, this]

end One

section Two

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [TopologicalSpace.SeparableSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  [CompleteSpace H₂] [TopologicalSpace.SeparableSpace H₂]
  {T₁ : H₁ →L[ℝ] H₁} {T₂ : H₂ →L[ℝ] H₂}

/-- **McKean–Singer from equal multiplicities, without injectivity**: if every eigenvalue
`μ ∉ {0, 1}` has the same multiplicity for `T₁` and `T₂`, then
`τ₁ − τ₂ = dim ker(T₁ − 1) − dim ker(T₂ − 1)`. -/
theorem trace_sub_eq_of_finrank_eq (hc₁ : IsCompactOperator T₁) (hs₁ : IsSelfAdjoint T₁)
    (hc₂ : IsCompactOperator T₂) (hs₂ : IsSelfAdjoint T₂) {τ₁ τ₂ : ℝ}
    (htr₁ : ∀ (ι : Type) [Countable ι] (e : HilbertBasis ι ℝ H₁),
      HasSum (fun i => ⟪T₁ (e i), e i⟫_ℝ) τ₁)
    (htr₂ : ∀ (ι : Type) [Countable ι] (e : HilbertBasis ι ℝ H₂),
      HasSum (fun i => ⟪T₂ (e i), e i⟫_ℝ) τ₂)
    (hmult : ∀ μ : ℝ, μ ≠ 0 → μ ≠ 1 → Module.finrank ℝ (eigenspace T₁.toLinearMap μ) =
      Module.finrank ℝ (eigenspace T₂.toLinearMap μ)) :
    τ₁ - τ₂ = (Module.finrank ℝ (eigenspace T₁.toLinearMap 1) : ℝ) -
      Module.finrank ℝ (eigenspace T₂.toLinearMap 1) := by
  have := completeSpace_KC T₁
  have := completeSpace_KC T₂
  have := separableSpace_KC T₁
  have := separableSpace_KC T₂
  have hi₁ := restr_injective hs₁
  have hi₂ := restr_injective hs₂
  have h := AbstractMSMult.trace_sub_eq_of_finrank_eq (restr_isCompact hc₁ hs₁)
    (restr_isSelfAdjoint hs₁) hi₁ (restr_isCompact hc₂ hs₂) (restr_isSelfAdjoint hs₂) hi₂
    (restr_hasSum hs₁ htr₁) (restr_hasSum hs₂ htr₂) ?_
  · rw [h, finrank_eigenspace_restr hs₁ one_ne_zero, finrank_eigenspace_restr hs₂ one_ne_zero]
  · intro μ hμ1
    by_cases h0 : μ = 0
    · subst h0
      rw [eigenspace_zero, eigenspace_zero, LinearMap.ker_eq_bot.mpr hi₁,
        LinearMap.ker_eq_bot.mpr hi₂, finrank_bot, finrank_bot]
    · rw [finrank_eigenspace_restr hs₁ h0, finrank_eigenspace_restr hs₂ h0]
      exact hmult μ h0 hμ1

/-- **McKean–Singer from intertwiners, without injectivity.** -/
theorem trace_sub_eq_of_intertwiners (hc₁ : IsCompactOperator T₁) (hs₁ : IsSelfAdjoint T₁)
    (hc₂ : IsCompactOperator T₂) (hs₂ : IsSelfAdjoint T₂) {τ₁ τ₂ : ℝ}
    (htr₁ : ∀ (ι : Type) [Countable ι] (e : HilbertBasis ι ℝ H₁),
      HasSum (fun i => ⟪T₁ (e i), e i⟫_ℝ) τ₁)
    (htr₂ : ∀ (ι : Type) [Countable ι] (e : HilbertBasis ι ℝ H₂),
      HasSum (fun i => ⟪T₂ (e i), e i⟫_ℝ) τ₂)
    (hfwd : ∀ μ : ℝ, μ ≠ 0 → μ ≠ 1 →
      ∃ D : eigenspace T₁.toLinearMap μ →ₗ[ℝ] eigenspace T₂.toLinearMap μ, Function.Injective D)
    (hbwd : ∀ μ : ℝ, μ ≠ 0 → μ ≠ 1 →
      ∃ D : eigenspace T₂.toLinearMap μ →ₗ[ℝ] eigenspace T₁.toLinearMap μ, Function.Injective D) :
    τ₁ - τ₂ = (Module.finrank ℝ (eigenspace T₁.toLinearMap 1) : ℝ) -
      Module.finrank ℝ (eigenspace T₂.toLinearMap 1) := by
  refine trace_sub_eq_of_finrank_eq hc₁ hs₁ hc₂ hs₂ htr₁ htr₂ fun μ h0 hμ1 => ?_
  have := ContinuousLinearMap.finite_dimensional_eigenspace hc₁ μ h0
  have := ContinuousLinearMap.finite_dimensional_eigenspace hc₂ μ h0
  obtain ⟨D, hD⟩ := hfwd μ h0 hμ1
  obtain ⟨D', hD'⟩ := hbwd μ h0 hμ1
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hD)
    (LinearMap.finrank_le_finrank_of_injective hD')

end Two

end AbstractMSKer

end IndexTheory
