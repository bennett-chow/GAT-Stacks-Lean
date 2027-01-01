import IndexTheory.Geometry.OddSignatureOperatorSpectrum3
import IndexTheory.Analysis.SpectralEta

/-!
# The signed heat trace of the odd signature operator

For the spectrum of the even-form odd signature operator `B` on a closed oriented Riemannian
three-manifold, `Σ λ e^{-tλ²} = Σ_j 2 ⟨φ_j, d⋆φ_j⟩ e^{-tμ_j}` over the smooth two-form eigenbasis
of `Δ₂`: `Tr(B e^{-tB²}) = Tr(d⋆ e^{-tΔ₂})`. The small-time behaviour is not treated here.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory


section AbstractDiagonalizationTrace
open Module Submodule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {κ D : Type*} [AddCommGroup D] [Module ℝ D]

/-- The finite-dimensional span of the Hilbert basis vectors with label `μ`. -/
private def ostW (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (μ : ℝ) : Submodule ℝ H :=
  span ℝ (e '' {k | ℓ k = μ})

private theorem ost_mem_ostW (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (k : κ) :
    e k ∈ ostW e ℓ (ℓ k) := subset_span ⟨k, rfl, rfl⟩

private theorem ost_inner_eq_zero_of_mem_ostW (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) {μ : ℝ}
    {w : H} (hw : w ∈ ostW e ℓ μ) {k : κ} (hk : ℓ k ≠ μ) : ⟪e k, w⟫ = 0 := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have hne : k ≠ j := by
      rintro rfl
      exact hk hj
    exact e.orthonormal.inner_eq_zero hne
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]

private theorem ost_ostW_orthogonal (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) {μ μ' : ℝ}
    (hne : μ ≠ μ') {w w' : H} (hw : w ∈ ostW e ℓ μ) (hw' : w' ∈ ostW e ℓ μ') :
    ⟪w, w'⟫ = 0 := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    exact ost_inner_eq_zero_of_mem_ostW e ℓ hw' (by rw [hj]; exact hne)
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- Finite expansion of a vector of `ostW` in the Hilbert basis. -/
private theorem ost_sum_inner_smul (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (μ : ℝ)
    (hF : {k | ℓ k = μ}.Finite) {w : H} (hw : w ∈ ostW e ℓ μ) :
    ∑ k ∈ hF.toFinset, ⟪e k, w⟫ • e k = w := by
  have hs := e.hasSum_repr w
  have h0 : ∀ k ∉ hF.toFinset, e.repr w k • e k = 0 := by
    intro k hk
    rw [Set.Finite.mem_toFinset] at hk
    rw [e.repr_apply_apply, ost_inner_eq_zero_of_mem_ostW e ℓ hw hk, zero_smul]
  have hsum := (hasSum_sum_of_ne_finset_zero h0).unique hs
  rw [← hsum]
  exact Finset.sum_congr rfl (fun k _ => by rw [e.repr_apply_apply, hsum])

/-- A linear right inverse of `J` on `ostW`. -/
private def ostL (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (μ : ℝ) (hF : {k | ℓ k = μ}.Finite)
    (U : κ → D) : ostW e ℓ μ →ₗ[ℝ] D where
  toFun w := ∑ k ∈ hF.toFinset, ⟪e k, (w : H)⟫ • U k
  map_add' w w' := by
    simp only [Submodule.coe_add, inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [Submodule.coe_smul, inner_smul_right, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

private theorem ost_J_ostL (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (μ : ℝ)
    (hF : {k | ℓ k = μ}.Finite) (J : D →ₗ[ℝ] H) (U : κ → D) (hU : ∀ k, J (U k) = e k)
    (w : ostW e ℓ μ) : J (ostL e ℓ μ hF U w) = w := by
  change J (∑ k ∈ hF.toFinset, ⟪e k, (w : H)⟫ • U k) = w
  rw [map_sum]
  simp only [map_smul, hU]
  exact ost_sum_inner_smul e ℓ μ hF w.property

private theorem ost_ostL_mem (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (μ : ℝ)
    (hF : {k | ℓ k = μ}.Finite) (U : κ → D) (w : ostW e ℓ μ) :
    ostL e ℓ μ hF U w ∈ span ℝ (U '' {k | ℓ k = μ}) := by
  change ∑ k ∈ hF.toFinset, ⟪e k, (w : H)⟫ • U k ∈ _
  apply Submodule.sum_mem
  intro k hk
  rw [Set.Finite.mem_toFinset] at hk
  exact Submodule.smul_mem _ _ (subset_span ⟨k, hk, rfl⟩)

private theorem ost_J_mem_ostW (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (μ : ℝ)
    (J : D →ₗ[ℝ] H) (U : κ → D) (hU : ∀ k, J (U k) = e k) {u : D}
    (hu : u ∈ span ℝ (U '' {k | ℓ k = μ})) : J u ∈ ostW e ℓ μ := by
  have h := Submodule.mem_map_of_mem (f := J) hu
  rw [Submodule.map_span, ← Set.image_comp] at h
  have he : (J ∘ U) '' {k | ℓ k = μ} = e '' {k | ℓ k = μ} := by
    apply Set.image_congr
    intro k _
    exact hU k
  rwa [he] at h

/-- The operator `T` transported to the finite-dimensional block `ostW`. -/
private def ostT (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (μ : ℝ) (hF : {k | ℓ k = μ}.Finite)
    (J : D →ₗ[ℝ] H) (U : κ → D) (hU : ∀ k, J (U k) = e k) (T : D →ₗ[ℝ] D)
    (hinv : ∀ u ∈ span ℝ (U '' {k | ℓ k = μ}), T u ∈ span ℝ (U '' {k | ℓ k = μ})) :
    ostW e ℓ μ →ₗ[ℝ] ostW e ℓ μ :=
  LinearMap.codRestrict (ostW e ℓ μ) (J ∘ₗ T ∘ₗ ostL e ℓ μ hF U) (fun w =>
    ost_J_mem_ostW e ℓ μ J U hU (hinv _ (ost_ostL_mem e ℓ μ hF U w)))

private theorem ost_osoT_symm (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (μ : ℝ)
    (hF : {k | ℓ k = μ}.Finite) (J : D →ₗ[ℝ] H) (U : κ → D) (hU : ∀ k, J (U k) = e k)
    (T : D →ₗ[ℝ] D)
    (hsym : ∀ u v, ⟪J (T u), J v⟫ = ⟪J u, J (T v)⟫)
    (hinv : ∀ u ∈ span ℝ (U '' {k | ℓ k = μ}), T u ∈ span ℝ (U '' {k | ℓ k = μ})) :
    (ostT e ℓ μ hF J U hU T hinv).IsSymmetric := by
  intro w w'
  change ⟪J (T (ostL e ℓ μ hF U w)), (w' : H)⟫ = ⟪(w : H), J (T (ostL e ℓ μ hF U w'))⟫
  conv_lhs => rw [← ost_J_ostL e ℓ μ hF J U hU w']
  conv_rhs => rw [← ost_J_ostL e ℓ μ hF J U hU w]
  exact hsym _ _

private theorem ost_sq_on_span (ℓ : κ → ℝ) (μ : ℝ) (U : κ → D) (T : D →ₗ[ℝ] D)
    (hsq : ∀ k, T (T (U k)) = ℓ k • U k) {u : D}
    (hu : u ∈ span ℝ (U '' {k | ℓ k = μ})) : T (T u) = μ • u := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    rw [hsq, show ℓ k = μ from hk]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | smul a x _ hx => rw [map_smul, map_smul, hx, smul_comm]

private theorem ost_mem_span_of_sq
    (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (hfin : ∀ μ : ℝ, {k | ℓ k = μ}.Finite)
    (J : D →ₗ[ℝ] H) (hJ : Function.Injective J) (U : κ → D) (hU : ∀ k, J (U k) = e k)
    (T : D →ₗ[ℝ] D)
    (hsym : ∀ u v, ⟪J (T u), J v⟫ = ⟪J u, J (T v)⟫)
    (hsq : ∀ k, T (T (U k)) = ℓ k • U k) {v : D} {μ : ℝ} (hv : T (T v) = μ • v) :
    v ∈ span ℝ (U '' {k | ℓ k = μ}) := by
  classical
  have hcoef (k : κ) (hk : ℓ k ≠ μ) : ⟪e k, J v⟫ = 0 := by
    have h1 : ⟪J (T (T (U k))), J v⟫ = ⟪J (U k), J (T (T v))⟫ := by
      rw [hsym, ← hsym (U k)]
    rw [hsq, hv, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, hU] at h1
    have h2 : (ℓ k - μ) * ⟪e k, J v⟫ = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hk)
  let F := (hfin μ).toFinset
  have h0 : ∀ k ∉ F, e.repr (J v) k • e k = 0 := by
    intro k hk
    rw [Set.Finite.mem_toFinset] at hk
    rw [e.repr_apply_apply, hcoef k hk, zero_smul]
  have hsum := (hasSum_sum_of_ne_finset_zero h0).unique (e.hasSum_repr (J v))
  have hJv : J v = J (∑ k ∈ F, ⟪e k, J v⟫ • U k) := by
    rw [map_sum]
    simp only [map_smul, hU]
    rw [← hsum]
    exact Finset.sum_congr rfl (fun k _ => by rw [e.repr_apply_apply, hsum])
  rw [hJ hJv]
  apply Submodule.sum_mem
  intro k hk
  rw [Set.Finite.mem_toFinset] at hk
  exact Submodule.smul_mem _ _ (subset_span ⟨k, hk, rfl⟩)

/-- **Diagonalization of a symmetric operator commuting with a diagonal one.** Let `e` be a
Hilbert basis of `H` with labels `ℓ` having finite fibres, `J : D → H` an injective linear map
realizing each `e k` by `U k`, and `T` an operator on `D` that is symmetric through `J`
and squares to the label (`T (T (U k)) = ℓ k • U k`). Then `H` has
a Hilbert basis indexed by the same set, realized by `T`-eigenvectors whose eigenvalues square
to the labels. On each label block the eigenvalues sum to the trace `∑ ⟪e k, J (T (U k))⟫`. -/
theorem exists_hilbertBasis_eigen_of_sq_eq_diagonal_trace [CompleteSpace H]
    (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (hfin : ∀ μ : ℝ, {k | ℓ k = μ}.Finite)
    (J : D →ₗ[ℝ] H) (hJ : Function.Injective J) (U : κ → D) (hU : ∀ k, J (U k) = e k)
    (T : D →ₗ[ℝ] D)
    (hsym : ∀ u v, ⟪J (T u), J v⟫ = ⟪J u, J (T v)⟫)
    (hsq : ∀ k, T (T (U k)) = ℓ k • U k) :
    ∃ (f : HilbertBasis κ ℝ H) (V : κ → D) (ν : κ → ℝ),
      (∀ k, J (V k) = f k) ∧ (∀ k, T (V k) = ν k • V k) ∧ (∀ k, ν k ^ 2 = ℓ k) ∧
      (∀ μ : ℝ, ∑ k ∈ (hfin μ).toFinset, ν k = ∑ k ∈ (hfin μ).toFinset, ⟪e k, J (T (U k))⟫) := by
  classical
  have hinv (μ : ℝ) (u : D) (hu : u ∈ span ℝ (U '' {k | ℓ k = μ})) :
      T u ∈ span ℝ (U '' {k | ℓ k = μ}) := by
    apply ost_mem_span_of_sq e ℓ hfin J hJ U hU T hsym hsq (μ := μ)
    rw [ost_sq_on_span ℓ μ U T hsq hu, map_smul]
  -- finite-dimensional blocks and their eigenbases
  have hfd (μ : ℝ) : FiniteDimensional ℝ (ostW e ℓ μ) :=
    FiniteDimensional.span_of_finite ℝ ((hfin μ).image _)
  let d : ℝ → ℕ := fun μ => finrank ℝ (ostW e ℓ μ)
  let Tμ : (μ : ℝ) → ostW e ℓ μ →ₗ[ℝ] ostW e ℓ μ :=
    fun μ => ostT e ℓ μ (hfin μ) J U hU T (hinv μ)
  have hTμ (μ : ℝ) : (Tμ μ).IsSymmetric := ost_osoT_symm e ℓ μ (hfin μ) J U hU T hsym (hinv μ)
  let b : (μ : ℝ) → OrthonormalBasis (Fin (d μ)) ℝ (ostW e ℓ μ) :=
    fun μ => (hTμ μ).eigenvectorBasis rfl
  -- the dimension of a block is the size of its fibre
  have hcard (μ : ℝ) : Nat.card {k // ℓ k = μ} = d μ := by
    have hli : LinearIndependent ℝ (fun k : {k // ℓ k = μ} => e k) :=
      e.orthonormal.linearIndependent.comp _ Subtype.val_injective
    let : Fintype {k // ℓ k = μ} := (hfin μ).fintype
    have himg : e '' {k | ℓ k = μ} = Set.range (fun k : {k // ℓ k = μ} => e k) := by
      ext v
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨⟨k, hk⟩, rfl⟩
      · rintro ⟨⟨k, hk⟩, rfl⟩
        exact ⟨k, hk, rfl⟩
    change _ = finrank ℝ (span ℝ (e '' {k | ℓ k = μ}))
    rw [himg, finrank_span_eq_card hli, Nat.card_eq_fintype_card]
  let : ∀ μ : ℝ, Finite {k // ℓ k = μ} := fun μ => (hfin μ).to_subtype
  let pf : (μ : ℝ) → {k // ℓ k = μ} ≃ Fin (d μ) := fun μ => Finite.equivFinOfCardEq (hcard μ)
  let idx : (k : κ) → Fin (d (ℓ k)) := fun k => pf (ℓ k) ⟨k, rfl⟩
  let F : κ → H := fun k => (b (ℓ k) (idx k) : H)
  let V : κ → D := fun k => ostL e ℓ (ℓ k) (hfin (ℓ k)) U (b (ℓ k) (idx k))
  let ν : κ → ℝ := fun k => (hTμ (ℓ k)).eigenvalues rfl (idx k)
  have hF_eq (k : κ) (μ : ℝ) (h : ℓ k = μ) : F k = (b μ (pf μ ⟨k, h⟩) : H) := by
    subst h
    rfl
  have hJV (k : κ) : J (V k) = F k := ost_J_ostL e ℓ _ (hfin _) J U hU _
  -- orthonormality
  have hON : Orthonormal ℝ F := by
    rw [orthonormal_iff_ite]
    intro k k'
    by_cases hl : ℓ k = ℓ k'
    · rw [hF_eq k (ℓ k') hl, hF_eq k' (ℓ k') rfl, ← Submodule.coe_inner,
        orthonormal_iff_ite.mp (b (ℓ k')).orthonormal]
      have hiff : pf (ℓ k') ⟨k, hl⟩ = pf (ℓ k') ⟨k', rfl⟩ ↔ k = k' := by
        rw [(pf (ℓ k')).apply_eq_iff_eq, Subtype.mk.injEq]
      simp only [hiff]
    · have hne : k ≠ k' := fun h => hl (h ▸ rfl)
      simp only [hne, ↓reduceIte]
      exact ost_ostW_orthogonal e ℓ hl (b (ℓ k) (idx k)).property (b (ℓ k') (idx k')).property
  -- density
  have hdense : ⊤ ≤ (span ℝ (Set.range F)).topologicalClosure := by
    have hle : span ℝ (Set.range e) ≤ span ℝ (Set.range F) := by
      apply span_le.mpr
      rintro _ ⟨k, rfl⟩
      have hspan : (ostW e ℓ (ℓ k)) ≤ span ℝ (Set.range F) := by
        intro w hw
        have hw' : (⟨w, hw⟩ : ostW e ℓ (ℓ k)) ∈ span ℝ (Set.range (b (ℓ k))) := by
          have h := (b (ℓ k)).toBasis.mem_span ⟨w, hw⟩
          rwa [OrthonormalBasis.coe_toBasis] at h
        have hmap := Submodule.mem_map_of_mem (f := (ostW e ℓ (ℓ k)).subtype) hw'
        rw [Submodule.map_span] at hmap
        refine span_mono ?_ hmap
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        refine ⟨((pf (ℓ k)).symm i : {j // ℓ j = ℓ k}), ?_⟩
        rw [hF_eq _ (ℓ k) ((pf (ℓ k)).symm i).property]
        simp
      exact hspan (ost_mem_ostW e ℓ k)
    calc ⊤ ≤ (span ℝ (Set.range e)).topologicalClosure := by
          rw [e.dense_span]
      _ ≤ (span ℝ (Set.range F)).topologicalClosure :=
          Submodule.topologicalClosure_mono hle
  -- block traces
  have htr (μ : ℝ) : ∑ k ∈ (hfin μ).toFinset, ν k =
      ∑ k ∈ (hfin μ).toFinset, ⟪e k, J (T (U k))⟫ := by
    let : Fintype {k // ℓ k = μ} := (hfin μ).fintype
    have hs (φ : κ → ℝ) : ∑ k ∈ (hfin μ).toFinset, φ k = ∑ k : {k // ℓ k = μ}, φ k :=
      Finset.sum_subtype _ (fun k => Set.Finite.mem_toFinset _) φ
    rw [hs, hs]
    have hν (k : {k // ℓ k = μ}) : ν k = (hTμ μ).eigenvalues rfl (pf μ k) := by
      obtain ⟨k, hk⟩ := k
      subst hk
      rfl
    have h1 : ∑ k : {k // ℓ k = μ}, ν k = ∑ i, (hTμ μ).eigenvalues rfl i := by
      rw [Fintype.sum_congr _ _ hν]
      exact Equiv.sum_comp (pf μ) _
    let v : {k // ℓ k = μ} → ostW e ℓ μ := fun k => ⟨e k, subset_span ⟨k, k.2, rfl⟩⟩
    have hvon : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro k k'
      rw [Submodule.coe_inner, orthonormal_iff_ite.mp e.orthonormal]
      simp only [Subtype.ext_iff]
    have hvsp : ⊤ ≤ span ℝ (Set.range v) := by
      have h := Submodule.span_span_coe_preimage (R := ℝ) (s := e '' {k | ℓ k = μ})
      have heq : ((↑) : ostW e ℓ μ → H) ⁻¹' (e '' {k | ℓ k = μ}) = Set.range v := by
        ext w
        constructor
        · rintro ⟨k, hk, hw⟩
          exact ⟨⟨k, hk⟩, Subtype.ext hw⟩
        · rintro ⟨k, rfl⟩
          exact ⟨k, k.2, rfl⟩
      rw [← heq]
      exact h.ge
    let bE := OrthonormalBasis.mk hvon hvsp
    have h2 := LinearMap.trace_eq_sum_inner (Tμ μ) bE
    have h3 : ∑ i, (hTμ μ).eigenvalues rfl i = LinearMap.trace ℝ _ (Tμ μ) := by
      rw [(hTμ μ).trace_eq_sum_eigenvalues rfl]
      rfl
    rw [h1, h3, h2]
    apply Fintype.sum_congr
    intro k
    rw [OrthonormalBasis.coe_mk, Submodule.coe_inner]
    have hL : ostL e ℓ μ (hfin μ) U (v k) = U k := by
      change ∑ k' ∈ (hfin μ).toFinset, ⟪e k', e k.1⟫ • U k' = U k
      rw [Finset.sum_eq_single k.1]
      · rw [real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow, one_smul]
      · intro j _ hj
        rw [e.orthonormal.2 hj, zero_smul]
      · intro h
        exact absurd ((Set.Finite.mem_toFinset (hfin μ)).mpr k.2) h
    change ⟪e k.1, J (T (ostL e ℓ μ (hfin μ) U (v k)))⟫ = _
    rw [hL]
  refine ⟨HilbertBasis.mk hON hdense, V, ν, fun k => by rw [HilbertBasis.coe_mk]; exact hJV k,
    fun k => ?_, fun k => ?_, htr⟩
  · apply hJ
    rw [map_smul, hJV]
    exact congrArg Subtype.val ((hTμ (ℓ k)).apply_eigenvectorBasis rfl (idx k))
  · have hT : T (V k) = ν k • V k := by
      apply hJ
      rw [map_smul, hJV]
      exact congrArg Subtype.val ((hTμ (ℓ k)).apply_eigenvectorBasis rfl (idx k))
    have hsqV := ost_sq_on_span ℓ (ℓ k) U T hsq
      (ost_ostL_mem e ℓ _ (hfin _) U (b (ℓ k) (idx k)))
    change T (T (V k)) = ℓ k • V k at hsqV
    rw [hT, map_smul, hT, smul_smul] at hsqV
    have hV0 : V k ≠ 0 := by
      intro h0
      have h1 := hJV k
      rw [h0, map_zero] at h1
      have := hON.ne_zero k
      exact this h1.symm
    have := sub_eq_zero.mpr hsqV
    rw [← sub_smul] at this
    rw [sq]
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hV0)

end AbstractDiagonalizationTrace

section ProdHilbertTrace
open Submodule
variable {A B ι₀ ι₂ : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

private def ostProdVec (b0 : HilbertBasis ι₀ ℝ A) (b2 : HilbertBasis ι₂ ℝ B) :
    ι₀ ⊕ ι₂ → WithLp 2 (A × B) :=
  Sum.elim (fun i => WithLp.toLp 2 (b0 i, 0)) (fun j => WithLp.toLp 2 (0, b2 j))

private theorem ost_eq_zero_of_inner_basis {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : HilbertBasis ι ℝ V) (x : V) (h : ∀ i, ⟪b i, x⟫ = 0) : x = 0 := by
  have hs := b.hasSum_repr x
  simp only [b.repr_apply_apply, h, zero_smul] at hs
  exact hs.unique hasSum_zero

omit [CompleteSpace A] [CompleteSpace B] in
private theorem ost_prodVec_orthonormal (b0 : HilbertBasis ι₀ ℝ A) (b2 : HilbertBasis ι₂ ℝ B) :
    Orthonormal ℝ (ostProdVec b0 b2) := by
  classical
  rw [orthonormal_iff_ite]
  rintro (i | j) (i' | j') <;>
    simp only [ostProdVec, Sum.elim_inl, Sum.elim_inr, WithLp.prod_inner_apply,
      inner_zero_left, inner_zero_right, add_zero, zero_add,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false]
  · exact orthonormal_iff_ite.mp b0.orthonormal i i'
  · exact orthonormal_iff_ite.mp b2.orthonormal j j'

/-- The product Hilbert basis of an `ℓ²` product of Hilbert spaces. -/
private def ostProdBasis (b0 : HilbertBasis ι₀ ℝ A) (b2 : HilbertBasis ι₂ ℝ B) :
    HilbertBasis (ι₀ ⊕ ι₂) ℝ (WithLp 2 (A × B)) :=
  HilbertBasis.mkOfOrthogonalEqBot (ost_prodVec_orthonormal b0 b2) (by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal'] at hx
    have h0 : ∀ i, ⟪b0 i, x.fst⟫ = 0 := by
      intro i
      have := hx _ (subset_span ⟨Sum.inl i, rfl⟩)
      simpa [ostProdVec, WithLp.prod_inner_apply, real_inner_comm] using this
    have h2 : ∀ j, ⟪b2 j, x.snd⟫ = 0 := by
      intro j
      have := hx _ (subset_span ⟨Sum.inr j, rfl⟩)
      simpa [ostProdVec, WithLp.prod_inner_apply, real_inner_comm] using this
    have e0 := ost_eq_zero_of_inner_basis b0 _ h0
    have e2 := ost_eq_zero_of_inner_basis b2 _ h2
    apply WithLp.ofLp_injective
    exact Prod.ext e0 e2)

private theorem ostProdBasis_apply (b0 : HilbertBasis ι₀ ℝ A) (b2 : HilbertBasis ι₂ ℝ B)
    (k : ι₀ ⊕ ι₂) : ostProdBasis b0 b2 k = ostProdVec b0 b2 k := by
  rw [ostProdBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

end ProdHilbertTrace

section EvenSpectrumTrace
open Module Submodule Module.End
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (eigenvectorSmooth_toL2
  tensorResolventHilbertEigenbasisSigma_apply)
open IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

private abbrev ostIdx2 (g : SmoothRiemannianMetric I M) : Type :=
  Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
    Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))

private def ostBasis0 [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M) :
    HilbertBasis (TensorEigenIdx g 0 0) ℝ (TensorL2 0 0 g) :=
  DifferentialGeometry.Analysis.Parabolic.TensorSpectral.tensorResolventHilbertEigenbasisSigma
    (tensorResolventL2_isCompactOperator g 0 0)

private def ostJointBasis [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M) :
    HilbertBasis (TensorEigenIdx g 0 0 ⊕ ostIdx2 g) ℝ (evenFormL2 g) :=
  ostProdBasis (ostBasis0 g) (twoFormCurvatureShiftedResolventEigenbasis g)

private def ostU [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    TensorEigenIdx g 0 0 ⊕ ostIdx2 g → DifferentialForm I M 0 × DifferentialForm I M 2 :=
  Sum.elim (fun i => (hodge3ZeroFormEigenform g i, 0))
    (fun j => (0, Real.sqrt 2 • hodge3TwoFormEigenform g o j))

private def ostEll (g : SmoothRiemannianMetric I M) :
    TensorEigenIdx g 0 0 ⊕ ostIdx2 g → ℝ :=
  Sum.elim (fun i => TensorEigenIdx.lambda i)
    (fun j => (j.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))

private theorem ost_hU [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (k : TensorEigenIdx g 0 0 ⊕ ostIdx2 g) :
    evenFormToL2 g (ostU g o k) = ostJointBasis g k := by
  rw [ostJointBasis, ostProdBasis_apply, evenFormToL2_apply]
  rcases k with i | j
  · change WithLp.toLp 2 (SmoothCcTensor.toL2 (smoothFormToTensor g (hodge3ZeroFormEigenform g i)),
      (Real.sqrt 2)⁻¹ • smoothFormToAlternatingL2 g 2 0) = WithLp.toLp 2 (ostBasis0 g i, 0)
    rw [map_zero, smul_zero, smoothFormToTensor_hodge3ZeroFormEigenform, SmoothCcTensor.toL2_apply,
      eigenvectorSmooth_toL2, ostBasis0, tensorResolventHilbertEigenbasisSigma_apply]
  · change WithLp.toLp 2 (SmoothCcTensor.toL2 (smoothFormToTensor g 0),
      (Real.sqrt 2)⁻¹ •
        smoothFormToAlternatingL2 g 2 (Real.sqrt 2 • hodge3TwoFormEigenform g o j)) =
        WithLp.toLp 2 (0, twoFormCurvatureShiftedResolventEigenbasis g j)
    rw [map_zero, map_zero, map_smul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul,
      hodge3TwoFormEigenform_toL2]

private theorem ost_hsq [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (k : TensorEigenIdx g 0 0 ⊕ ostIdx2 g) :
    evenSignatureOperator3 g o (evenSignatureOperator3 g o (ostU g o k)) =
      ostEll g k • ostU g o k := by
  rw [evenSignatureOperator3_sq]
  rcases k with i | j
  · change (metricHodgeLaplacian3Zero g o (hodge3ZeroFormEigenform g i),
      metricHodgeLaplacian3Two g o 0) = TensorEigenIdx.lambda i • (hodge3ZeroFormEigenform g i, 0)
    rw [metricHodgeLaplacian3Zero_hodge3ZeroFormEigenform, map_zero, Prod.smul_mk, smul_zero]
  · change (metricHodgeLaplacian3Zero g o 0,
      metricHodgeLaplacian3Two g o (Real.sqrt 2 • hodge3TwoFormEigenform g o j)) =
        ((j.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) •
          (0, Real.sqrt 2 • hodge3TwoFormEigenform g o j)
    rw [map_zero, map_smul, metricHodgeLaplacian3Two_hodge3TwoFormEigenform, Prod.smul_mk,
      smul_zero, smul_comm]

private theorem ost_ell_nonneg (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (k : TensorEigenIdx g 0 0 ⊕ ostIdx2 g) : 0 ≤ ostEll g k := by
  rcases k with i | j
  · exact tensor_lambda_nonneg i
  · exact twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg3 g o j.1.property

private theorem ost_ell_finite [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (L : ℝ) : {k | ostEll g k ≤ L}.Finite := by
  have hA : {i : TensorEigenIdx g 0 0 | TensorEigenIdx.lambda (I := I) (M := M) i ≤ L}.Finite :=
    (tensorEigenIdx_one_add_lambda_lt_finite g 0 0 (L + 2)).subset
      (fun i hi => by
        change TensorEigenIdx.lambda (I := I) (M := M) i ≤ L at hi
        change _ < (L + 2 : ℝ)
        linarith)
  have hB : {j : ostIdx2 g | (j.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) ≤
      L}.Finite := by
    by_cases hL : 0 ≤ L
    · exact twoFormEigenmodes_le_finite3 g o hL
    · exact (twoFormEigenmodes_le_finite3 g o le_rfl).subset
        (fun j hj => by
          change _ ≤ (L : ℝ) at hj
          change _ ≤ (0 : ℝ)
          linarith)
  refine ((hA.image Sum.inl).union (hB.image Sum.inr)).subset ?_
  rintro (i | j) h
  · exact Or.inl ⟨i, h, rfl⟩
  · exact Or.inr ⟨j, h, rfl⟩

private theorem ost_ell_summable [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    ∃ p : ℝ, 0 < p ∧ Summable (fun k => (1 + ostEll g k) ^ (-p)) := by
  obtain ⟨p₀, hp₀, hs₀⟩ := scalar_eigen_tail g
  obtain ⟨p₂, hp₂, hs₂⟩ := summable_hodge3TwoForm_eigenvalues g o
  refine ⟨max p₀ p₂, lt_max_of_lt_left hp₀, ?_⟩
  have hmono (x : ℝ) (hx : 0 ≤ x) (q : ℝ) (hq : q ≤ max p₀ p₂) :
      (1 + x) ^ (-max p₀ p₂) ≤ (1 + x) ^ (-q) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  apply Summable.sum
  · refine hs₀.of_nonneg_of_le (fun i => Real.rpow_nonneg (by
      linarith [ost_ell_nonneg g o (Sum.inl i)]) _) (fun i => ?_)
    exact hmono _ (ost_ell_nonneg g o (Sum.inl i)) p₀ (le_max_left _ _)
  · refine hs₂.of_nonneg_of_le (fun j => Real.rpow_nonneg (by
      linarith [ost_ell_nonneg g o (Sum.inr j)]) _) (fun j => ?_)
    exact hmono _ (ost_ell_nonneg g o (Sum.inr j)) p₂ (le_max_right _ _)


end EvenSpectrumTrace

section HeatSums
open scoped Nat

/-- Polynomially growing coefficients against heat weights: if `∑ (1 + ℓ)^{-p} < ∞`, `ℓ ≥ 0` and
`|a| ≤ 1 + ℓ`, then `∑ a e^{-ℓ t}` converges absolutely for every `t > 0`. -/
theorem summable_mul_exp_neg_of_summable_rpow {κ : Type*} (ℓ : κ → ℝ) (h0 : ∀ k, 0 ≤ ℓ k)
    {p : ℝ} (hs : Summable fun k => (1 + ℓ k) ^ (-p)) (a : κ → ℝ)
    (ha : ∀ k, |a k| ≤ 1 + ℓ k) {t : ℝ} (ht : 0 < t) :
    Summable fun k => a k * Real.exp (-(ℓ k) * t) := by
  set N : ℕ := ⌈p⌉₊ + 1 with hN
  have hpN : 1 + p ≤ (N : ℝ) := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil p]
  set C : ℝ := Real.exp t * ((N ! : ℕ) : ℝ) / t ^ N with hC
  refine Summable.of_norm_bounded (hs.mul_left C) (fun k => ?_)
  set x : ℝ := 1 + ℓ k with hx
  have hx1 : 1 ≤ x := by linarith [h0 k]
  have hx0 : 0 < x := by linarith
  have hsplit : x = x ^ (1 + p) * x ^ (-p) := by
    rw [← Real.rpow_add hx0, show 1 + p + -p = 1 by ring, Real.rpow_one]
  have hpow : x ^ (1 + p) ≤ x ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hpN
  have hfact : (t * x) ^ N / ((N ! : ℕ) : ℝ) ≤ Real.exp (t * x) :=
    Real.pow_div_factorial_le_exp (t * x) (by positivity) N
  have hxN : x ^ N * Real.exp (-(x * t)) ≤ ((N ! : ℕ) : ℝ) / t ^ N := by
    have hfpos : (0 : ℝ) < ((N ! : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos N
    rw [div_le_iff₀ hfpos, mul_pow] at hfact
    have he : Real.exp (-(x * t)) * Real.exp (t * x) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    rw [le_div_iff₀ (by positivity)]
    calc x ^ N * Real.exp (-(x * t)) * t ^ N
        = (t ^ N * x ^ N) * Real.exp (-(x * t)) := by ring
      _ ≤ (Real.exp (t * x) * ((N ! : ℕ) : ℝ)) * Real.exp (-(x * t)) :=
          mul_le_mul_of_nonneg_right hfact (Real.exp_pos _).le
      _ = ((N ! : ℕ) : ℝ) := by
          rw [mul_comm (Real.exp (t * x)), mul_assoc, mul_comm (Real.exp (t * x)), he, mul_one]
  have hexp : Real.exp (-(ℓ k) * t) = Real.exp (-(x * t)) * Real.exp t := by
    rw [← Real.exp_add, hx]
    ring_nf
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc |a k| * Real.exp (-(ℓ k) * t)
      ≤ x * Real.exp (-(ℓ k) * t) :=
        mul_le_mul_of_nonneg_right (ha k) (Real.exp_pos _).le
    _ = (x ^ (1 + p) * Real.exp (-(x * t))) * Real.exp t * x ^ (-p) := by
        conv_lhs => rw [hsplit, hexp]
        ring
    _ ≤ (x ^ N * Real.exp (-(x * t))) * Real.exp t * x ^ (-p) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx0.le _)
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ ≤ (((N ! : ℕ) : ℝ) / t ^ N) * Real.exp t * x ^ (-p) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx0.le _)
        exact mul_le_mul_of_nonneg_right hxN (Real.exp_pos _).le
    _ = C * x ^ (-p) := by
        rw [hC]
        ring

/-- Two absolutely summable families with equal sums over every (finite) fibre of a label have
equal total sums. -/
theorem tsum_eq_of_fiber_sums {κ : Type*} (ℓ : κ → ℝ) (hfin : ∀ μ : ℝ, {k | ℓ k = μ}.Finite)
    (f g : κ → ℝ) (hf : Summable f) (hg : Summable g)
    (h : ∀ μ : ℝ, ∑ k ∈ (hfin μ).toFinset, f k = ∑ k ∈ (hfin μ).toFinset, g k) :
    ∑' k, f k = ∑' k, g k := by
  classical
  have key (F : κ → ℝ) (hF : Summable F) :
      HasSum (fun μ : ℝ => ∑ k ∈ (hfin μ).toFinset, F k) (∑' k, F k) := by
    have h1 : HasSum (F ∘ Equiv.sigmaFiberEquiv ℓ) (∑' k, F k) :=
      (Equiv.hasSum_iff (Equiv.sigmaFiberEquiv ℓ)).mpr hF.hasSum
    refine h1.sigma (fun μ => ?_)
    let : Fintype {k // ℓ k = μ} := (hfin μ).fintype
    have h2 := hasSum_fintype (fun c : {k // ℓ k = μ} => F c)
    rw [Finset.sum_subtype _ (fun k => Set.Finite.mem_toFinset (hfin μ)) F]
    exact h2
  have hf' := key f hf
  have hg' := key g hg
  simp only [h] at hf'
  exact hf'.unique hg'

end HeatSums

section SignedTrace
open IndexTheory.SpectralEta
open Module Submodule Module.End
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
private theorem ost_d_zero (k : ℕ) :
    DifferentialForm.exteriorDerivative (0 : DifferentialForm I M k) = 0 :=
  (DifferentialForm.exteriorDerivativeLinearMap (IM := I) (M := M) k).map_zero

private theorem ost_coeff_inl [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (i : TensorEigenIdx g 0 0) :
    ⟪ostJointBasis g (Sum.inl i),
      evenFormToL2 g (evenSignatureOperator3 g o (ostU g o (Sum.inl i)))⟫
      = 0 := by
  rw [← ost_hU g o, inner_evenFormToL2]
  change metricFormL2Inner g (hodge3ZeroFormEigenform g i)
      (evenSignatureOperator3 g o (hodge3ZeroFormEigenform g i, 0)).1 +
    metricFormL2Inner g 0 (evenSignatureOperator3 g o (hodge3ZeroFormEigenform g i, 0)).2 = 0
  rw [evenSignatureOperator3_apply_zeroForm, metricFormL2Inner_zero_left]
  change metricFormL2Inner g (hodge3ZeroFormEigenform g i) 0 + 0 = 0
  rw [metricFormL2Inner_zero_right, add_zero]

private theorem ost_coeff_inr [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (j : ostIdx2 g) :
    ⟪ostJointBasis g (Sum.inr j),
      evenFormToL2 g (evenSignatureOperator3 g o (ostU g o (Sum.inr j)))⟫
      = 2 * metricFormL2Inner g (hodge3TwoFormEigenform g o j)
        (DifferentialForm.exteriorDerivative (metricHodgeStar3Two g o
          (hodge3TwoFormEigenform g o j))) := by
  rw [← ost_hU g o, inner_evenFormToL2]
  change metricFormL2Inner g 0
      (evenSignatureOperator3 g o (0, Real.sqrt 2 • hodge3TwoFormEigenform g o j)).1 +
    metricFormL2Inner g (Real.sqrt 2 • hodge3TwoFormEigenform g o j)
      (evenSignatureOperator3 g o (0, Real.sqrt 2 • hodge3TwoFormEigenform g o j)).2 = _
  rw [evenSignatureOperator3_apply, metricFormL2Inner_zero_left, zero_add]
  change metricFormL2Inner g (Real.sqrt 2 • hodge3TwoFormEigenform g o j)
    (metricHodgeStar3One g o (DifferentialForm.exteriorDerivative 0) +
      DifferentialForm.exteriorDerivative (metricHodgeStar3Two g o
        (Real.sqrt 2 • hodge3TwoFormEigenform g o j))) = _
  rw [ost_d_zero, map_zero, zero_add, map_smul, DifferentialForm.exteriorDerivative_smul,
    metricFormL2Inner_smul_left, metricFormL2Inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Signed heat trace of the odd signature operator.** On a closed oriented Riemannian
three-manifold the even-form odd signature operator `B` has a Hilbert eigenbasis of smooth even
forms with eigenvalues `lam` (finite multiplicities, gap, polynomial growth), and for every
`t > 0` its signed heat trace `∑ lam e^{-t lam²} = Tr (B e^{-tB²})` equals
`Tr (d⋆ e^{-tΔ₂}) = ∑ⱼ ⟨ψⱼ, d⋆ψⱼ⟩ e^{-tλⱼ}` over the smooth two-form Hodge eigenbasis
`ψⱼ = √2 · hodge3TwoFormEigenform`, with Hodge eigenvalues `λⱼ = μⱼ⁻¹ - (‖W‖ + 1)`. -/
theorem exists_evenSignatureOperator3_eigenbasis_signedHeatTrace
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (evenFormL2 g))
      (φ : ι → DifferentialForm I M 0 × DifferentialForm I M 2) (lam : ι → ℝ),
      (∀ i, evenFormToL2 g (φ i) = b i) ∧
      (∀ i, evenSignatureOperator3 g o (φ i) = lam i • φ i) ∧
      (∀ L : ℝ, {i | |lam i| ≤ L}.Finite) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ i, lam i = 0 ∨ c ≤ |lam i|) ∧
      (∃ σ : ℝ, 0 < σ ∧ Summable fun i => |lam i| ^ (-σ)) ∧
      (∀ t : ℝ, 0 < t → signedHeatTrace lam t =
        ((∑' j : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
            Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)),
          2 * metricFormL2Inner g (hodge3TwoFormEigenform g o j)
            (DifferentialForm.exteriorDerivative (metricHodgeStar3Two g o
              (hodge3TwoFormEigenform g o j))) *
            Real.exp (-((j.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) :
              ℝ) : ℂ)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  have hfib (μ : ℝ) : {k | ostEll g k = μ}.Finite :=
    (ost_ell_finite g o μ).subset (fun k hk => le_of_eq hk)
  have hsymB : ∀ u v, ⟪evenFormToL2 g (evenSignatureOperator3 g o u), evenFormToL2 g v⟫ =
      ⟪evenFormToL2 g u, evenFormToL2 g (evenSignatureOperator3 g o v)⟫ := fun u v => by
    rw [inner_evenFormToL2, inner_evenFormToL2]
    exact evenSignatureOperator3_symmetric g o u v
  obtain ⟨f, V, ν, hJV, hTV, hν, htr⟩ := exists_hilbertBasis_eigen_of_sq_eq_diagonal_trace
    (ostJointBasis g) (ostEll g) hfib (evenFormToL2 g) (evenFormToL2_injective g) (ostU g o)
    (ost_hU g o) (evenSignatureOperator3 g o) hsymB (ost_hsq g o)
  have hsq (k : TensorEigenIdx g 0 0 ⊕ ostIdx2 g) : |ν k| ^ 2 = ostEll g k := by
    rw [sq_abs, hν]
  obtain ⟨c, hc, hgap⟩ := exists_gap_of_finite_sublevels (ostEll g) (ost_ell_nonneg g o)
    (ost_ell_finite g o)
  obtain ⟨p, hp, hsum⟩ := ost_ell_summable g o
  refine ⟨_, f, V, ν, hJV, hTV, fun L => ?_, ⟨Real.sqrt c, Real.sqrt_pos.mpr hc, fun k => ?_⟩,
    ⟨2 * p, by linarith, ?_⟩, fun t ht => ?_⟩
  · by_cases hL : 0 ≤ L
    · refine (ost_ell_finite g o (L ^ 2)).subset (fun k hk => ?_)
      change |ν k| ≤ L at hk
      change ostEll g k ≤ L ^ 2
      rw [← hsq k]
      exact pow_le_pow_left₀ (abs_nonneg _) hk 2
    · refine Set.finite_empty.subset (fun k hk => ?_)
      change |ν k| ≤ L at hk
      exact absurd ((abs_nonneg _).trans hk) hL
  · rcases hgap k with h | h
    · left
      rw [← hsq k] at h
      exact abs_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h)
    · right
      rw [← hsq k] at h
      calc Real.sqrt c ≤ Real.sqrt (|ν k| ^ 2) := Real.sqrt_le_sqrt h
        _ = |ν k| := Real.sqrt_sq (abs_nonneg _)
  · have hc1 : (0 : ℝ) < 1 + c⁻¹ := by have := inv_pos.mpr hc; linarith
    have hC : 0 ≤ (1 + c⁻¹) ^ p := Real.rpow_nonneg hc1.le _
    refine (hsum.mul_left ((1 + c⁻¹) ^ p)).of_nonneg_of_le
      (fun k => Real.rpow_nonneg (abs_nonneg _) _) (fun k => ?_)
    rcases hgap k with h | h
    · have hz : ν k = 0 := by
        rw [← hsq k] at h
        exact abs_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h)
      rw [hz, abs_zero, Real.zero_rpow (by linarith)]
      exact mul_nonneg hC (Real.rpow_nonneg (by linarith [ost_ell_nonneg g o k]) _)
    · have hℓ : 0 < ostEll g k := lt_of_lt_of_le hc h
      have habs : |ν k| ^ (-(2 * p)) = (ostEll g k) ^ (-p) := by
        rw [show -(2 * p) = 2 * (-p) by ring, Real.rpow_mul (abs_nonneg _), Real.rpow_two, hsq]
      rw [habs]
      have hratio : 1 + ostEll g k ≤ (1 + c⁻¹) * ostEll g k := by
        have : 1 ≤ c⁻¹ * ostEll g k := by
          rw [← div_eq_inv_mul, le_div_iff₀ hc]
          linarith
        nlinarith
      calc (ostEll g k) ^ (-p)
          = ((1 + c⁻¹) * ostEll g k) ^ (-p) * (1 + c⁻¹) ^ p := by
            rw [Real.mul_rpow hc1.le hℓ.le, mul_comm ((1 + c⁻¹) ^ (-p)) _, mul_assoc,
              ← Real.rpow_add hc1, neg_add_cancel, Real.rpow_zero, mul_one]
        _ ≤ (1 + ostEll g k) ^ (-p) * (1 + c⁻¹) ^ p := by
            apply mul_le_mul_of_nonneg_right _ hC
            exact Real.rpow_le_rpow_of_nonpos (by linarith) hratio (by linarith)
        _ = (1 + c⁻¹) ^ p * (1 + ostEll g k) ^ (-p) := by ring
  · -- the signed heat trace
    let cf : TensorEigenIdx g 0 0 ⊕ ostIdx2 g → ℝ := fun k =>
      ⟪ostJointBasis g k, evenFormToL2 g (evenSignatureOperator3 g o (ostU g o k))⟫
    have hnorm_le (x : ℝ) (hx : 0 ≤ x) : x ≤ 1 + x ^ 2 := by nlinarith
    have hcf (k : TensorEigenIdx g 0 0 ⊕ ostIdx2 g) : |cf k| ≤ 1 + ostEll g k := by
      set y := evenFormToL2 g (evenSignatureOperator3 g o (ostU g o k)) with hy
      have h1 : |cf k| ≤ ‖y‖ := by
        have := abs_real_inner_le_norm (ostJointBasis g k) y
        rwa [(ostJointBasis g).orthonormal.1 k, one_mul] at this
      have h2 : ‖y‖ ^ 2 = ostEll g k := by
        have hu1 : ⟪evenFormToL2 g (ostU g o k), evenFormToL2 g (ostU g o k)⟫ = 1 := by
          rw [ost_hU g o, real_inner_self_eq_norm_sq, (ostJointBasis g).orthonormal.1 k, one_pow]
        rw [← real_inner_self_eq_norm_sq, hy, hsymB, ost_hsq g o, inner_evenFormToL2,
          Prod.smul_fst, Prod.smul_snd, metricFormL2Inner_smul_right,
          metricFormL2Inner_smul_right, ← mul_add, ← inner_evenFormToL2, hu1, mul_one]
      have := hnorm_le ‖y‖ (norm_nonneg _)
      rw [h2] at this
      linarith
    have hνb (k : TensorEigenIdx g 0 0 ⊕ ostIdx2 g) : |ν k| ≤ 1 + ostEll g k := by
      have := hnorm_le |ν k| (abs_nonneg _)
      rwa [hsq] at this
    have hS1 := summable_mul_exp_neg_of_summable_rpow (ostEll g) (ost_ell_nonneg g o) hsum
      ν hνb ht
    have hS2 := summable_mul_exp_neg_of_summable_rpow (ostEll g) (ost_ell_nonneg g o) hsum
      cf hcf ht
    have hre : (∑' k, ν k * Real.exp (-(ν k ^ 2) * t)) =
        ∑' k, cf k * Real.exp (-(ostEll g k) * t) := by
      have hrw : (fun k => ν k * Real.exp (-(ν k ^ 2) * t)) =
          fun k => ν k * Real.exp (-(ostEll g k) * t) := by
        funext k
        rw [hν]
      rw [hrw]
      apply tsum_eq_of_fiber_sums (ostEll g) hfib _ _ hS1 hS2
      intro μ
      have hmem (k : TensorEigenIdx g 0 0 ⊕ ostIdx2 g) (hk : k ∈ (hfib μ).toFinset) :
          ostEll g k = μ := (Set.Finite.mem_toFinset (hfib μ)).mp hk
      rw [Finset.sum_congr rfl (fun k hk => by rw [hmem k hk]),
        Finset.sum_congr rfl (fun (k : TensorEigenIdx g 0 0 ⊕ ostIdx2 g) hk => by
          rw [hmem k hk] : ∀ k ∈ (hfib μ).toFinset,
            cf k * Real.exp (-(ostEll g k) * t) = cf k * Real.exp (-μ * t)),
        ← Finset.sum_mul, ← Finset.sum_mul, htr μ]
    have hsplit := Summable.tsum_sum (hS2.comp_injective Sum.inl_injective)
      (hS2.comp_injective Sum.inr_injective)
    have hL : signedHeatTrace ν t = ((∑' k, ν k * Real.exp (-(ν k ^ 2) * t) : ℝ) : ℂ) := by
      unfold signedHeatTrace
      rw [Complex.ofReal_tsum]
      simp only [Complex.ofReal_mul]
    rw [hL, hre, hsplit]
    congr 1
    have hz : (fun i : TensorEigenIdx g 0 0 =>
        cf (Sum.inl i) * Real.exp (-(ostEll g (Sum.inl i)) * t)) = fun _ => 0 := by
      funext i
      change ⟪ostJointBasis g (Sum.inl i),
        evenFormToL2 g (evenSignatureOperator3 g o (ostU g o (Sum.inl i)))⟫ * _ = 0
      rw [ost_coeff_inl, zero_mul]
    rw [hz, tsum_zero, zero_add]
    apply tsum_congr
    intro j
    have hc := ost_coeff_inr g o j
    change cf (Sum.inr j) = _ at hc
    show cf (Sum.inr j) * Real.exp (-(ostEll g (Sum.inr j)) * t) = _
    exact congrArg (fun z => z * Real.exp (-(ostEll g (Sum.inr j)) * t)) hc

end SignedTrace

end IndexTheory
