import IndexTheory.Analysis.CompactSelfAdjointEigenbasis
import IndexTheory.Analysis.AbstractMcKeanSinger

/-!
# McKean–Singer from equal multiplicities

Let `T₁, T₂` be injective compact self-adjoint operators on separable real Hilbert spaces, with
diagonal sums `τ₁, τ₂` over every countable Hilbert basis. If every eigenvalue `μ ≠ 1` has the same
multiplicity for `T₁` and `T₂`, then `τ₁ − τ₂ = dim ker(T₁ − 1) − dim ker(T₂ − 1)`.

The multiplicities agree when there are injective linear maps between the eigenspaces in both
directions (**S6, abstract**, `trace_sub_eq_of_intertwiners`): for heat operators these are `D` and `D*` restricted to the eigenspaces,
injective by the energy identity `‖D f‖² = μ ‖f‖²` with `μ > 0`.
-/

noncomputable section

open Module.End Set
open scoped InnerProductSpace

namespace IndexTheory

namespace AbstractMSMult

section One

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- The index of the eigenbasis: eigenvalues with multiplicity. -/
abbrev EIdx (T : H →L[ℝ] H) : Type :=
  Σ μ : Eigenvalues T.toLinearMap, Fin (Module.finrank ℝ (eigenspace T.toLinearMap μ))

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem ne_zero_of_hasEigenvalue {T : H →L[ℝ] H} (hi : Function.Injective T) {μ : ℝ}
    (h : HasEigenvalue T.toLinearMap μ) : μ ≠ 0 := by
  rintro rfl
  rw [hasEigenvalue_iff, eigenspace_zero, LinearMap.ker_eq_bot.mpr hi] at h
  exact h rfl

variable (T : H →L[ℝ] H) (hc : IsCompactOperator T) (hs : IsSelfAdjoint T)
  (hi : Function.Injective T)

include hc hs hi in
/-- Over the eigenbasis, the diagonal sum is the sum of the eigenvalues with multiplicity. -/
theorem hasSum_eigenvalues {τ : ℝ}
    (htr : ∀ (ι : Type) [Countable ι] (e : HilbertBasis ι ℝ H),
      HasSum (fun i => ⟪T (e i), e i⟫_ℝ) τ) :
    HasSum (fun i : EIdx T => ((i.1 : Eigenvalues T.toLinearMap) : ℝ)) τ := by
  set e := Analysis.injectiveCompactSelfAdjointEigenbasis T hc hs hi
  have : Countable (EIdx T) := AbstractMS.countable_of_orthonormal e.orthonormal
  convert htr (EIdx T) e using 1
  funext i
  rw [Analysis.injectiveCompactSelfAdjointEigenbasis_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq, e.orthonormal.1 i]
  ring

include hc hs hi in
/-- The diagonal sum splits as `dim ker(T − 1)` plus the eigenvalues different from `1`. -/
theorem eq_finrank_add_tsum {τ : ℝ}
    (htr : ∀ (ι : Type) [Countable ι] (e : HilbertBasis ι ℝ H),
      HasSum (fun i => ⟪T (e i), e i⟫_ℝ) τ) :
    τ = Module.finrank ℝ (eigenspace T.toLinearMap 1) +
      ∑' i : {i : EIdx T // ((i.1 : Eigenvalues T.toLinearMap) : ℝ) ≠ 1},
        ((i.1.1 : Eigenvalues T.toLinearMap) : ℝ) := by
  have h := hasSum_eigenvalues T hc hs hi htr
  set f : EIdx T → ℝ := fun i => ((i.1 : Eigenvalues T.toLinearMap) : ℝ) with hf
  set s : Set (EIdx T) := {i | f i = 1} with hs_def
  have hfin : ∑' i : s, f i = Module.finrank ℝ (eigenspace T.toLinearMap 1) := by
    have hone : ∑' i : s, f i = ∑' _ : s, (1 : ℝ) := tsum_congr fun i => i.2
    rw [hone]
    by_cases h1 : HasEigenvalue T.toLinearMap 1
    · set μ₁ : Eigenvalues T.toLinearMap := ⟨1, h1⟩
      have es : s ≃ Fin (Module.finrank ℝ (eigenspace T.toLinearMap μ₁)) :=
        (Equiv.subtypeEquivRight fun i => by
          show f i = 1 ↔ i.1 = μ₁
          constructor
          · intro h
            exact Subtype.ext h
          · intro h
            rw [hf]
            simp only [h]
            rfl).trans (Equiv.sigmaSubtype μ₁)
      rw [← es.symm.tsum_eq, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      rfl
    · have : IsEmpty s := ⟨fun i => h1 (by
        have h2 : HasEigenvalue T.toLinearMap ((i.1.1 : Eigenvalues T.toLinearMap) : ℝ) :=
          i.1.1.2
        have h3 : ((i.1.1 : Eigenvalues T.toLinearMap) : ℝ) = 1 := i.2
        rw [h3] at h2
        exact h2)⟩
      rw [tsum_empty]
      rw [hasEigenvalue_iff, not_not] at h1
      rw [h1, finrank_bot]
      simp
  have hsplit := Summable.tsum_add_tsum_compl (s := s) (h.summable.subtype s) (h.summable.subtype sᶜ)
  rw [h.tsum_eq, hfin] at hsplit
  rw [← hsplit]
  rfl

end One

section Two

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [TopologicalSpace.SeparableSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  [CompleteSpace H₂] [TopologicalSpace.SeparableSpace H₂]
  {T₁ : H₁ →L[ℝ] H₁} {T₂ : H₂ →L[ℝ] H₂}

omit [TopologicalSpace.SeparableSpace H₁] [CompleteSpace H₂] [TopologicalSpace.SeparableSpace H₂] in
theorem hasEigenvalue_of_finrank_eq (hc₁ : IsCompactOperator T₁) (hi₁ : Function.Injective T₁)
    {μ : ℝ} (h1 : HasEigenvalue T₁.toLinearMap μ)
    (heq : Module.finrank ℝ (eigenspace T₁.toLinearMap μ) =
      Module.finrank ℝ (eigenspace T₂.toLinearMap μ)) :
    HasEigenvalue T₂.toLinearMap μ := by
  have hμ : μ ≠ 0 := ne_zero_of_hasEigenvalue hi₁ h1
  have := ContinuousLinearMap.finite_dimensional_eigenspace hc₁ μ hμ
  rw [hasEigenvalue_iff] at h1 ⊢
  intro h2
  rw [h2, finrank_bot] at heq
  exact h1 (Submodule.finrank_eq_zero.mp heq)

/-- Matching the eigenvalues different from `1`. -/
def eigEquiv (hc₁ : IsCompactOperator T₁) (hi₁ : Function.Injective T₁)
    (hc₂ : IsCompactOperator T₂) (hi₂ : Function.Injective T₂)
    (hmult : ∀ μ : ℝ, μ ≠ 1 → Module.finrank ℝ (eigenspace T₁.toLinearMap μ) =
      Module.finrank ℝ (eigenspace T₂.toLinearMap μ)) :
    {μ : Eigenvalues T₁.toLinearMap // (μ : ℝ) ≠ 1} ≃
      {μ : Eigenvalues T₂.toLinearMap // (μ : ℝ) ≠ 1} where
  toFun μ := ⟨⟨μ.1.1, hasEigenvalue_of_finrank_eq hc₁ hi₁ μ.1.2 (hmult _ μ.2)⟩, μ.2⟩
  invFun μ := ⟨⟨μ.1.1, hasEigenvalue_of_finrank_eq hc₂ hi₂ μ.1.2 (hmult _ μ.2).symm⟩, μ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Matching the eigenbasis indices away from the eigenvalue `1`, preserving eigenvalues. -/
def complEquiv (hc₁ : IsCompactOperator T₁) (hi₁ : Function.Injective T₁)
    (hc₂ : IsCompactOperator T₂) (hi₂ : Function.Injective T₂)
    (hmult : ∀ μ : ℝ, μ ≠ 1 → Module.finrank ℝ (eigenspace T₁.toLinearMap μ) =
      Module.finrank ℝ (eigenspace T₂.toLinearMap μ)) :
    {i : EIdx T₁ // ((i.1 : Eigenvalues T₁.toLinearMap) : ℝ) ≠ 1} ≃
      {i : EIdx T₂ // ((i.1 : Eigenvalues T₂.toLinearMap) : ℝ) ≠ 1} :=
  (Equiv.subtypeSigmaEquiv (fun μ : Eigenvalues T₁.toLinearMap =>
      Fin (Module.finrank ℝ (eigenspace T₁.toLinearMap μ))) (fun μ => (μ : ℝ) ≠ 1)).trans
    ((Equiv.sigmaCongr (eigEquiv hc₁ hi₁ hc₂ hi₂ hmult)
      (fun μ => finCongr (hmult μ.1.1 μ.2))).trans
      (Equiv.subtypeSigmaEquiv (fun μ : Eigenvalues T₂.toLinearMap =>
        Fin (Module.finrank ℝ (eigenspace T₂.toLinearMap μ))) (fun μ => (μ : ℝ) ≠ 1)).symm)

/-- **McKean–Singer from equal multiplicities.** -/
theorem trace_sub_eq_of_finrank_eq (hc₁ : IsCompactOperator T₁) (hs₁ : IsSelfAdjoint T₁)
    (hi₁ : Function.Injective T₁) (hc₂ : IsCompactOperator T₂) (hs₂ : IsSelfAdjoint T₂)
    (hi₂ : Function.Injective T₂) {τ₁ τ₂ : ℝ}
    (htr₁ : ∀ (ι : Type) [Countable ι] (e : HilbertBasis ι ℝ H₁),
      HasSum (fun i => ⟪T₁ (e i), e i⟫_ℝ) τ₁)
    (htr₂ : ∀ (ι : Type) [Countable ι] (e : HilbertBasis ι ℝ H₂),
      HasSum (fun i => ⟪T₂ (e i), e i⟫_ℝ) τ₂)
    (hmult : ∀ μ : ℝ, μ ≠ 1 → Module.finrank ℝ (eigenspace T₁.toLinearMap μ) =
      Module.finrank ℝ (eigenspace T₂.toLinearMap μ)) :
    τ₁ - τ₂ = (Module.finrank ℝ (eigenspace T₁.toLinearMap 1) : ℝ) -
      Module.finrank ℝ (eigenspace T₂.toLinearMap 1) := by
  rw [eq_finrank_add_tsum T₁ hc₁ hs₁ hi₁ htr₁, eq_finrank_add_tsum T₂ hc₂ hs₂ hi₂ htr₂]
  have e := (complEquiv hc₁ hi₁ hc₂ hi₂ hmult).tsum_eq
    (fun j : {i : EIdx T₂ // ((i.1 : Eigenvalues T₂.toLinearMap) : ℝ) ≠ 1} =>
      ((j.1.1 : Eigenvalues T₂.toLinearMap) : ℝ))
  rw [← e]
  have e2 : ∑' i : {i : EIdx T₁ // ((i.1 : Eigenvalues T₁.toLinearMap) : ℝ) ≠ 1},
      (((complEquiv hc₁ hi₁ hc₂ hi₂ hmult i).1.1 : Eigenvalues T₂.toLinearMap) : ℝ) =
      ∑' i : {i : EIdx T₁ // ((i.1 : Eigenvalues T₁.toLinearMap) : ℝ) ≠ 1},
        ((i.1.1 : Eigenvalues T₁.toLinearMap) : ℝ) := tsum_congr fun _ => rfl
  rw [e2]
  ring

omit [CompleteSpace H₁] [TopologicalSpace.SeparableSpace H₁] [CompleteSpace H₂]
  [TopologicalSpace.SeparableSpace H₂] in
/-- The energy identity `‖D f‖² = c ‖f‖²` with `c > 0` makes `D` injective. -/
theorem injective_of_norm_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : E →ₗ[ℝ] F) {c : ℝ} (hc : 0 < c)
    (hD : ∀ f, ‖D f‖ ^ 2 = c * ‖f‖ ^ 2) : Function.Injective D := by
  refine (injective_iff_map_eq_zero D).mpr fun f hf => ?_
  have h := hD f
  rw [hf, norm_zero] at h
  have h' : c * ‖f‖ ^ 2 = 0 := by rw [← h]; ring
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp h').resolve_left hc.ne'))

/-- **McKean–Singer from intertwiners** (S6 + the trace identity): `τ₁ − τ₂` is the difference of
the dimensions of the fixed spaces `{T_j f = f}`. -/
theorem trace_sub_eq_of_intertwiners (hc₁ : IsCompactOperator T₁) (hs₁ : IsSelfAdjoint T₁)
    (hi₁ : Function.Injective T₁) (hc₂ : IsCompactOperator T₂) (hs₂ : IsSelfAdjoint T₂)
    (hi₂ : Function.Injective T₂) {τ₁ τ₂ : ℝ}
    (htr₁ : ∀ (ι : Type) [Countable ι] (e : HilbertBasis ι ℝ H₁),
      HasSum (fun i => ⟪T₁ (e i), e i⟫_ℝ) τ₁)
    (htr₂ : ∀ (ι : Type) [Countable ι] (e : HilbertBasis ι ℝ H₂),
      HasSum (fun i => ⟪T₂ (e i), e i⟫_ℝ) τ₂)
    (D : ∀ μ : ℝ, μ ≠ 0 → eigenspace T₁.toLinearMap μ →ₗ[ℝ] eigenspace T₂.toLinearMap μ)
    (hD : ∀ μ (hμ : μ ≠ 0), μ ≠ 1 → Function.Injective (D μ hμ))
    (D' : ∀ μ : ℝ, μ ≠ 0 → eigenspace T₂.toLinearMap μ →ₗ[ℝ] eigenspace T₁.toLinearMap μ)
    (hD' : ∀ μ (hμ : μ ≠ 0), μ ≠ 1 → Function.Injective (D' μ hμ)) :
    τ₁ - τ₂ = (Module.finrank ℝ (eigenspace T₁.toLinearMap 1) : ℝ) -
      Module.finrank ℝ (eigenspace T₂.toLinearMap 1) := by
  refine trace_sub_eq_of_finrank_eq hc₁ hs₁ hi₁ hc₂ hs₂ hi₂ htr₁ htr₂ fun μ hμ1 => ?_
  by_cases h0 : μ = 0
  · subst h0
    rw [eigenspace_zero, eigenspace_zero, LinearMap.ker_eq_bot.mpr hi₁,
      LinearMap.ker_eq_bot.mpr hi₂, finrank_bot, finrank_bot]
  · have := ContinuousLinearMap.finite_dimensional_eigenspace hc₁ μ h0
    have := ContinuousLinearMap.finite_dimensional_eigenspace hc₂ μ h0
    exact le_antisymm (LinearMap.finrank_le_finrank_of_injective (hD μ h0 hμ1))
      (LinearMap.finrank_le_finrank_of_injective (hD' μ h0 hμ1))

end Two

end AbstractMSMult

end IndexTheory
