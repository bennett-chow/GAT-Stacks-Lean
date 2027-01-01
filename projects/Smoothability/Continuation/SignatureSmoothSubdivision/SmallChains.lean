import Continuation.SignatureSmoothSubdivision.SmallHomotopy
import Continuation.SignatureSmoothHomology.Chains

/-! The original inclusion of supported smooth chains and the chain-level small homotopy. -/

noncomputable section
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

section Relative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- Smooth chains carried by a subset `A`: combinations of simplices with image in `A`. -/
def chainsIn (A : Set M) (k : ℕ) : Submodule ℝ (SmoothChain I M k) :=
  Finsupp.supported ℝ ℝ {σ : SmoothSimplex I M k | ∀ x, σ.1 x ∈ A}

theorem single_mem_chainsIn {A : Set M} {k : ℕ} {σ : SmoothSimplex I M k}
    (hσ : ∀ x, σ.1 x ∈ A) (a : ℝ) : Finsupp.single σ a ∈ chainsIn I A k :=
  Finsupp.single_mem_supported ℝ a hσ

theorem chainsIn_le_comap_smoothBoundary (A : Set M) (k : ℕ) :
    chainsIn I A (k + 1) ≤ (chainsIn I A k).comap (smoothBoundary k) := by
  rw [chainsIn, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨σ, hσ, rfl⟩
  change smoothBoundary k (Finsupp.single σ 1) ∈ chainsIn I A k
  rw [smoothBoundary_single, one_smul, simplexBoundary]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (single_mem_chainsIn (fun x => ?_) 1)
  rw [SmoothSimplex.face_apply]
  exact hσ _

theorem smoothBoundary_mem_chainsIn {A : Set M} {k : ℕ} {c : SmoothChain I M (k + 1)}
    (hc : c ∈ chainsIn I A (k + 1)) : smoothBoundary k c ∈ chainsIn I A k :=
  chainsIn_le_comap_smoothBoundary A k hc

end Relative

section SmallChains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (U : ι → Set M)

/-- Push an affine chain in the model simplex forward by the smooth simplex `σ`. -/
def affPush {k m : ℕ} (σ : SmoothSimplex I M k) :
    AffChain (Fin k → ℝ) m →ₗ[ℝ] SmoothChain I M m :=
  Finsupp.lmapDomain ℝ ℝ fun w => σ.affComp w

theorem affPush_single {k m : ℕ} (σ : SmoothSimplex I M k) (w : Fin (m + 1) → Fin k → ℝ)
    (r : ℝ) : affPush σ (Finsupp.single w r) = Finsupp.single (σ.affComp w) r :=
  Finsupp.mapDomain_single

theorem chainEval_eq_kroneckerChain {k m : ℕ} (σ : SmoothSimplex I M k)
    (f : SmoothCochain I M m) (c : AffChain (Fin k → ℝ) m) :
    chainEval σ f c = kroneckerChain I M m f (affPush σ c) := by
  have h : chainEval σ f = (kroneckerChain I M m f).comp (affPush σ) := by
    apply Finsupp.lhom_ext
    intro w r
    rw [LinearMap.comp_apply, affPush_single, chainEval_single, kroneckerChain_single]
  exact LinearMap.congr_fun h c

/-- The chain-level subdivision homotopy, dual to `smallHt`:
`D̂ σ = σ_* (D_{depth σ} [Δ^k])`. -/
def smallChainHt (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) (k : ℕ) :
    SmoothChain I M k →ₗ[ℝ] SmoothChain I M (k + 1) :=
  Finsupp.linearCombination ℝ fun σ : SmoothSimplex I M k =>
    affPush σ (affD _ k (σ.sdDepth hU hcov) (Finsupp.single (stdVert k) 1))

theorem kroneckerChain_smallHt (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) (k : ℕ)
    (f : SmoothCochain I M (k + 1)) (c : SmoothChain I M k) :
    kroneckerChain I M k (smallHt hU hcov k f) c =
      kroneckerChain I M (k + 1) f (smallChainHt U hU hcov k c) := by
  have h : kroneckerChain I M k (smallHt hU hcov k f) =
      (kroneckerChain I M (k + 1) f).comp (smallChainHt U hU hcov k) := by
    apply Finsupp.lhom_ext
    intro σ a
    rw [LinearMap.comp_apply, kroneckerChain_single, smallHt_apply, smallChainHt,
      Finsupp.linearCombination_single, LinearMap.map_smul, smul_eq_mul,
      ← chainEval_eq_kroneckerChain]
  exact LinearMap.congr_fun h c

variable (I) in
/-- Chains of `U`-small simplices. -/
def smallChains (k : ℕ) : Submodule ℝ (SmoothChain I M k) :=
  Finsupp.supported ℝ ℝ {σ : SmoothSimplex I M k | σ.IsSmall U}

/-- **Small chains, chain level**: every chain is homologous to a small chain,
`c - ∂ D̂ c - D̂ ∂ c` is `U`-small. -/
theorem sub_smallChainHt_mem_smallChains (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (k : ℕ) (c : SmoothChain I M (k + 1)) :
    c - smoothBoundary (k + 1) (smallChainHt U hU hcov (k + 1) c) -
      smallChainHt U hU hcov k (smoothBoundary k c) ∈ smallChains I U (k + 1) := by
  classical
  rw [smallChains, Finsupp.mem_supported']
  intro τ hτ
  obtain ⟨f, hf⟩ := kroneckerChain_surjective (I := I) (M := M) (k + 1) (Finsupp.lapply τ)
  have hfv : ∀ ρ : SmoothSimplex I M (k + 1), ρ.IsSmall U → f ρ = 0 := by
    intro ρ hρ
    have h1 := LinearMap.congr_fun hf (Finsupp.single ρ 1)
    rw [kroneckerChain_single, one_mul, Finsupp.lapply_apply] at h1
    rw [h1]
    have hne : ρ ≠ τ := fun h => hτ (h ▸ hρ)
    simp [hne]
  have key := eq_smallHt_of_vanish hU hcov k f hfv
  have h2 : kroneckerChain I M (k + 1) f c =
      kroneckerChain I M (k + 1) f (smoothBoundary (k + 1) (smallChainHt U hU hcov (k + 1) c)) +
        kroneckerChain I M (k + 1) f (smallChainHt U hU hcov k (smoothBoundary k c)) := by
    calc kroneckerChain I M (k + 1) f c
        = kroneckerChain I M (k + 1) (smallHt hU hcov (k + 1) (smoothCoboundary (k + 1) f) +
            smoothCoboundary k (smallHt hU hcov k f)) c := by rw [← key]
      _ = _ := by
        simp only [map_add, LinearMap.add_apply, kroneckerChain_smallHt,
          kroneckerChain_smoothCoboundary]
  rw [hf, Finsupp.lapply_apply, Finsupp.lapply_apply, Finsupp.lapply_apply] at h2
  rw [Finsupp.sub_apply, Finsupp.sub_apply, h2]
  ring

theorem smallChainHt_mem_chainsIn (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    {A : Set M} {k : ℕ} {c : SmoothChain I M k} (hc : c ∈ chainsIn I A k) :
    smallChainHt U hU hcov k c ∈ chainsIn I A (k + 1) := by
  have h : chainsIn I A k ≤ (chainsIn I A (k + 1)).comap (smallChainHt U hU hcov k) := by
    rw [chainsIn, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    change smallChainHt U hU hcov k (Finsupp.single σ 1) ∈ chainsIn I A (k + 1)
    rw [smallChainHt, Finsupp.linearCombination_single, one_smul]
    refine map_mem_of_mem_supported (affPush σ) (fun w hw => ?_) (affD_stdVert_mem k _)
    rw [affPush_single]
    exact single_mem_chainsIn (fun x => by rw [SmoothSimplex.affComp_apply σ w hw]; exact hσ _) 1
  exact h hc

end SmallChains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Every `0`-chain is small for a cover. -/
theorem mem_smallChains_zero {ι : Type*} {𝒰 : ι → Set M} (hcov : ∀ x, ∃ i, x ∈ 𝒰 i)
    (s : SmoothChain I M 0) : s ∈ smallChains I 𝒰 0 := by
  rw [smallChains, Finsupp.mem_supported']
  intro σ hσ
  exact absurd (SmoothSimplex.isSmall_zero hcov σ) hσ

end IndexTheory.DeRham
