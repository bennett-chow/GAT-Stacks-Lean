import Continuation.SignatureSmoothMayerVietoris.ChainExact

/-! Relative cycles and local homology on the original smooth chains. -/
noncomputable section

open Set Function TopologicalSpace
open DifferentialGeometry
open scoped Topology Manifold ContDiff

namespace IndexTheory.DeRham

/-- A linear map sends chains supported on `s` into `T` once it sends the single simplices
of `s` into `T`. -/
theorem finsupp_map_mem_of_mem_supported {α : Type*} {N : Type*} [AddCommGroup N] [Module ℝ N]
    (φ : (α →₀ ℝ) →ₗ[ℝ] N) {T : Submodule ℝ N} {s : Set α}
    (h : ∀ σ ∈ s, φ (Finsupp.single σ 1) ∈ T) {c : α →₀ ℝ}
    (hc : c ∈ Finsupp.supported ℝ ℝ s) : φ c ∈ T := by
  rw [Finsupp.supported_eq_span_single] at hc
  have hle : Submodule.span ℝ ((fun σ => Finsupp.single σ (1 : ℝ)) '' s) ≤ T.comap φ :=
    Submodule.span_le.2 (by
      rintro _ ⟨σ, hσ, rfl⟩
      exact h σ hσ)
  exact hle hc

section Relative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- Chains carried by `A`: real combinations of smooth simplices with image in `A`. -/
def locChainsIn (A : Set M) (k : ℕ) : Submodule ℝ (SmoothChain I M k) :=
  Finsupp.supported ℝ ℝ {σ | ∀ x, σ.1 x ∈ A}

theorem single_mem_locChainsIn {A : Set M} {k : ℕ} {σ : SmoothSimplex I M k}
    (h : ∀ x, σ.1 x ∈ A) (a : ℝ) : Finsupp.single σ a ∈ locChainsIn I A k :=
  Finsupp.single_mem_supported ℝ a h

theorem smoothBoundary_mem_locChainsIn {A : Set M} {k : ℕ} {c : SmoothChain I M (k + 1)}
    (hc : c ∈ locChainsIn I A (k + 1)) : smoothBoundary k c ∈ locChainsIn I A k := by
  refine finsupp_map_mem_of_mem_supported (smoothBoundary k) (fun σ hσ => ?_) hc
  rw [smoothBoundary_single, one_smul, simplexBoundary]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact single_mem_locChainsIn (fun x => by rw [SmoothSimplex.face_apply]; exact hσ _) 1

variable (I) in
/-- Relative cycles of `(M, A)`: chains whose boundary is carried by `A`. -/
def locRelCycles (A : Set M) : (k : ℕ) → Submodule ℝ (SmoothChain I M k)
  | 0 => ⊤
  | k + 1 => (locChainsIn I A k).comap (smoothBoundary k)

theorem mem_locRelCycles_succ {A : Set M} {k : ℕ} {c : SmoothChain I M (k + 1)} :
    c ∈ locRelCycles I A (k + 1) ↔ smoothBoundary k c ∈ locChainsIn I A k :=
  Iff.rfl

variable (I) in
/-- Relative boundaries of `(M, A)`: boundaries plus chains carried by `A`. -/
def locRelBoundaries (A : Set M) (k : ℕ) : Submodule ℝ (SmoothChain I M k) :=
  LinearMap.range (smoothBoundary (I := I) (M := M) k) ⊔ locChainsIn I A k

theorem mem_locRelBoundaries_iff {A : Set M} {k : ℕ} {c : SmoothChain I M k} :
    c ∈ locRelBoundaries I A k ↔
      ∃ b : SmoothChain I M (k + 1), ∃ a ∈ locChainsIn I A k, c = smoothBoundary k b + a := by
  rw [locRelBoundaries, Submodule.mem_sup]
  constructor
  · rintro ⟨y, ⟨b, rfl⟩, a, ha, rfl⟩
    exact ⟨b, a, ha, rfl⟩
  · rintro ⟨b, a, ha, rfl⟩
    exact ⟨_, ⟨b, rfl⟩, a, ha, rfl⟩

theorem locChainsIn_le_locRelCycles (A : Set M) (k : ℕ) :
    locChainsIn I A k ≤ locRelCycles I A k := by
  intro c hc
  cases k with
  | zero => trivial
  | succ k => exact smoothBoundary_mem_locChainsIn hc

theorem locRelBoundaries_le_locRelCycles (A : Set M) (k : ℕ) :
    locRelBoundaries I A k ≤ locRelCycles I A k := by
  refine sup_le ?_ (locChainsIn_le_locRelCycles A k)
  rintro _ ⟨b, rfl⟩
  cases k with
  | zero => trivial
  | succ k =>
    rw [mem_locRelCycles_succ, smoothBoundary_smoothBoundary]
    exact Submodule.zero_mem _

variable (I) in
/-- Relative smooth singular homology `H_k(M, A) = Z_k(M, A) / B_k(M, A)`, realised as the image
of the relative cycles in `C_k(M) / B_k(M, A)` (relative boundaries are relative cycles,
`locRelBoundaries_le_locRelCycles`). -/
abbrev locRelHomology (A : Set M) (k : ℕ) :
    Submodule ℝ (SmoothChain I M k ⧸ locRelBoundaries I A k) :=
  (locRelCycles I A k).map (locRelBoundaries I A k).mkQ

variable (I) in
/-- The class of a relative cycle. -/
def locRelClass (A : Set M) (k : ℕ) : locRelCycles I A k →ₗ[ℝ] locRelHomology I A k :=
  ((locRelBoundaries I A k).mkQ.comp (locRelCycles I A k).subtype).codRestrict _
    (fun z => Submodule.mem_map_of_mem z.2)

theorem locRelClass_surjective (A : Set M) (k : ℕ) : Function.Surjective (locRelClass I A k) := by
  rintro ⟨_, z, hz, rfl⟩
  exact ⟨⟨z, hz⟩, rfl⟩

theorem locRelClass_eq_zero_iff {A : Set M} {k : ℕ} (z : locRelCycles I A k) :
    locRelClass I A k z = 0 ↔ (z : SmoothChain I M k) ∈ locRelBoundaries I A k := by
  rw [← Submodule.Quotient.mk_eq_zero, Subtype.ext_iff]
  rfl

/-- A relative cocycle (a cocycle vanishing on simplices in `A`) pairs to zero with relative
boundaries. -/
theorem kroneckerChain_eq_zero_of_mem_locRelBoundaries {A : Set M} {k : ℕ}
    {f : SmoothCochain I M (k + 1)} (hfA : ∀ σ : SmoothSimplex I M (k + 1), (∀ x, σ.1 x ∈ A) →
      f σ = 0) (hδ : smoothCoboundary (k + 1) f = 0) {c : SmoothChain I M (k + 1)}
    (hc : c ∈ locRelBoundaries I A (k + 1)) : kroneckerChain I M (k + 1) f c = 0 := by
  obtain ⟨b, a, ha, rfl⟩ := mem_locRelBoundaries_iff.1 hc
  rw [map_add, ← kroneckerChain_smoothCoboundary, hδ, map_zero, LinearMap.zero_apply, zero_add]
  refine (Submodule.mem_bot ℝ).1 (finsupp_map_mem_of_mem_supported (kroneckerChain I M (k + 1) f)
    (T := ⊥) (fun σ hσ => ?_) ha)
  rw [kroneckerChain_single, hfA σ hσ, mul_zero]
  exact Submodule.zero_mem _

/-- Detecting nonzero relative classes: if a relative cocycle pairs nonzero with a relative
cycle, its class is nonzero. -/
theorem locRelClass_ne_zero_of_kroneckerChain_ne_zero {A : Set M} {k : ℕ}
    {f : SmoothCochain I M (k + 1)} (hfA : ∀ σ : SmoothSimplex I M (k + 1), (∀ x, σ.1 x ∈ A) →
      f σ = 0) (hδ : smoothCoboundary (k + 1) f = 0) (z : locRelCycles I A (k + 1))
    (hz : kroneckerChain I M (k + 1) f z ≠ 0) : locRelClass I A (k + 1) z ≠ 0 := by
  intro h
  exact hz (kroneckerChain_eq_zero_of_mem_locRelBoundaries hfA hδ ((locRelClass_eq_zero_iff z).1 h))

theorem smoothCycles_le_locRelCycles (A : Set M) (k : ℕ) :
    smoothCycles I M k ≤ locRelCycles I A k := by
  intro c hc
  cases k with
  | zero => trivial
  | succ k =>
    rw [mem_locRelCycles_succ, mem_smoothCycles_succ.1 hc]
    exact Submodule.zero_mem _

end Relative

end IndexTheory.DeRham
