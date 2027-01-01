import Continuation.DeterminantComparison.Topology.SmoothSingularCochains

/-! The original finite smooth singular chains and their signed boundary. -/
noncomputable section

open Manifold CategoryTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I M) in
/-- Smooth singular real `k`-chains: finitely supported real combinations of smooth singular
`k`-simplices. -/
abbrev SmoothChain (k : ℕ) :=
  SmoothSimplex I M k →₀ ℝ

/-- The boundary of a single smooth simplex, `∑ i, (-1)^i σ.face i`. -/
def simplexBoundary {k : ℕ} (σ : SmoothSimplex I M (k + 1)) : SmoothChain I M k :=
  ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) • Finsupp.single (σ.face i) 1

/-- The boundary of smooth singular chains. -/
def smoothBoundary (k : ℕ) : SmoothChain I M (k + 1) →ₗ[ℝ] SmoothChain I M k :=
  Finsupp.linearCombination ℝ simplexBoundary

theorem smoothBoundary_single {k : ℕ} (σ : SmoothSimplex I M (k + 1)) (a : ℝ) :
    smoothBoundary k (Finsupp.single σ a) = a • simplexBoundary σ :=
  Finsupp.linearCombination_single ℝ a σ

variable (I M) in
/-- The Kronecker evaluation of cochains on chains, `⟨f, c⟩ = ∑ σ, c σ * f σ`; this is the
identification of cochains with the dual of chains (`Finsupp.llift`). -/
def kroneckerChain (k : ℕ) : SmoothCochain I M k →ₗ[ℝ] SmoothChain I M k →ₗ[ℝ] ℝ :=
  (Finsupp.llift ℝ ℝ ℝ (SmoothSimplex I M k)).toLinearMap

theorem kroneckerChain_apply (k : ℕ) (f : SmoothCochain I M k) (c : SmoothChain I M k) :
    kroneckerChain I M k f c = c.sum fun σ r => r * f σ :=
  rfl

theorem kroneckerChain_single (k : ℕ) (f : SmoothCochain I M k) (σ : SmoothSimplex I M k)
    (a : ℝ) : kroneckerChain I M k f (Finsupp.single σ a) = a * f σ := by
  rw [kroneckerChain_apply, Finsupp.sum_single_index (zero_mul _)]

theorem kroneckerChain_injective (k : ℕ) : Function.Injective (kroneckerChain I M k) :=
  (Finsupp.llift ℝ ℝ ℝ (SmoothSimplex I M k)).injective

theorem kroneckerChain_surjective (k : ℕ) : Function.Surjective (kroneckerChain I M k) :=
  (Finsupp.llift ℝ ℝ ℝ (SmoothSimplex I M k)).surjective

/-- Adjointness of the coboundary and the boundary: `⟨δf, c⟩ = ⟨f, ∂c⟩`. -/
theorem kroneckerChain_smoothCoboundary (k : ℕ) (f : SmoothCochain I M k)
    (c : SmoothChain I M (k + 1)) :
    kroneckerChain I M (k + 1) (smoothCoboundary k f) c =
      kroneckerChain I M k f (smoothBoundary k c) := by
  have h : kroneckerChain I M (k + 1) (smoothCoboundary k f) =
      (kroneckerChain I M k f).comp (smoothBoundary k) := by
    apply Finsupp.lhom_ext
    intro σ a
    rw [LinearMap.comp_apply, smoothBoundary_single, LinearMap.map_smul, kroneckerChain_single,
      smoothCoboundary_apply, simplexBoundary, map_sum (kroneckerChain I M k f), smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul, kroneckerChain_single, smul_eq_mul, one_mul]
  exact congrArg (fun L => L c) h

/-- `∂ ∘ ∂ = 0`, deduced from `δ ∘ δ = 0` by duality. -/
theorem smoothBoundary_smoothBoundary (k : ℕ) (c : SmoothChain I M (k + 2)) :
    smoothBoundary k (smoothBoundary (k + 1) c) = 0 := by
  ext τ
  obtain ⟨g, hg⟩ := kroneckerChain_surjective (I := I) (M := M) k (Finsupp.lapply τ)
  have h1 : kroneckerChain I M k g (smoothBoundary k (smoothBoundary (k + 1) c)) = 0 := by
    rw [← kroneckerChain_smoothCoboundary, ← kroneckerChain_smoothCoboundary,
      smoothCoboundary_smoothCoboundary, map_zero, LinearMap.zero_apply]
  rw [hg, Finsupp.lapply_apply] at h1
  rw [h1, Finsupp.coe_zero, Pi.zero_apply]

theorem smoothBoundary_comp_smoothBoundary (k : ℕ) :
    (smoothBoundary (I := I) (M := M) k).comp (smoothBoundary (k + 1)) = 0 :=
  LinearMap.ext fun c => smoothBoundary_smoothBoundary k c

variable (I M) in
/-- The smooth singular real chain complex of `M`. -/
def smoothChainComplex : ChainComplex (ModuleCat ℝ) ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℝ (SmoothChain I M k))
    (fun k => ModuleCat.ofHom (smoothBoundary k))
    (fun k => by
      change ModuleCat.ofHom (smoothBoundary (k + 1)) ≫ ModuleCat.ofHom (smoothBoundary k) = 0
      rw [← ModuleCat.ofHom_comp, smoothBoundary_comp_smoothBoundary, ModuleCat.ofHom_zero])

theorem smoothChainComplex_X (k : ℕ) :
    (smoothChainComplex I M).X k = ModuleCat.of ℝ (SmoothChain I M k) :=
  rfl

theorem smoothChainComplex_d (k : ℕ) :
    (smoothChainComplex I M).d (k + 1) k = ModuleCat.ofHom (smoothBoundary k) :=
  ChainComplex.of_d (X := fun k => ModuleCat.of ℝ (SmoothChain I M k))
    (d := fun k => ModuleCat.ofHom (smoothBoundary k)) k

variable (I M) in
/-- Smooth singular real homology of `M` in degree `k`. -/
def smoothSingularHomology (k : ℕ) : ModuleCat ℝ :=
  (smoothChainComplex I M).homology k


end IndexTheory.DeRham
