import IndexTheory.DeRham.SmoothLocalHomology
import IndexTheory.DeRham.DeRhamTheorem

/-! # Existence of a smooth fundamental class

The analytic fundamental class is a topological one: on a compact oriented manifold, every class
`μ ∈ H_{m+1}(M)` with the integration compatibility (HF) `⟨deRhamHom [η], μ⟩ = ∫ η` is a smooth
fundamental class in the sense of `IsSmoothFundamentalClass` (its image in the local homology
`H_{m+1}(M, M ∖ ψ(B̄(0, r)))` of every positively oriented ball is the class of the test simplex
`ψ ∘ τ`), given two inputs stated as named hypotheses:
* `ChartIntegralFormula g o`: top forms supported in `ψ(B(0, r))` integrate over `M` as over
  `ψ ∘ τ`;
* `LocalHomologyOneDim o`: the local homology at such balls is one-dimensional.

Argument: a positive top form `η₀` supported in `ψ(B(0, r))` (`exists_form_formTSupport_subset_integral_pos`)
has an integration cocycle vanishing on simplices away from the ball, hence a functional on the
local homology, taking the value `∫ η₀ ≠ 0` both on `ψ ∘ τ` (chart formula) and on a cycle
representing `μ` (HF); in a one-dimensional space this forces the two classes to agree
(`eq_of_finrank_eq_one_of_dual`). In particular the de Rham fundamental class
`deRhamFundamentalClass' g o` of `IndexTheory.DeRham.DeRhamTheorem` is a smooth fundamental class
(`isSmoothFundamentalClass_deRhamFundamentalClass'`).
-/

noncomputable section

open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

/-! ### Existence: the analytic fundamental class is a smooth fundamental class -/

section Existence

/-- In a one-dimensional real vector space, two vectors on which a linear functional takes the
same nonzero value are equal. -/
theorem eq_of_finrank_eq_one_of_dual {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hV : Module.finrank ℝ V = 1) (φ : Module.Dual ℝ V) {v w : V} (hw : φ w ≠ 0)
    (h : φ v = φ w) : v = w := by
  obtain ⟨e, -, hspan⟩ := finrank_eq_one_iff'.mp hV
  obtain ⟨a, rfl⟩ := hspan v
  obtain ⟨b, rfl⟩ := hspan w
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  rw [map_smul, smul_eq_mul] at hw
  have hφe : φ e ≠ 0 := right_ne_zero_of_mul hw
  rw [mul_right_cancel₀ hφe h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The linear functional on local relative homology `H_{k+1}(M, A)` induced by a cocycle
vanishing on simplices in `A`. -/
def locRelFunctional {A : Set M} {k : ℕ} (f : SmoothCochain I M (k + 1))
    (hfA : ∀ σ : SmoothSimplex I M (k + 1), (∀ x, σ.1 x ∈ A) → f σ = 0)
    (hδ : smoothCoboundary (k + 1) f = 0) : Module.Dual ℝ (locRelHomology I A (k + 1)) :=
  ((locRelBoundaries I A (k + 1)).liftQ (kroneckerChain I M (k + 1) f)
    (fun _ hc => LinearMap.mem_ker.mpr
      (kroneckerChain_eq_zero_of_mem_locRelBoundaries hfA hδ hc))) ∘ₗ
    (locRelHomology I A (k + 1)).subtype

theorem locRelFunctional_locRelClass {A : Set M} {k : ℕ} (f : SmoothCochain I M (k + 1))
    (hfA : ∀ σ : SmoothSimplex I M (k + 1), (∀ x, σ.1 x ∈ A) → f σ = 0)
    (hδ : smoothCoboundary (k + 1) f = 0) (z : locRelCycles I A (k + 1)) :
    locRelFunctional f hfA hδ (locRelClass I A (k + 1) z) =
      kroneckerChain I M (k + 1) f (z : SmoothChain I M (k + 1)) := rfl

variable [FiniteDimensional ℝ E] [Nontrivial E] [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- **Input (integration).** The chart formula: for every positively oriented ball
parametrisation `ψ` and small `r`, top forms supported in `ψ(B(0, r))` integrate over `M` as over
the oriented test simplex `ψ ∘ τ`. -/
def ChartIntegralFormula {m : ℕ} (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (m + 1)) : Prop :=
  ∀ (ψ : OrientedBallParam m o) (r : ℝ), 0 < r → r < 1 / ((m : ℝ) + 1) →
    ∀ η : DifferentialForm I M (m + 1), formTSupport η ⊆ ψ.toFun '' Metric.ball 0 r →
      integralTopForm g o η = integralSimplex η ψ.simplex

/-- **Input (local homology).** The local relative homology `H_{m+1}(M, M ∖ ψ(B̄(0, r)))` at a
positively oriented ball is one-dimensional. -/
def LocalHomologyOneDim {m : ℕ} (o : ManifoldOrientation I M (m + 1)) : Prop :=
  ∀ (ψ : OrientedBallParam m o) (r : ℝ), 0 < r → r < 1 / ((m : ℝ) + 1) →
    Module.finrank ℝ (locRelHomology I (ψ.ballImage r)ᶜ (m + 1)) = 1

/-- **The local identification.** If `μ` pairs with the de Rham image of every closed top form
to its integral (HF), then for every oriented ball `ψ(B̄(0, r))` at which local homology is
one-dimensional and the chart formula holds, a cycle representing `μ` and the test simplex
`ψ ∘ τ` have the same class in `H_{m+1}(M, M ∖ ψ(B̄(0, r)))`. -/
theorem locRelClass_eq_of_kroneckerPairing_eq_integral {m : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (m + 1))
    {μ : smoothSingularHomology I M (m + 1)}
    (HF : ∀ η : (exteriorDerivativeLinearMap (IM := I) (M := M) (m + 1)).ker,
      kroneckerPairing I M (m + 1) (deRhamHom (m + 1) (closedFormToDeRham (m + 1) η)) μ =
        integralTopForm g o (η : DifferentialForm I M (m + 1)))
    (z : smoothCycles I M (m + 1)) (hz : smoothCycleClass (m + 1) z = μ)
    (ψ : OrientedBallParam m o) {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / ((m : ℝ) + 1))
    (hchart : ∀ η : DifferentialForm I M (m + 1), formTSupport η ⊆ ψ.toFun '' Metric.ball 0 r →
      integralTopForm g o η = integralSimplex η ψ.simplex)
    (hdim : Module.finrank ℝ (locRelHomology I (ψ.ballImage r)ᶜ (m + 1)) = 1) :
    locRelClass I (ψ.ballImage r)ᶜ (m + 1) ⟨z, smoothCycles_le_locRelCycles _ _ z.2⟩ =
      locRelClass I (ψ.ballImage r)ᶜ (m + 1) ⟨Finsupp.single ψ.simplex 1,
        ψ.simplex_mem_locRelCycles hr⟩ := by
  have hball : Metric.ball (0 : Fin (m + 1) → ℝ) r ⊆ ψ.domain := fun y hy =>
    ψ.closedBall_subset (Metric.closedBall_subset_closedBall (by
      have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      linarith) (Metric.ball_subset_closedBall hy))
  have hW : IsOpen (ψ.toFun '' Metric.ball 0 r) := ψ.isOpen_image _ hball Metric.isOpen_ball
  have hne : (ψ.toFun '' Metric.ball 0 r).Nonempty :=
    ⟨ψ.toFun 0, 0, Metric.mem_ball_self hr0, rfl⟩
  obtain ⟨η₀, hsupp, hpos⟩ := exists_form_formTSupport_subset_integral_pos g o hW hne
  have hη₀ : exteriorDerivative η₀ = 0 := exteriorDerivative_eq_zero_of_top o η₀
  have hfA : ∀ σ : SmoothSimplex I M (m + 1), (∀ x, σ.1 x ∈ (ψ.ballImage r)ᶜ) →
      deRhamCochainMap (m + 1) η₀ σ = 0 := fun σ hσ => by
    rw [deRhamCochainMap_apply]
    refine integralSimplex_eq_zero_of_forall η₀ σ fun x => eq_zero_of_not_mem_formTSupport ?_
    intro hx
    obtain ⟨y, hy, hyx⟩ := hsupp hx
    exact hσ x ⟨y, Metric.ball_subset_closedBall hy, hyx⟩
  have hδ : smoothCoboundary (m + 1) (deRhamCochainMap (m + 1) η₀) = 0 := by
    rw [← deRhamCochainMap_exteriorDerivative, hη₀, map_zero]
  have hτ : kroneckerChain I M (m + 1) (deRhamCochainMap (m + 1) η₀)
      (Finsupp.single ψ.simplex 1) = integralTopForm g o η₀ := by
    rw [kroneckerChain_single, one_mul, deRhamCochainMap_apply, hchart η₀ hsupp]
  have hμ : kroneckerChain I M (m + 1) (deRhamCochainMap (m + 1) η₀)
      (z : SmoothChain I M (m + 1)) = integralTopForm g o η₀ := by
    have h := HF ⟨η₀, LinearMap.mem_ker.2 hη₀⟩
    rw [deRhamHom_mk (m + 1) η₀ hη₀, ← hz, kroneckerPairing_apply] at h
    exact h
  refine eq_of_finrank_eq_one_of_dual hdim (locRelFunctional (deRhamCochainMap (m + 1) η₀) hfA hδ)
    ?_ ?_
  · rw [locRelFunctional_locRelClass]
    change kroneckerChain I M (m + 1) (deRhamCochainMap (m + 1) η₀)
      (Finsupp.single ψ.simplex 1) ≠ 0
    rw [hτ]
    exact hpos.ne'
  · rw [locRelFunctional_locRelClass, locRelFunctional_locRelClass]
    change kroneckerChain I M (m + 1) (deRhamCochainMap (m + 1) η₀)
        (z : SmoothChain I M (m + 1)) =
      kroneckerChain I M (m + 1) (deRhamCochainMap (m + 1) η₀) (Finsupp.single ψ.simplex 1)
    rw [hμ, hτ]

/-- **The analytic fundamental class is a smooth fundamental class.** If `μ` satisfies the
integration compatibility (HF), the chart formula holds and local homology at oriented balls is
one-dimensional, then `μ` is a smooth fundamental class for `o`. -/
theorem isSmoothFundamentalClass_of_kroneckerPairing_eq_integral {m : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (m + 1))
    {μ : smoothSingularHomology I M (m + 1)}
    (HF : ∀ η : (exteriorDerivativeLinearMap (IM := I) (M := M) (m + 1)).ker,
      kroneckerPairing I M (m + 1) (deRhamHom (m + 1) (closedFormToDeRham (m + 1) η)) μ =
        integralTopForm g o (η : DifferentialForm I M (m + 1)))
    (hchart : ChartIntegralFormula g o) (hdim : LocalHomologyOneDim o) :
    IsSmoothFundamentalClass o μ := by
  obtain ⟨z, hz⟩ := smoothCycleClass_surjective (I := I) (M := M) (m + 1) μ
  exact ⟨z, hz, fun ψ r hr0 hr => locRelClass_eq_of_kroneckerPairing_eq_integral g o HF z hz ψ
    hr0 hr (hchart ψ r hr0 hr) (hdim ψ r hr0 hr)⟩

end Existence

section Euclidean4

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [CompactSpace M] [T2Space M]

/-- On a closed oriented four-manifold, every class with the analytic fundamental-class property
(HF) is a smooth fundamental class (given the chart formula and one-dimensional local
homology). -/
theorem isSmoothFundamentalClass_of_isDeRhamFundamentalClass
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M (3 + 1))
    {μ : smoothSingularHomology 𝓘(ℝ, Euclidean4) M (3 + 1)}
    (HF : IsDeRhamFundamentalClass g o μ) (hchart : ChartIntegralFormula g o)
    (hdim : LocalHomologyOneDim o) : IsSmoothFundamentalClass o μ :=
  isSmoothFundamentalClass_of_kroneckerPairing_eq_integral g o HF hchart hdim

/-- The de Rham fundamental class of `IndexTheory.DeRham.DeRhamTheorem` is a smooth fundamental
class (given the chart formula, one-dimensional local homology, and finite-dimensional `H⁴_dR`). -/
theorem isSmoothFundamentalClass_deRhamFundamentalClass'
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M (3 + 1))
    [FiniteDimensional ℝ (deRhamCohomology (IM := 𝓘(ℝ, Euclidean4)) (M := M) 4)]
    (hchart : ChartIntegralFormula g o) (hdim : LocalHomologyOneDim o) :
    IsSmoothFundamentalClass o (deRhamFundamentalClass' g o) :=
  isSmoothFundamentalClass_of_isDeRhamFundamentalClass g o
    (isDeRhamFundamentalClass_deRhamFundamentalClass' g o) hchart hdim

end Euclidean4

end IndexTheory.DeRham
