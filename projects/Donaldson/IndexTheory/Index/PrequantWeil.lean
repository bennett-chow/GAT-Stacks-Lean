import IndexTheory.DeRham.SimplexIntegral
import IndexTheory.Index.PrequantPrism
import IndexTheory.Index.PrequantChartBall
import Mathlib.Tactic.Linter

/-!
# Prequantization (S3, S6): Weil potentials on chart balls

Let `Ω` be a two-form and `γ` a smooth singular `1`-cochain on `M` such that `∫Ω - δγ` is
integer-valued, and let `θ` be a global one-form with `dθ = Ω` on a chart ball `U` (whose chart
image is a ball). The Weil cochain `W = ∫θ - γ` has coboundary `∫dθ - δγ = ∫Ω - δγ` on simplices
in `U` (Stokes and locality of the integral, `integralSimplex_congr_of_mem`). Transporting `W` to
the ball by the inverse chart and applying the integral prism there, we obtain a real function
`P` on `M` (the *Weil potential*) such that `W(σ) - (P(σ(1)) - P(σ(0)))` is an integer for every
smooth singular `1`-simplex `σ` in `U` (`exists_weilPotential`). Here `σ(1)` and `σ(0)` are the
vertices `(σ.face 0)(pt)` and `(σ.face 1)(pt)`.
-/

noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory.Index.PrequantizationProof

open IndexTheory.DeRham

/-- The unique point of the standard `0`-simplex. -/
abbrev vertex0 : stdSimplexAff 0 := ⟨0, zero_mem_stdSimplexAff 0⟩

section Locality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The integral of a form over a smooth simplex only depends on the form along the image of
the simplex. -/
theorem integralSimplex_congr_of_mem {k : ℕ} {α β : DifferentialForm I M k} {S : Set M}
    (h : ∀ y ∈ S, α y = β y) (σ : SmoothSimplex I M k) (hσ : ∀ t, σ.1 t ∈ S) :
    integralSimplex α σ = integralSimplex β σ := by
  unfold integralSimplex
  refine integralStd_congr fun t ht => ?_
  have hmem : σ.extension t ∈ S := by
    rw [show σ.extension t = σ.1 ⟨t, ht⟩ from σ.extension_apply ⟨t, ht⟩]
    exact hσ _
  change (α (σ.extension t)).compContinuousLinearMap _ =
    (β (σ.extension t)).compContinuousLinearMap _
  rw [h _ hmem]

end Locality

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Weil potential on a chart ball.** -/
theorem exists_weilPotential (Ω : DifferentialForm 𝓘(ℝ, E) M 2)
    (γ : SmoothCochain 𝓘(ℝ, E) M 1)
    (hint : ∀ σ, deRhamCochainMap 2 Ω σ - smoothCoboundary 1 γ σ ∈ intReal)
    (θ : DifferentialForm 𝓘(ℝ, E) M 1) (x : M) {r : ℝ} (hr : 0 < r)
    (hb : Metric.ball (extChartAt 𝓘(ℝ, E) x x) r ⊆ (extChartAt 𝓘(ℝ, E) x).target)
    (hθ : ∀ y ∈ chartBall E x r, DifferentialForm.exteriorDerivative θ y = Ω y) :
    ∃ P : M → ℝ, ∀ σ : SmoothSimplex 𝓘(ℝ, E) M 1, (∀ t, σ.1 t ∈ chartBall E x r) →
      deRhamCochainMap 1 θ σ - γ σ - (P ((σ.face 0).1 vertex0) - P ((σ.face 1).1 vertex0)) ∈
        intReal := by
  set U := chartBall E x r with hU
  let Φ := chartDiffeomorph 𝓘(ℝ, E) x U (chartBall_subset_source (E := E) x r)
  let ψ : chartImage 𝓘(ℝ, E) x U → M := fun v => ((Φ.symm v : U) : M)
  have hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ := contMDiff_subtype_val.comp Φ.symm.contMDiff
  have hψU : ∀ v, ψ v ∈ U := fun v => (Φ.symm v).2
  let W : SmoothCochain 𝓘(ℝ, E) M 1 := deRhamCochainMap 1 θ - γ
  let W' := smoothPullback ψ hψ 1 W
  have hW' : ∀ τ, smoothCoboundary 1 W' τ ∈ intReal := by
    intro τ
    rw [smoothCoboundary_smoothPullback, smoothPullback_apply]
    have hd : smoothCoboundary 1 W = deRhamCochainMap 2 (DifferentialForm.exteriorDerivative θ) -
        smoothCoboundary 1 γ := by
      rw [map_sub, deRhamCochainMap_exteriorDerivative]
    rw [hd, Pi.sub_apply, deRhamCochainMap_apply,
      integralSimplex_congr_of_mem hθ _ (fun t => hψU _), ← deRhamCochainMap_apply]
    exact hint _
  obtain ⟨P', hP'⟩ := exists_sub_smoothCoboundary_mem_intReal_of_starConvex
    (starConvex_chartImage_chartBall hr hb) (mem_chartImage_chartBall hr hb) W' hW'
  classical
  let P : M → ℝ := fun y => if h : y ∈ U then P' (SmoothSimplex.const (Φ ⟨y, h⟩) 0) else 0
  refine ⟨P, fun σ hσ => ?_⟩
  let τ := (σ.restrict U hσ).pushforward Φ Φ.contMDiff
  have hτ : τ.pushforward ψ hψ = σ := SmoothSimplex.ext fun t => by
    change ((Φ.symm (Φ (⟨σ.1 t, hσ t⟩ : U)) : U) : M) = σ.1 t
    rw [Φ.symm_apply_apply]
  have hface : ∀ j : Fin 2, P' (τ.face j) = P ((σ.face j).1 vertex0) := by
    intro j
    have hm : (σ.face j).1 vertex0 ∈ U := hσ _
    simp only [P, dite_eq_left hm]
    congr 1
    apply SmoothSimplex.ext
    intro t
    obtain rfl : t = vertex0 := Subsingleton.elim _ _
    rfl
  have h1 := hP' τ
  rw [smoothCoboundary_apply, Fin.sum_univ_two, hface 0, hface 1] at h1
  have h2 : W' τ = W σ := by
    change W (τ.pushforward ψ hψ) = W σ
    rw [hτ]
  rw [h2] at h1
  convert h1 using 1
  simp only [W, Pi.sub_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul]
  ring

end IndexTheory.Index.PrequantizationProof

#lint- only unusedArguments simpNF checkType synTaut
