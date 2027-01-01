/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable, Claude-assisted)
-/
/-
Parent unit L1 (the related development), J-pullback. Elaborated in the final whole-chain run.
No `sorry`, `admit`, `axiom`, `native_decide` or placeholder, and no hypothesis containing its own
conclusion. Fresh parent-authored text (project review).
Base: final statement A05 (sha256 2cdcd1b9…; FC1 unchanged since 71909cd8). Proposed module
`RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback`.
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.Cast

/-!
# The J-pullback of forms: obligations O1 and O3, algebra and chart transport

* **O3** `canonicalJ_isComplexI`. The canonical structure is multiplication by `i` in the
  canonical identification `Tₓ M = E`. This copies the 10-line production proof of
  `MixedTrace.canonicalJ_apply` (`ComplexMixedTraceVolume.lean` l.247), which avoids that heavy
  import. Ingredients: the public `chartDerivative_canonicalRealTangentJ` and
  `mfderiv_extChartAt_self`.
* **O1** `jPullbackSmooth`. DG `ContMDiff.alternating_bundle_comp`
  (`Tensor/Alternating/BundleCompSmooth.lean` l.73), applied with `T = α` and `A = J`, both
  smooth sections.
* **Algebra.** Evaluation, `0`, `+`, `•`, `-`, degree `0`, casts and wedges, all pointwise.
* **Chart transport** `chartPullback_jPullback`. In a holomorphic chart, `J^*` becomes
  precomposition with `J₀ = i·`. The proof uses `canonicalRealTangentJ_chart_inverse` and
  `IsInvertible.inverse_apply_eq`.
-/

noncomputable section

open Set Filter MeasureTheory Bundle IsManifold ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

namespace ComplexManifold.PotentialCurrent

open DifferentialGeometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge reindex chartTopCoefficient
  chartTopIntegral chartPullback)

universe uE uM

-- (P002 proof-copy repair) Only the binders these lemmas use (`unusedSectionVars`).
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] ComplexManifold.realIsManifold

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

variable (E) in
/-- Multiplication by `i` on the model, as a real continuous linear map. -/
abbrev J₀ : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ Complex.I

/-- `J₀ ∘ J₀ = -1`. -/
theorem J₀_J₀ (w : E) : J₀ E (J₀ E w) = -w := by
  simp only [J₀, ContinuousLinearMap.lsmul_apply, smul_smul, Complex.I_mul_I, neg_one_smul]

/-! ## O3 -/

/-- **O3.** The canonical complex structure is multiplication by `i` in `Tₓ M = E`. -/
theorem canonicalJ_isComplexI : CanonicalJIsComplexIStatement (E := E) (M := M) := by
  intro x v
  have hd : (ComplexManifold.chartDerivative (chartAt E x) x : E →L[ℝ] E) =
      ContinuousLinearMap.id ℝ E := by
    ext z
    exact congrArg (fun L => L z) (mfderiv_extChartAt_self (I := 𝓘(ℝ, E)) (x := x))
  have h := ComplexManifold.chartDerivative_canonicalRealTangentJ
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x) (mem_chart_source E x) v
  rw [hd] at h
  exact h

/-! ## O1

`jPullbackSmooth` is in the separate module `…CanonicalPotentialCurrent.JPullbackSmooth` (P004
layout repair): it needs DG `Tensor.Alternating.BundleCompSmooth`, which is outside the frozen
provider closure. Nothing below uses it; every lemma takes `hJ` as a hypothesis. -/

/-! ## Algebra -/

section Algebra

variable (hJ : JPullbackSmoothStatement (E := E) (M := M))

/-- Evaluation of the J-pullback. -/
theorem jPullback_apply {k : ℕ} (α : Form E M k) (x : M)
    (v : Fin k → TangentSpace 𝓘(ℝ, E) x) :
    jPullback hJ α x v = α x (fun i => J x (v i)) :=
  rfl

/-- `J^* 0 = 0`. -/
theorem jPullback_zero {k : ℕ} : jPullback hJ (0 : Form E M k) = 0 := by
  apply ContMDiffSection.ext
  intro x
  ext v
  rfl

/-- `J^*` is additive. -/
theorem jPullback_add {k : ℕ} (α β : Form E M k) :
    jPullback hJ (α + β) = jPullback hJ α + jPullback hJ β := by
  apply ContMDiffSection.ext
  intro x
  ext v
  rfl

/-- `J^*` commutes with real scalars. -/
theorem jPullback_smul {k : ℕ} (c : ℝ) (α : Form E M k) :
    jPullback hJ (c • α) = c • jPullback hJ α := by
  apply ContMDiffSection.ext
  intro x
  ext v
  rfl

/-- `J^*` commutes with negation. -/
theorem jPullback_neg {k : ℕ} (α : Form E M k) : jPullback hJ (-α) = -jPullback hJ α := by
  apply ContMDiffSection.ext
  intro x
  ext v
  rfl

/-- On functions (degree `0`), `J^*` is the identity. -/
theorem jPullback_zero_degree (α : Form E M 0) : jPullback hJ α = α := by
  apply ContMDiffSection.ext
  intro x
  ext v
  change α x (fun i => J x (v i)) = α x v
  exact congrArg (α x) (funext fun i => i.elim0)

/-- `J^*` commutes with degree casts. -/
theorem jPullback_castForm {k l : ℕ} (h : k = l) (α : Form E M k) :
    jPullback hJ (castForm h α) = castForm h (jPullback hJ α) := by
  subst h
  rw [castForm_rfl, castForm_rfl]

/-- `J^*` is multiplicative for the wedge product (DG `wedge_product_compContinuousLinearMap`). -/
theorem jPullback_wedge {k l : ℕ} (α : Form E M k) (β : Form E M l) :
    jPullback hJ (wedge α β) = wedge (jPullback hJ α) (jPullback hJ β) := by
  apply ContMDiffSection.ext
  intro x
  exact DifferentialForm.wedge_product_compContinuousLinearMap
    (E := TangentSpace 𝓘(ℝ, E) x) (E' := TangentSpace 𝓘(ℝ, E) x) (α x) (β x) (J x)

/-- `J^* J^* = (-1)^k`. -/
theorem jPullback_jPullback {k : ℕ} (α : Form E M k) :
    jPullback hJ (jPullback hJ α) = ((-1 : ℝ) ^ k) • α := by
  apply ContMDiffSection.ext
  intro x
  ext v
  change α x (fun i => J x (J x (v i))) = ((-1 : ℝ) ^ k) • α x v
  have hv : (fun i => J x (J x (v i))) = fun i => (-1 : ℝ) • v i := by
    funext i
    rw [ComplexManifold.canonicalRealTangentJ_sq, neg_one_smul]
  rw [hv, ContinuousAlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

end Algebra

/-! ## Chart transport -/

section Chart

variable (hJ : JPullbackSmoothStatement (E := E) (M := M))

/-- In a holomorphic chart `c`, the canonical structure at `c.symm z` is carried by the inverse
chart derivative to multiplication by `i`. -/
theorem canonicalJ_mfderiv_symm {c : OpenPartialHomeomorph M E}
    (hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) {z : E} (hz : z ∈ c.target) (w : E) :
    J (c.symm z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z w) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z (J₀ E w) := by
  have hcR := ComplexManifold.maximalAtlas_real hc
  have he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c c.source := contMDiffOn_of_mem_maximalAtlas hcR
  have hes : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hcR
  have hx : c.symm z ∈ c.source := c.map_target hz
  -- The chart derivative at `c.symm z` inverts the inverse-chart derivative at `z`.
  have hcd : ∀ u : E, ComplexManifold.chartDerivative c (c.symm z)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z u) = u := fun u => by
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : M => c y) (c.symm z)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z u) : E) = u
    exact DifferentialForm.mfderiv_mfderiv_symm_apply c he hes hz u
  rw [ComplexManifold.canonicalRealTangentJ_chart_inverse hc hx, hcd w]
  exact (ComplexManifold.chartDerivative_isInvertible hc hx).inverse_apply_eq.mpr
    (hcd (J₀ E w)).symm

/-- In a holomorphic chart, the chart pullback of `J^*α` is the chart pullback of `α`
precomposed with `J₀ = i·`. -/
theorem chartPullback_jPullback {c : OpenPartialHomeomorph M E}
    (hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) {k : ℕ} (α : Form E M k) {z : E} (hz : z ∈ c.target) :
    chartPullback c (jPullback hJ α) z =
      (chartPullback c α z).compContinuousLinearMap (J₀ E) := by
  ext v
  change α (c.symm z) (fun i => J (c.symm z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z (v i))) =
    α (c.symm z) (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z (J₀ E (v i)))
  exact congrArg (α (c.symm z)) (funext fun i => canonicalJ_mfderiv_symm hc hz (v i))

end Chart

end ComplexManifold.PotentialCurrent
