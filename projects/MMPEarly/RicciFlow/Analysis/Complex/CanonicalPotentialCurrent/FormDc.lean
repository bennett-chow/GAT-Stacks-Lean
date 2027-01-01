/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable, Claude-assisted)
-/
/-
Parent unit L1 (the related development), dᶜ calculus. Elaborated in the final whole-chain run.
No `sorry`, `admit`, `axiom`, `native_decide` or placeholder, and no hypothesis containing its own
conclusion. Fresh parent-authored text (project review).
Base: final statement A05 (sha256 2cdcd1b9…; FC2 unchanged since 71909cd8). Proposed module
`RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.FormDc`.
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-!
# The `dᶜ` calculus: S5 `dᶜ ∘ d = -d ∘ dᶜ`, DD `ddᶜ ∘ d = 0`, agreement with `manifoldDc`

**Flat twist identity** (`extDeriv_twist_comm`). Let `L` be a real operator on `V` with
`L² = -1`, and write `T ω = ω ∘ L` pointwise. For every smooth `β`, `T d T d β = d T d T β` holds
at `z`.
- Pointwise, `T d T ω = (-1)^p · alt (Dω ∘ L)` for every `p`-form `ω`
  (`compCLM_extDeriv_compCLM`). This uses `L² = -1` on the remaining `p` slots.
- Hence both sides become `alt (altCLM ∘ C)` for two bilinear maps, `C₁ = B(L·,·)` and
  `C₂ = B(·,L·)`, where `B = D²β(z)`.
- `C₁ + C₂` is symmetric because `B` is (Schwarz, `ContDiffAt.isSymmSndFDerivAt`).
- Mathlib's `alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric` gives
  `alt (altCLM ∘ (C₁ + C₂)) = 0`. The signs `(-1)^(k+1)` and `(-1)^k` then match.

**Manifold S5.**
- The core identity `J^* d J^* d α = d J^* d J^* α` is checked in the holomorphic chart at
  each point.
- Chart pullbacks commute with `d` (production `chartPullback_exteriorDerivative`) and turn
  `J^*` into `T_{J₀}` (`chartPullback_jPullback`). On the open chart target the inner
  functions agree eventually (`Filter.EventuallyEq.extDeriv_eq`).
- `formDc` then gives S5 through `(-1)^(k+2)/2 = -((-1)^(k+1)/2)`.
- DD follows from S5 and `d² = 0`.
-/

noncomputable section

open Set Filter MeasureTheory Bundle IsManifold ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

namespace ComplexManifold.PotentialCurrent

open DifferentialGeometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge reindex chartTopCoefficient
  chartTopIntegral chartPullback)
open DifferentialGeometry.ComplexDifferential (manifoldDc manifoldDdc)

/-! ## Flat twist identity -/

section Flat

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `T d T ω = (-1)^p · alt (Dω ∘ L)` pointwise, for `L² = -1` and `ω` differentiable at `y`. -/
theorem compCLM_extDeriv_compCLM (L : V →L[ℝ] V) (hL : ∀ v, L (L v) = -v) {p : ℕ}
    {γ : V → V [⋀^Fin p]→L[ℝ] ℝ} {y : V} (hγ : DifferentiableAt ℝ γ y) :
    (_root_.extDeriv (fun w => (γ w).compContinuousLinearMap L) y).compContinuousLinearMap L =
      ((-1 : ℝ) ^ p) • alternatizeUncurryFin ((fderiv ℝ γ y).comp L) := by
  have hT : fderiv ℝ (fun w => (γ w).compContinuousLinearMap L) y =
      (compContinuousLinearMapCLM (ι := Fin p) (F := ℝ) L).comp (fderiv ℝ γ y) :=
    ((compContinuousLinearMapCLM (ι := Fin p) (F := ℝ) L).hasFDerivAt.comp y
      hγ.hasFDerivAt).fderiv
  ext v
  rw [compContinuousLinearMap_apply, _root_.extDeriv, hT, alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.smul_apply, alternatizeUncurryFin_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have harg : (fun j => L (L (Fin.removeNth i v j))) = fun j => (-1 : ℝ) • Fin.removeNth i v j :=
    funext fun j => by rw [hL, neg_one_smul]
  have hterm : ((fderiv ℝ γ y (L (v i))).compContinuousLinearMap L) (Fin.removeNth i (⇑L ∘ v)) =
      ((-1 : ℝ) ^ p) • (fderiv ℝ γ y (L (v i))) (Fin.removeNth i v) := by
    change (fderiv ℝ γ y (L (v i))) (fun j => L (L (Fin.removeNth i v j))) = _
    rw [harg, ContinuousAlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  simp only [ContinuousLinearMap.comp_apply, compContinuousLinearMapCLM_apply]
  rw [Function.comp_apply, hterm, smul_comm]

/-- **Flat twist identity.** For `L² = -1` and `β` smooth near `z`,
`T(d(T(dβ))) = d(T(d(Tβ)))` at `z`, where `T` is pointwise precomposition with `L`. -/
theorem extDeriv_twist_comm (L : V →L[ℝ] V) (hL : ∀ v, L (L v) = -v) {k : ℕ}
    {β : V → V [⋀^Fin k]→L[ℝ] ℝ} {z : V} (hβ : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ β y) :
    (_root_.extDeriv (fun y => (_root_.extDeriv β y).compContinuousLinearMap L) z
      ).compContinuousLinearMap L =
      _root_.extDeriv (fun y => (_root_.extDeriv (fun w => (β w).compContinuousLinearMap L) y
        ).compContinuousLinearMap L) z := by
  have hβz : ContDiffAt ℝ ∞ β z := hβ.self_of_nhds
  set B := fderiv ℝ (fderiv ℝ β) z with hB
  have hsymm : ∀ u w, B u w = B w u := fun u w => hβz.isSymmSndFDerivAt (by simp) u w
  have hdf : DifferentiableAt ℝ (fderiv ℝ β) z :=
    (hβz.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  -- `P f = f ∘ L` on `V →L[ℝ] Alt^k`, and `Q = altCLM ∘ P`.
  let P : (V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ V V (V [⋀^Fin k]→L[ℝ] ℝ)).flip L
  let Q := (alternatizeUncurryFinCLM ℝ V ℝ).comp P
  -- Left side.
  have hext : _root_.extDeriv β = fun y => alternatizeUncurryFinCLM ℝ V ℝ (fderiv ℝ β y) := rfl
  have hdext : DifferentiableAt ℝ (_root_.extDeriv β) z := by
    rw [hext]
    exact (alternatizeUncurryFinCLM ℝ V ℝ).differentiableAt.comp z hdf
  have hDext : fderiv ℝ (_root_.extDeriv β) z = (alternatizeUncurryFinCLM ℝ V ℝ).comp B := by
    rw [hext]
    exact ((alternatizeUncurryFinCLM ℝ V ℝ).hasFDerivAt.comp z hdf.hasFDerivAt).fderiv
  have hLeft := compCLM_extDeriv_compCLM L hL hdext
  rw [hDext, ContinuousLinearMap.comp_assoc] at hLeft
  -- Right side: the inner function is eventually `(-1)^k • Q (fderiv β y)`.
  have hfun : ∀ y, alternatizeUncurryFin ((fderiv ℝ β y).comp L) = Q (fderiv ℝ β y) := by
    intro y
    simp [Q, P]
  have hR : (fun y => (_root_.extDeriv (fun w => (β w).compContinuousLinearMap L) y
      ).compContinuousLinearMap L) =ᶠ[𝓝 z] ((-1 : ℝ) ^ k) • fun y => Q (fderiv ℝ β y) :=
    hβ.mono fun y hy => by
      rw [Pi.smul_apply]
      change (_root_.extDeriv (fun w => (β w).compContinuousLinearMap L) y
        ).compContinuousLinearMap L = _
      rw [compCLM_extDeriv_compCLM L hL (hy.differentiableAt (by simp)), hfun y]
  have hDQ : fderiv ℝ (fun y => Q (fderiv ℝ β y)) z = Q.comp B :=
    (Q.hasFDerivAt.comp z hdf.hasFDerivAt).fderiv
  have hRight : _root_.extDeriv (fun y => (_root_.extDeriv (fun w => (β w).compContinuousLinearMap
      L) y).compContinuousLinearMap L) z =
      ((-1 : ℝ) ^ k) •
        alternatizeUncurryFin ((alternatizeUncurryFinCLM ℝ V ℝ).comp (P.comp B)) := by
    rw [hR.extDeriv_eq, _root_.extDeriv_smul, _root_.extDeriv, hDQ, ContinuousLinearMap.comp_assoc]
  -- Symmetry of `B(L·,·) + B(·,L·)`.
  have hC : ∀ u w, (B.comp L + P.comp B) u w = (B.comp L + P.comp B) w u := by
    intro u w
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, P,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
    rw [hsymm (L u) w, hsymm u (L w), add_comm]
  have h0 := alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric hC
  rw [ContinuousLinearMap.comp_add, alternatizeUncurryFin_add] at h0
  rw [hLeft, hRight, eq_neg_of_add_eq_zero_left h0, smul_neg, pow_succ, mul_neg_one, neg_smul,
    neg_neg]

end Flat

/-! ## Manifold calculus -/

universe uE uM

-- (P002 proof-copy repair) Only the binders these lemmas use (`unusedSectionVars`).
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] ComplexManifold.realIsManifold

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

section Manifold

variable (hJ : JPullbackSmoothStatement (E := E) (M := M))

/-- **Core of S5.** `J^* d J^* d α = d J^* d J^* α`, checked in the holomorphic chart at each
point through the flat twist identity. -/
theorem jPullback_exteriorDerivative_twist {k : ℕ} (α : Form E M k) :
    jPullback hJ (exteriorDerivative (jPullback hJ (exteriorDerivative α))) =
      exteriorDerivative (jPullback hJ (exteriorDerivative (jPullback hJ α))) := by
  apply ContMDiffSection.ext
  intro x
  set c := chartAt E x with hc_def
  have hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x
  have hcR := ComplexManifold.maximalAtlas_real hc
  have he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c c.source := contMDiffOn_of_mem_maximalAtlas hcR
  have hes : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hcR
  have hx : x ∈ c.source := mem_chart_source E x
  have hz : c x ∈ c.target := c.map_source hx
  have hT : c.target ∈ 𝓝 (c x) := c.open_target.mem_nhds hz
  have P1 : ∀ {m : ℕ} (γ : Form E M m) {y : E}, y ∈ c.target →
      chartPullback c (jPullback hJ γ) y = (chartPullback c γ y).compContinuousLinearMap (J₀ E) :=
    fun γ _ hy => chartPullback_jPullback hJ hc γ hy
  have P2 : ∀ {m : ℕ} (γ : Form E M m) {y : E}, y ∈ c.target →
      chartPullback c (exteriorDerivative γ) y = _root_.extDeriv (chartPullback c γ) y :=
    fun γ _ hy => DifferentialForm.chartPullback_exteriorDerivative c he hes γ hy
  have hβ : ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ (chartPullback c α) y :=
    Filter.eventually_of_mem hT fun y hy =>
      (DifferentialForm.contDiffOn_chartPullback c hes α).contDiffAt
        (c.open_target.mem_nhds hy)
  have hLeft : chartPullback c (jPullback hJ (exteriorDerivative
      (jPullback hJ (exteriorDerivative α)))) (c x) =
      (_root_.extDeriv (fun y => (_root_.extDeriv (chartPullback c α) y).compContinuousLinearMap
        (J₀ E)) (c x)).compContinuousLinearMap (J₀ E) := by
    rw [P1 _ hz, P2 _ hz]
    congr 1
    apply Filter.EventuallyEq.extDeriv_eq
    filter_upwards [hT] with y hy
    rw [P1 _ hy, P2 _ hy]
  have hRight : chartPullback c (exteriorDerivative (jPullback hJ (exteriorDerivative
      (jPullback hJ α)))) (c x) =
      _root_.extDeriv (fun y => (_root_.extDeriv (fun w => (chartPullback c α w
        ).compContinuousLinearMap (J₀ E)) y).compContinuousLinearMap (J₀ E)) (c x) := by
    rw [P2 _ hz]
    apply Filter.EventuallyEq.extDeriv_eq
    filter_upwards [hT] with y hy
    rw [P1 _ hy, P2 _ hy]
    congr 1
    apply Filter.EventuallyEq.extDeriv_eq
    filter_upwards [c.open_target.mem_nhds hy] with w hw
    exact P1 α hw
  rw [DifferentialForm.eq_chartPullback_compContinuousLinearMap c he hes
      (jPullback hJ (exteriorDerivative (jPullback hJ (exteriorDerivative α)))) hx,
    DifferentialForm.eq_chartPullback_compContinuousLinearMap c he hes
      (exteriorDerivative (jPullback hJ (exteriorDerivative (jPullback hJ α)))) hx,
    hLeft, hRight, extDeriv_twist_comm (J₀ E) J₀_J₀ hβ]

/-- **S5.** `dᶜ(dα) = -d(dᶜα)` in every degree. -/
theorem formDc_exteriorDerivative {k : ℕ} (α : Form E M k) :
    formDc hJ (exteriorDerivative α) = -exteriorDerivative (formDc hJ α) := by
  unfold formDc
  rw [DifferentialForm.exteriorDerivative_smul, jPullback_exteriorDerivative_twist hJ α,
    ← neg_smul]
  congr 1
  ring

/-- **DD.** `ddᶜ(dξ) = 0` in every degree. -/
theorem formDdc_exteriorDerivative {k : ℕ} (ξ : Form E M k) :
    formDdc hJ (exteriorDerivative ξ) = 0 := by
  unfold formDdc
  rw [formDc_exteriorDerivative, ← neg_one_smul ℝ (exteriorDerivative (formDc hJ ξ)),
    DifferentialForm.exteriorDerivative_smul, DifferentialForm.exteriorDerivative_sq, smul_zero]

variable [FiniteDimensional ℂ E] in
/-- On functions, `formDc` is the production `manifoldDc`: `dᶜψ = -dψ ∘ J / 2`. -/
theorem formDc_ofFunction (ψ : M → ℝ) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ) :
    formDc hJ (DifferentialForm.ofFunction ψ hψ) = manifoldDc (J (E := E) (M := M)) ψ hψ := by
  apply ComplexDifferential.eq_manifoldDc_of_apply
  intro x v
  have hd : (exteriorDerivative (DifferentialForm.ofFunction ψ hψ) x)
      (fun _ : Fin 1 => J x v) = mvfderiv 𝓘(ℝ, E) ψ x (J x v) :=
    DifferentialForm.exteriorDerivative_ofFunction_apply ψ hψ x (J x v)
  have hv : (fun i : Fin 1 => J x (![v] i)) = fun _ : Fin 1 => J x v :=
    funext fun i => by rw [Subsingleton.elim i 0]; rfl
  unfold formDc
  rw [jPullback_zero_degree]
  change ((-1 : ℝ) ^ (0 + 1) / 2) • (exteriorDerivative (DifferentialForm.ofFunction ψ hψ) x)
      (fun i : Fin 1 => J x (![v] i)) = _
  rw [hv, hd, smul_eq_mul]
  ring

variable [FiniteDimensional ℂ E] in
/-- On functions, `formDdc` is the production `manifoldDdc`. -/
theorem formDdc_ofFunction (ψ : M → ℝ) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ) :
    formDdc hJ (DifferentialForm.ofFunction ψ hψ) = manifoldDdc (J (E := E) (M := M)) ψ hψ := by
  unfold formDdc
  rw [formDc_ofFunction]
  rfl

end Manifold

end ComplexManifold.PotentialCurrent
