/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenterConstruct
import RicciFlow.Bamler.Structure.LimitRowGlueCenterConsistencyTransport

/-! # Chart consistency of the centres of mass over three children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21), gluing of the chartwise maps; Hamilton 1995, *A compactness property for
solutions of the Ricci flow*, §4 (the centre of mass is intrinsic).

`limitRowGlueCenterChartConsistency_of_children` proves
`LimitRowGlueCenterChartConsistencyStatement E` (`LimitRowGlueCenterConstruct.lean`, child 3)
from three named children:

1. `LrgccSliceBoundsStatement`: in one chart, uniform slice balls inside the chart region and
   uniform two-sided bounds for the slice metrics `(ψ^α_k)^* g_k`, eventually on compacta;
2. `LrgccActivePointsStatement`: in one chart, the transition points `τ^{αβ}_k q` of nonzero
   weight are eventually uniformly close to `q` and satisfy `ψ^α_k (τ^{αβ}_k x) = ψ^β_k x`;
3. `LrgccChartChangeStatement`: for two charts and a compact set of matched coordinate pairs,
   a chart change `χ_k` with inverse `χ'_k` at a uniform scale, `C¹`, close to the matching,
   with `ψ^α_k ∘ c ∘ c'⁻¹ = ψ^{α₂}_k ∘ c₂ ∘ c₂'⁻¹ ∘ χ_k`, and `ψ^{α₂}_k` injective on the slice.

The proved parts: the isometry identity for the pulled-back Gram matrices from the
`ψ`-compatibility (chain rule, `lrgcc_gram_isometry`), the local transport of the confined
length distances and centre energies (`lrgccCoordEDist_transport`), the identification of the
transported transition points by injectivity, and the uniqueness assembly: with `E₁`, `E₂` the
two energies, `E₁(χ' Θ₂) = E₂(Θ₂) ≤ E₂(χ Θ₁) = E₁(Θ₁)`, so `χ' Θ₂` minimises `E₁` on the
uniqueness ball, hence `χ' Θ₂ = Θ₁` and `Θ₂ = χ Θ₁`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Manifold
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The isometry identity for pulled-back Gram matrices -/

section Gram

variable {I : Set ℝ} {F : MetricFlow.{u} I} {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N]

omit [FiniteDimensional ℝ E] in
/-- The bilinear form of the Gram matrix `lrstGram` at a chart time is the pulled-back metric
`v ↦ g(dΨ v, dΨ v)` of the slice read `Ψ`. -/
private theorem lrgcc_gramToBilin_lrstGram (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (T : ℝ) (ψ : F.SpaceTime → N) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) {σ : ℝ}
    (hσ : σ ∈ c.times) (z v : EuclideanSpace ℝ (Fin c.dim)) :
    gramToBilin (chartModelBasis (EuclideanSpace ℝ (Fin c.dim))) (lrstGram g T ψ c c' (σ, z))
        v v =
      (g (T + σ)).inner (lrstSliceRead ψ c c' σ hσ z)
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead ψ c c' σ hσ) z v)
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead ψ c c' σ hσ) z v) := by
  set b := chartModelBasis (EuclideanSpace ℝ (Fin c.dim))
  set D := mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead ψ c c' σ hσ) z
  let B : EuclideanSpace ℝ (Fin c.dim) →L[ℝ] EuclideanSpace ℝ (Fin c.dim) →L[ℝ] ℝ :=
    ((g (T + σ)).inner (lrstSliceRead ψ c c' σ hσ z)).bilinearComp D D
  have key : gramToBilin b (lrstGram g T ψ c c' (σ, z)) = B := by
    refine ContinuousLinearMap.coe_injective (b.ext fun i => ?_)
    refine ContinuousLinearMap.coe_injective (b.ext fun j => ?_)
    simp only [ContinuousLinearMap.coe_coe, gramToBilin_apply_basis]
    simp only [lrstGram, lrstRowMetricCoord, hσ, ↓reduceDIte]
    rfl
  rw [key]
  rfl

omit [FiniteDimensional ℝ E] in
/-- **The isometry identity.** If the slice reads satisfy `Ψ₁ = Ψ₂ ∘ χ` on an open `U'`, with `χ`
differentiable at `z ∈ U'` and `Ψ₂` differentiable at `χ z`, then `χ` is isometric at `z` for the
bilinear forms of the two Gram matrices. -/
private theorem lrgcc_gram_isometry (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (T : ℝ)
    (ψ₁ ψ₂ : F.SpaceTime → N) (c c₂ : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (c₂' : OpenPartialHomeomorph c₂.Carrier (EuclideanSpace ℝ (Fin c₂.dim))) {σ : ℝ}
    (h₁ : σ ∈ c.times) (h₂ : σ ∈ c₂.times) {U' : Set (EuclideanSpace ℝ (Fin c.dim))}
    (hU' : IsOpen U') {χ : EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c₂.dim)}
    (hcomp : ∀ z ∈ U', lrstSliceRead ψ₁ c c' σ h₁ z = lrstSliceRead ψ₂ c₂ c₂' σ h₂ (χ z))
    {z : EuclideanSpace ℝ (Fin c.dim)} (hz : z ∈ U') (hχ : DifferentiableAt ℝ χ z)
    (hψ : MDifferentiableAt (𝓡 c₂.dim) 𝓘(ℝ, E) (lrstSliceRead ψ₂ c₂ c₂' σ h₂) (χ z))
    (v : EuclideanSpace ℝ (Fin c.dim)) :
    gramToBilin (chartModelBasis (EuclideanSpace ℝ (Fin c₂.dim)))
        (lrstGram g T ψ₂ c₂ c₂' (σ, χ z)) (fderiv ℝ χ z v) (fderiv ℝ χ z v) =
      gramToBilin (chartModelBasis (EuclideanSpace ℝ (Fin c.dim)))
        (lrstGram g T ψ₁ c c' (σ, z)) v v := by
  rw [lrgcc_gramToBilin_lrstGram g T ψ₂ c₂ c₂' h₂, lrgcc_gramToBilin_lrstGram g T ψ₁ c c' h₁]
  have heq : lrstSliceRead ψ₁ c c' σ h₁ =ᶠ[𝓝 z] lrstSliceRead ψ₂ c₂ c₂' σ h₂ ∘ χ :=
    Filter.eventually_of_mem (hU'.mem_nhds hz) hcomp
  have hd := (hψ.hasMFDerivAt.comp z hχ.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq_abuse
    heq
  rw [hd.mfderiv]
  have key : ∀ x : N, x = lrstSliceRead ψ₂ c₂ c₂' σ h₂ (χ z) →
      (g (T + σ)).inner x
          (mfderiv (𝓡 c₂.dim) 𝓘(ℝ, E) (lrstSliceRead ψ₂ c₂ c₂' σ h₂) (χ z) (fderiv ℝ χ z v))
          (mfderiv (𝓡 c₂.dim) 𝓘(ℝ, E) (lrstSliceRead ψ₂ c₂ c₂' σ h₂) (χ z)
            (fderiv ℝ χ z v)) =
        (g (T + σ)).inner (lrstSliceRead ψ₂ c₂ c₂' σ h₂ (χ z))
          (mfderiv (𝓡 c₂.dim) 𝓘(ℝ, E) (lrstSliceRead ψ₂ c₂ c₂' σ h₂) (χ z) (fderiv ℝ χ z v))
          (mfderiv (𝓡 c₂.dim) 𝓘(ℝ, E) (lrstSliceRead ψ₂ c₂ c₂' σ h₂) (χ z)
            (fderiv ℝ χ z v)) := by
    rintro x rfl
    rfl
  exact (key _ (hcomp z hz)).symm

end Gram

/-! ## Slice domains and slice metrics -/

section Defs

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ}

/-- The slice `{x | (σ, x) ∈ lrstChartRegion₀ c c' S}` of a chart region at time `σ` (the
domain of the confined length distance in `LrgccIsCentre`). -/
def lrgccSliceDom {I : Set ℝ} {F : MetricFlow.{u} I} (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) (S : Set F.SpaceTime)
    (σ : ℝ) : Set (EuclideanSpace ℝ (Fin c.dim)) :=
  {x | (σ, x) ∈ lrstChartRegion₀ c c' S}

/-- The slice metric `x ↦ gramToBilin (lrstGram (ψ^α_k) (σ, x))` of `(ψ^α_k)^* g_k(T_k + σ)` in
the chart `(c, c')`, as in `LrgccIsCentre`. -/
def lrgccMetric (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ) (α : A.ι) (k : ℕ)
    (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) (σ : ℝ) :
    EuclideanSpace ℝ (Fin c.dim) →
      EuclideanSpace ℝ (Fin c.dim) →L[ℝ] EuclideanSpace ℝ (Fin c.dim) →L[ℝ] ℝ :=
  fun x => gramToBilin (chartModelBasis (EuclideanSpace ℝ (Fin c.dim)))
    (lrstGram (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (A.map α k) c c' (σ, x))

end Defs

/-! ## The children -/

variable (E) in
/-- **Child 1 (uniform slice balls and metric bounds in one chart).** Over any local atlas with
transition data, for a compact `K` of the chart region over `W_α` there are `r, m > 0` and `L`
such that for large `k` and `q ∈ K`, the ball `B(q.2, r)` lies in the slice of the region at
time `q.1` and `m ‖v‖² ≤ (ψ^α_k)^* g_k (v, v) ≤ L ‖v‖²` on it.

*Why true.* The region is open (`lrgcc_isOpen_region` in `LimitRowGlueCenterConstruct`), so a
compact `r`-thickening `K_r = {(σ, x) : dist x (K-slice) ≤ r}` of `K` in the space direction lies
in it. The chart Gram matrix `lrstChartGram` is continuous (`T.gram_limit_smooth`) and positive
definite on the region (the argument of `LimitRowGlueChartGramSymmPosStatement`: `c.metric σ` is
Riemannian and `dc'⁻¹` is injective on `c'.target`), so on `K_r` it has bounds `2m`, `L/2`; the
`C⁰` part of `T.gram` gives `lrstGram (ψ^α_k) → lrstChartGram` uniformly on `K_r`, hence the
bounds `m`, `L` for large `k` (`gramToBilin_apply` and equivalence of norms on the basis
coordinates). Estimated 150-250 lines. -/
def LrgccSliceBoundsStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ} (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ),
    LimitRowGlueTransition A → ∀ (α : A.ι) (c : R.flow.RegularChart),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ K ⊆ lrstChartRegion₀ c c' (A.dom α), IsCompact K →
    ∃ r : ℝ, 0 < r ∧ ∃ m : ℝ, 0 < m ∧ ∃ L : ℝ, ∀ᶠ k in atTop, ∀ q ∈ K,
      Metric.ball q.2 r ⊆ lrgccSliceDom c c' (A.dom α) q.1 ∧
      ∀ x ∈ Metric.ball q.2 r, ∀ v : EuclideanSpace ℝ (Fin c.dim),
        m * ‖v‖ ^ 2 ≤ lrgccMetric A α k c c' q.1 x v v ∧
          lrgccMetric A α k c c' q.1 x v v ≤ L * ‖v‖ ^ 2

variable (E) in
/-- **Child 2 (active transition points in one chart).** Over any local atlas with transition
data and chartwise weights, for a compact `K` of the chart region over `W_α` and `ε > 0`, for
large `k`, at every `q ∈ K` and every `β` of nonzero weight at `q`, the chart read
`P = lrgcRead τ^{αβ}_k q` lies in `B(q.2, ε)` and `ψ^α_k(c(c'⁻¹ P, σ)) = ψ^β_k(c(c'⁻¹ q.2, σ))`.

*Why true.* By local finiteness (`LrgccWeights`, fourth clause) and compactness only finitely
many `β` have nonzero weight somewhere on `K`; for each, `K_β = K ∩ closure (Ω ∩ supp λ_β)` is
compact and lies in the region over `W_α ∩ W_β` (third clause), and it contains every `q ∈ K`
with `λ_β(q) ≠ 0`. On the compact space-time image `x(K_β) ⊆ W_α ∩ W_β`: `map_eq` gives
`ψ^α_k ∘ τ^{αβ}_k = ψ^β_k` for large `k`; `tendsto` and the openness of `c.toSpaceTime`
(`isOpenEmbedding_toSpaceTime`) and of `c'.source`, with `map_time`, put `τ^{αβ}_k x` in the
chart image at time `σ` with carrier point in `c'.source`, so `c(c'⁻¹ P, σ) = τ^{αβ}_k x`
(`lrgcChartInv_toSpaceTime`); the `C⁰` part of `joint` gives `|P - q.2| < ε`. Estimated
200-300 lines. -/
def LrgccActivePointsStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ} (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (T : LimitRowGlueTransition A) (lam : A.ι → R.flow.SpaceTime → ℝ), LrgccWeights A lam →
    ∀ (α : A.ι) (c : R.flow.RegularChart),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ K ⊆ lrstChartRegion₀ c c' (A.dom α), IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, ∀ q ∈ K, ∀ β, lrgccWeightRead (lam β) c c' q ≠ 0 →
      lrgcRead ((T.trans α β).map k) c c' q ∈ Metric.ball q.2 ε ∧
      ∀ h : q.1 ∈ c.times,
        A.map α k (c.toSpaceTime (c'.symm (lrgcRead ((T.trans α β).map k) c c' q), ⟨q.1, h⟩)) =
          A.map β k (c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩))

variable (E) in
/-- **Child 3 (the chart change at a uniform scale).** In the situation of the core, over every
local atlas with transition data, for two charts `(α, c, c')`, `(α₂, c₂, c₂')` and a compact
set `Q` of matched coordinate pairs (as in `LrgccCentresAgree`), there is `r > 0` such that for
every `δ > 0` there is `ε > 0` with: for large `k` and `p ∈ Q` there are open `U' ⊇ B(p.1.2, r)`,
`V' ⊇ B(p.2.2, r)` and maps `χ : U' → V'`, `χ' : V' → U'`, `C¹` and mutually inverse, with
`χ (B(p.1.2, ε)) ⊆ B(p.2.2, δ)`, `χ' (B(p.2.2, ε)) ⊆ B(p.1.2, δ)`, the slice reads of `ψ^α_k`
and `ψ^{α₂}_k` differentiable on `U'` and `V'`, `ψ^α_k ∘ c ∘ c'⁻¹ = ψ^{α₂}_k ∘ c₂ ∘ c₂'⁻¹ ∘ χ`
on `U'`, and `ψ^{α₂}_k ∘ c₂ ∘ c₂'⁻¹` injective on `V'` (all at the time `p.1.1 = p.2.1`).

*Why true.* The matched points lie in `W_α ∩ W_{α₂} ⊆ ℛ*`, where all charts have dimension
`dim E` and the slice transition `θ = c₂' ∘ c₂⁻¹ ∘ c ∘ c'⁻¹` is a smooth diffeomorphism near the
compact image of `Q` (`H`-concentration of `R.flow`, `IsHConcentrated.transitionsTimeIndependent`,
as in `LimitRowGlueJointRow`). Take `χ_k = lrgcRead τ^{α₂α}_k c₂ c₂' ∘ θ` and
`χ'_k = θ⁻¹ ∘ lrgcRead τ^{αα₂}_k c₂ c₂'` on a fixed compact thickening of `Q` (uniform `r`):
the reads are `C^∞` and `C^∞`-close to the identity (`joint_smooth`, `joint`), so `χ_k → θ` in
`C¹`, uniformly continuous uniformly in `k` (giving `ε` from `δ`). `map_eq` gives
`ψ^{α₂}_k ∘ τ^{α₂α}_k = ψ^α_k` there, hence the composition identity; `eventually_injOn` on the
thickening gives injectivity and, with `map_eq` for `(α, α₂)` and `(α₂, α)`, the inverse
identities; `eventually_slice_smooth` gives differentiability of the slice reads. Estimated
300-400 lines. -/
def LrgccChartChangeStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        ∀ _T : LimitRowGlueTransition A,
        ∀ (α : A.ι) (c : R.flow.RegularChart),
        ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        ∀ (α₂ : A.ι) (c₂ : R.flow.RegularChart),
        ∀ c₂' ∈ atlas (EuclideanSpace ℝ (Fin c₂.dim)) c₂.Carrier,
        ∀ Q : Set ((ℝ × EuclideanSpace ℝ (Fin c.dim)) × (ℝ × EuclideanSpace ℝ (Fin c₂.dim))),
        IsCompact Q →
        (∀ p ∈ Q, p.1 ∈ lrstChartRegion₀ c c' (A.dom α) ∧
          p.2 ∈ lrstChartRegion₀ c₂ c₂' (A.dom α₂) ∧
          ∀ (h₁ : p.1.1 ∈ c.times) (h₂ : p.2.1 ∈ c₂.times),
            c.toSpaceTime (c'.symm p.1.2, ⟨p.1.1, h₁⟩) =
              c₂.toSpaceTime (c₂'.symm p.2.2, ⟨p.2.1, h₂⟩)) →
        ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in atTop, ∀ p ∈ Q,
          ∀ (h₁ : p.1.1 ∈ c.times) (h₂ : p.1.1 ∈ c₂.times),
          ∃ (U' : Set (EuclideanSpace ℝ (Fin c.dim)))
            (V' : Set (EuclideanSpace ℝ (Fin c₂.dim)))
            (χ : EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c₂.dim))
            (χ' : EuclideanSpace ℝ (Fin c₂.dim) → EuclideanSpace ℝ (Fin c.dim)),
            IsOpen U' ∧ IsOpen V' ∧ Metric.ball p.1.2 r ⊆ U' ∧ Metric.ball p.2.2 r ⊆ V' ∧
            ContDiffOn ℝ 1 χ U' ∧ ContDiffOn ℝ 1 χ' V' ∧ MapsTo χ U' V' ∧ MapsTo χ' V' U' ∧
            (∀ z ∈ U', χ' (χ z) = z) ∧ (∀ w ∈ V', χ (χ' w) = w) ∧
            MapsTo χ (Metric.ball p.1.2 ε) (Metric.ball p.2.2 δ) ∧
            MapsTo χ' (Metric.ball p.2.2 ε) (Metric.ball p.1.2 δ) ∧
            (∀ z ∈ U', MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, E)
              (lrstSliceRead (A.map α k) c c' p.1.1 h₁) z) ∧
            (∀ w ∈ V', MDifferentiableAt (𝓡 c₂.dim) 𝓘(ℝ, E)
              (lrstSliceRead (A.map α₂ k) c₂ c₂' p.1.1 h₂) w) ∧
            (∀ z ∈ U', lrstSliceRead (A.map α k) c c' p.1.1 h₁ z =
              lrstSliceRead (A.map α₂ k) c₂ c₂' p.1.1 h₂ (χ z)) ∧
            ∀ w ∈ V', ∀ w' ∈ V', lrstSliceRead (A.map α₂ k) c₂ c₂' p.1.1 h₂ w =
              lrstSliceRead (A.map α₂ k) c₂ c₂' p.1.1 h₂ w' → w = w'

/-! ## The assembly -/

/-- **Chart consistency of the centres of mass over its three children** (uniform slice bounds,
active transition points, the chart change). The isometry identity, the local transport of the
energies and the uniqueness assembly are proved here. -/
theorem limitRowGlueCenterChartConsistency_of_children
    (hbd : LrgccSliceBoundsStatement.{u} E) (hact : LrgccActivePointsStatement.{u} E)
    (hchg : LrgccChartChangeStatement.{u} E) :
    LimitRowGlueCenterChartConsistencyStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A T lam hlam α c c' hc' Θ₁ hΘ₁
    hconv₁ α₂ c₂ c₂' hc₂' Θ₂ hΘ₂ hconv₂ Q hQ hmatch
  have hK₁ : IsCompact (Prod.fst '' Q) := hQ.image continuous_fst
  have hK₂ : IsCompact (Prod.snd '' Q) := hQ.image continuous_snd
  have hK₁s : Prod.fst '' Q ⊆ lrstChartRegion₀ c c' (A.dom α) := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hmatch p hp).1
  have hK₂s : Prod.snd '' Q ⊆ lrstChartRegion₀ c₂ c₂' (A.dom α₂) := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hmatch p hp).2.1
  obtain ⟨r₁, hr₁, hU₁⟩ := hΘ₁ _ hK₁s hK₁
  obtain ⟨r₂, hr₂, hU₂⟩ := hΘ₂ _ hK₂s hK₂
  obtain ⟨ra₁, hra₁, m₁, hm₁, L₁, hB₁⟩ := hbd A T α c c' hc' _ hK₁s hK₁
  obtain ⟨ra₂, hra₂, m₂, hm₂, L₂, hB₂⟩ := hbd A T α₂ c₂ c₂' hc₂' _ hK₂s hK₂
  obtain ⟨rb, hrb, hchgδ⟩ := hchg Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A T α c c'
    hc' α₂ c₂ c₂' hc₂' Q hQ hmatch
  have hr0 : 0 < min (min ra₁ ra₂) rb := lt_min (lt_min hra₁ hra₂) hrb
  have hrr₁ : min (min ra₁ ra₂) rb ≤ ra₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hrr₂ : min (min ra₁ ra₂) rb ≤ ra₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hrrb : min (min ra₁ ra₂) rb ≤ rb := min_le_right _ _
  set r := min (min ra₁ ra₂) rb with hr
  obtain ⟨ρ, hρ, htr⟩ := lrgccCoordEDist_transport (E := EuclideanSpace ℝ (Fin c.dim))
    (F := EuclideanSpace ℝ (Fin c₂.dim)) (L := max L₁ L₂) hr0 (lt_min hm₁ hm₂)
  have hδ : 0 < min (min ρ r) (min r₁ r₂) := lt_min (lt_min hρ hr0) (lt_min hr₁ hr₂)
  have hδρ : min (min ρ r) (min r₁ r₂) ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hδr : min (min ρ r) (min r₁ r₂) ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hδr₁ : min (min ρ r) (min r₁ r₂) ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδr₂ : min (min ρ r) (min r₁ r₂) ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  set δ := min (min ρ r) (min r₁ r₂) with hδdef
  obtain ⟨ε, hε, hchgk⟩ := hchgδ δ hδ
  have hη : 0 < min ε δ := lt_min hε hδ
  have hηε : min ε δ ≤ ε := min_le_left _ _
  have hηδ : min ε δ ≤ δ := min_le_right _ _
  set η := min ε δ with hηdef
  have hc₁ := Metric.tendstoUniformlyOn_iff.1
    (tendstoUniformlyOn_of_cPConvergence (hconv₁ _ hK₁ hK₁s 0)) η hη
  have hc₂ := Metric.tendstoUniformlyOn_iff.1
    (tendstoUniformlyOn_of_cPConvergence (hconv₂ _ hK₂ hK₂s 0)) η hη
  have ha₁ := hact A T lam hlam α c c' hc' _ hK₁s hK₁ η hη
  have ha₂ := hact A T lam hlam α₂ c₂ c₂' hc₂' _ hK₂s hK₂ η hη
  filter_upwards [hU₁, hU₂, hB₁, hB₂, hchgk, hc₁, hc₂, ha₁, ha₂] with k hU₁k hU₂k hB₁k hB₂k
    hchk hc₁k hc₂k ha₁k ha₂k
  rintro ⟨⟨σ, z₁⟩, σ₂, z₂⟩ hp h₁ h₂
  obtain ⟨-, -, hpx⟩ := hmatch _ hp
  have hσ : σ = σ₂ := by
    simpa only [RegularChart.toSpaceTime_time] using
      congrArg (fun x : R.flow.SpaceTime => (x.time : ℝ)) (hpx h₁ h₂)
  subst hσ
  have hmem₁ : ((σ, z₁) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ Prod.fst '' Q := ⟨_, hp, rfl⟩
  have hmem₂ : ((σ, z₂) : ℝ × EuclideanSpace ℝ (Fin c₂.dim)) ∈ Prod.snd '' Q := ⟨_, hp, rfl⟩
  obtain ⟨-, hiff₁⟩ := hU₁k _ hmem₁
  obtain ⟨-, hiff₂⟩ := hU₂k _ hmem₂
  obtain ⟨hsl₁, hbd₁⟩ := hB₁k _ hmem₁
  obtain ⟨hsl₂, hbd₂⟩ := hB₂k _ hmem₂
  obtain ⟨U', V', χ, χ', hU'o, hV'o, hU'b, hV'b, hχ, hχ', hmχ, hmχ', hleft, hright, hεχ, hεχ',
    hdiff₁, hdiff₂, hcompψ, hinj⟩ := hchk _ hp h₁ h₂
  -- the isometry identities
  have hiso : ∀ z ∈ U', ∀ v, lrgccMetric A α₂ k c₂ c₂' σ (χ z) (fderiv ℝ χ z v)
      (fderiv ℝ χ z v) = lrgccMetric A α k c c' σ z v v := fun z hz v =>
    lrgcc_gram_isometry _ _ (A.map α k) (A.map α₂ k) c c₂ c' c₂' h₁ h₂ hU'o hcompψ hz
      ((hχ.contDiffAt (hU'o.mem_nhds hz)).differentiableAt one_ne_zero) (hdiff₂ _ (hmχ hz)) v
  have hcompψ' : ∀ w ∈ V', lrstSliceRead (A.map α₂ k) c₂ c₂' σ h₂ w =
      lrstSliceRead (A.map α k) c c' σ h₁ (χ' w) := fun w hw => by
    rw [hcompψ _ (hmχ' hw), hright w hw]
  have hiso' : ∀ w ∈ V', ∀ v, lrgccMetric A α k c c' σ (χ' w) (fderiv ℝ χ' w v)
      (fderiv ℝ χ' w v) = lrgccMetric A α₂ k c₂ c₂' σ w v v := fun w hw v =>
    lrgcc_gram_isometry _ _ (A.map α₂ k) (A.map α k) c₂ c c₂' c' h₂ h₁ hV'o hcompψ' hw
      ((hχ'.contDiffAt (hV'o.mem_nhds hw)).differentiableAt one_ne_zero) (hdiff₁ _ (hmχ' hw)) v
  -- the metric bounds on the common radius
  have hg₁ : ∀ x ∈ Metric.ball z₁ r, ∀ v : EuclideanSpace ℝ (Fin c.dim),
      min m₁ m₂ * ‖v‖ ^ 2 ≤ lrgccMetric A α k c c' σ x v v ∧
        lrgccMetric A α k c c' σ x v v ≤ max L₁ L₂ * ‖v‖ ^ 2 := fun x hx v => by
    have h := hbd₁ x (Metric.ball_subset_ball hrr₁ hx) v
    have hv : 0 ≤ ‖v‖ ^ 2 := by positivity
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hv).trans h.1,
      h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hv)⟩
  have hg₂ : ∀ x ∈ Metric.ball z₂ r, ∀ v : EuclideanSpace ℝ (Fin c₂.dim),
      min m₁ m₂ * ‖v‖ ^ 2 ≤ lrgccMetric A α₂ k c₂ c₂' σ x v v ∧
        lrgccMetric A α₂ k c₂ c₂' σ x v v ≤ max L₁ L₂ * ‖v‖ ^ 2 := fun x hx v => by
    have h := hbd₂ x (Metric.ball_subset_ball hrr₂ hx) v
    have hv : 0 ≤ ‖v‖ ^ 2 := by positivity
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hv).trans h.1,
      h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hv)⟩
  have hD := htr (lrgccSliceDom c c' (A.dom α) σ) U' (lrgccSliceDom c₂ c₂' (A.dom α₂) σ) V'
    (lrgccMetric A α k c c' σ) (lrgccMetric A α₂ k c₂ c₂' σ) z₁ z₂ χ χ' hU'o hV'o
    ((Metric.ball_subset_ball hrr₁).trans hsl₁) ((Metric.ball_subset_ball hrrb).trans hU'b)
    ((Metric.ball_subset_ball hrr₂).trans hsl₂) ((Metric.ball_subset_ball hrrb).trans hV'b)
    hg₁ hg₂ hχ hχ' hmχ hmχ' hleft hiso hiso'
  -- balls
  have hηr : Metric.ball z₁ η ⊆ U' := (Metric.ball_subset_ball
    ((hηδ.trans hδr).trans hrrb)).trans hU'b
  have hηr₂ : Metric.ball z₂ η ⊆ V' := (Metric.ball_subset_ball
    ((hηδ.trans hδr).trans hrrb)).trans hV'b
  -- the weights agree
  have hw : (fun β => lrgccWeightRead (lam β) c₂ c₂' (σ, z₂)) =
      fun β => lrgccWeightRead (lam β) c c' (σ, z₁) := by
    funext β
    simp only [lrgccWeightRead, lrstChartFun, h₁, h₂, ↓reduceDIte, hpx h₁ h₂]
  -- the active transition points correspond
  have hP : ∀ β, lrgccWeightRead (lam β) c c' (σ, z₁) ≠ 0 →
      lrgcRead ((T.trans α β).map k) c c' (σ, z₁) ∈ Metric.ball z₁ η ∧
      χ (lrgcRead ((T.trans α β).map k) c c' (σ, z₁)) =
        lrgcRead ((T.trans α₂ β).map k) c₂ c₂' (σ, z₂) := by
    intro β hβ
    have hβ₂ : lrgccWeightRead (lam β) c₂ c₂' (σ, z₂) ≠ 0 := by
      rw [show lrgccWeightRead (lam β) c₂ c₂' (σ, z₂) = lrgccWeightRead (lam β) c c' (σ, z₁)
        from congrFun hw β]
      exact hβ
    obtain ⟨hb₁, he₁⟩ := ha₁k _ hmem₁ β hβ
    obtain ⟨hb₂, he₂⟩ := ha₂k _ hmem₂ β hβ₂
    refine ⟨hb₁, hinj _ (hmχ (hηr hb₁)) _ (hηr₂ hb₂) ?_⟩
    have e₀ := hcompψ _ (hηr hb₁)
    unfold lrstSliceRead at e₀ ⊢
    rw [← e₀]
    exact (he₁ h₁).trans ((congrArg (A.map β k) (hpx h₁ h₂)).trans (he₂ h₂).symm)
  -- the energies are transported
  have hE : ∀ y ∈ Metric.ball z₁ ρ, χ y ∈ Metric.ball z₂ ρ →
      coordCenterEnergy (lrgccSliceDom c₂ c₂' (A.dom α₂) σ) (lrgccMetric A α₂ k c₂ c₂' σ)
          (fun β => lrgccWeightRead (lam β) c₂ c₂' (σ, z₂))
          (fun β => lrgcRead ((T.trans α₂ β).map k) c₂ c₂' (σ, z₂)) (χ y) =
        coordCenterEnergy (lrgccSliceDom c c' (A.dom α) σ) (lrgccMetric A α k c c' σ)
          (fun β => lrgccWeightRead (lam β) c c' (σ, z₁))
          (fun β => lrgcRead ((T.trans α β).map k) c c' (σ, z₁)) y := by
    intro y hy hχy
    rw [hw]
    refine lrgccCenterEnergy_congr _ fun β hβ => ?_
    obtain ⟨hb, hχb⟩ := hP β hβ
    rw [← hχb]
    exact hD y hy _ (Metric.ball_subset_ball (hηδ.trans hδρ) hb) hχy
      (Metric.ball_subset_ball hδρ (hεχ (Metric.ball_subset_ball hηε hb)))
  -- the uniqueness assembly
  have hy₁ : Θ₁ k (σ, z₁) ∈ Metric.ball z₁ η := by
    rw [Metric.mem_ball, dist_comm]
    exact hc₁k (σ, z₁) hmem₁
  have hz₂ : Θ₂ k (σ, z₂) ∈ Metric.ball z₂ η := by
    rw [Metric.mem_ball, dist_comm]
    exact hc₂k (σ, z₂) hmem₂
  have hχy₁ : χ (Θ₁ k (σ, z₁)) ∈ Metric.ball z₂ δ :=
    hεχ (Metric.ball_subset_ball hηε hy₁)
  have hχ'z₂ : χ' (Θ₂ k (σ, z₂)) ∈ Metric.ball z₁ δ :=
    hεχ' (Metric.ball_subset_ball hηε hz₂)
  have hχχ' : χ (χ' (Θ₂ k (σ, z₂))) = Θ₂ k (σ, z₂) := hright _ (hηr₂ hz₂)
  have hmin₁ := (hiff₁ _ (Metric.ball_subset_ball ((hηδ.trans hδr₁)) hy₁)).2 rfl
  have hmin₂ := (hiff₂ _ (Metric.ball_subset_ball ((hηδ.trans hδr₂)) hz₂)).2 rfl
  have e₁ := hE _ (Metric.ball_subset_ball hδρ hχ'z₂)
    (by rw [hχχ']; exact Metric.ball_subset_ball (hηδ.trans hδρ) hz₂)
  rw [hχχ'] at e₁
  have e₂ := hE _ (Metric.ball_subset_ball (hηδ.trans hδρ) hy₁)
    (Metric.ball_subset_ball hδρ hχy₁)
  have hle := isMinOn_iff.1 hmin₂ _ (Metric.ball_subset_ball hδr₂ hχy₁)
  have hmin' : IsMinOn (coordCenterEnergy (lrgccSliceDom c c' (A.dom α) σ)
      (lrgccMetric A α k c c' σ) (fun β => lrgccWeightRead (lam β) c c' (σ, z₁))
      (fun β => lrgcRead ((T.trans α β).map k) c c' (σ, z₁))) (Metric.ball z₁ r₁)
      (χ' (Θ₂ k (σ, z₂))) := by
    refine isMinOn_iff.2 fun y hy => ?_
    have h : coordCenterEnergy (lrgccSliceDom c c' (A.dom α) σ)
        (lrgccMetric A α k c c' σ) (fun β => lrgccWeightRead (lam β) c c' (σ, z₁))
        (fun β => lrgcRead ((T.trans α β).map k) c c' (σ, z₁)) (Θ₁ k (σ, z₁)) ≤
      coordCenterEnergy (lrgccSliceDom c c' (A.dom α) σ)
        (lrgccMetric A α k c c' σ) (fun β => lrgccWeightRead (lam β) c c' (σ, z₁))
        (fun β => lrgcRead ((T.trans α β).map k) c c' (σ, z₁)) y := isMinOn_iff.1 hmin₁ y hy
    have h' : coordCenterEnergy (lrgccSliceDom c₂ c₂' (A.dom α₂) σ)
        (lrgccMetric A α₂ k c₂ c₂' σ) (fun β => lrgccWeightRead (lam β) c₂ c₂' (σ, z₂))
        (fun β => lrgcRead ((T.trans α₂ β).map k) c₂ c₂' (σ, z₂)) (Θ₂ k (σ, z₂)) ≤
      coordCenterEnergy (lrgccSliceDom c₂ c₂' (A.dom α₂) σ)
        (lrgccMetric A α₂ k c₂ c₂' σ) (fun β => lrgccWeightRead (lam β) c₂ c₂' (σ, z₂))
        (fun β => lrgcRead ((T.trans α₂ β).map k) c₂ c₂' (σ, z₂)) (χ (Θ₁ k (σ, z₁))) := hle
    linarith
  have heq₁ : χ' (Θ₂ k (σ, z₂)) = Θ₁ k (σ, z₁) :=
    (hiff₁ _ (Metric.ball_subset_ball hδr₁ hχ'z₂)).1 hmin'
  have hχy : χ (Θ₁ k (σ, z₁)) = Θ₂ k (σ, z₂) := by rw [← heq₁, hχχ']
  have hfin := hcompψ _ (hηr hy₁)
  rw [hχy] at hfin
  exact hfin

end RicciFlow.Bamler.Structure
