/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceRadiusTailChildrenProof

/-! # The tested radial identity at level two, over three slice children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_construction_almost_radial`
(line 5751) and `Thm_limit_from_almost_cone`, case `k = 2`, `n = 4`.

`RowSliceRadialTestLevelTwoStatement` is proved over three children:

* `RowSliceRadialTestSliceBoundStatement`: on each closed slice, the exact identity
  `∫ Δ_f (ψ_a ∘ q) dν = 0` with the chain rule and `0 < ψ_a' ≤ 1/a`, `|ψ_a''| ≤ 1/a²` gives
  `∫ L_τ ψ_a(q) dν ≤ a⁻¹ D + a⁻² G`, with the integrand integrable;
* `RowSliceDriftDefectLevelTwoStatement`: `D = ‖Δ_f q - 4 + q/τ‖_{L¹(ν)} → 0`;
* `RowSliceGradientDefectLevelTwoStatement`: `G = ‖|∇q|² - 4q‖_{L¹(ν)} → 0`.

Here `f` is the actual kernel potential and `Δ_f = Δ - ⟨∇f, ∇·⟩`; `2(n - k) = 4`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The two slice defects -/

/-- The slice `L¹(ν)` drift defect `∫ |Δ_f q - 4 + q/τ| dν` at time `t`, with
`f = kernelPotential`, `Δ_f = Δ - ⟨∇f, ∇·⟩`, `τ = T - t`, `q` the almost-radial potential at
scale one and `ν` the conjugate kernel measure of the pole. -/
def rowSliceDriftDefect (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (t : ℝ) : ℝ :=
  ∫ x, |laplacian (LeviCivita (X.data.S.base.metric t)) (X.data.S.base.metric t)
        (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x -
      (X.data.S.base.metric t).inner x
        (gradientFun (X.data.S.base.metric t)
          (kernelPotential X.data.S.base.metric X.kernel t X.time X.data.basepoint) x)
        (gradientFun (X.data.S.base.metric t)
          (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x) -
      4 + almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t x /
        (X.time - t)|
    ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint t

/-- The slice `L¹(ν)` gradient defect `∫ ||∇q|² - 4q| dν` at time `t`. -/
def rowSliceGradientDefect (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (t : ℝ) : ℝ :=
  ∫ x, |normGradSqFun (X.data.S.base.metric t)
        (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x -
      4 * almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t x|
    ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint t

/-! ## The three children -/

/-- **The slice bound of the tested radial integral** (Bamler III, `RF-30-arxiv-2.tex`,
`Thm_limit_from_almost_cone`, lines 5838–5856, with `eq_q_infty_idenitities`, line 5751).
On every slice of age in `[1, 2]` of split static rows, for `a > 0`, the tested integrand is
integrable and `∫ L_τ ψ_a(q) dν ≤ a⁻¹ D + a⁻² G`.

Why it is true. `ν = K dg_t` with `K = (4πτ)^{-n/2} e^{-f} > 0` smooth on the closed slice
(the slice lies strictly inside the kernel slab), so `∇K = -K ∇f` and Green's identity give
`∫ Δ_f u dν = 0` for smooth `u`. Take `u = ψ_a ∘ q`, `ψ_a' = 1/(a + σ_a)` (`ψ_a` smooth since
`σ_a` is); `q` is smooth on the slice since the splitting band at `δ ≤ 1/4`, `r = 1` contains
`[T - 2, T - 1]`. The chain rule `Δ_f u = ψ_a'(q) Δ_f q + ψ_a''(q) |∇q|²` gives
`L_τ ψ_a(q) = Δ_f u + ψ_a'(q) (4 - q/τ - Δ_f q) + ψ_a''(q) (4q - |∇q|²)`, and
`0 < ψ_a' ≤ 1/a`, `|ψ_a''| = σ_a'/(a + σ_a)² ≤ 1/a²` (`0 < σ_a' < 1`). Integrability: all
integrands are continuous on the compact slice and `ν` is finite. No limit is involved. -/
def RowSliceRadialTestSliceBoundStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ a : ℝ, 0 < a → ∀ i,
    Integrable (fun x => radialTestGenerator a ((X i).time - t i)
        (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) (t i) x))
      (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)) ∧
    ∫ x, radialTestGenerator a ((X i).time - t i)
        (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) (t i) x)
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i) ≤
      a⁻¹ * rowSliceDriftDefect (X i) (y i) (t i) +
        a⁻¹ ^ 2 * rowSliceGradientDefect (X i) (y i) (t i)

/-- **The slice drift defect tends to zero** (Bamler III, `RF-30-arxiv-2.tex`,
`Prop_construction_almost_radial`, line 5751, the `Δ_f q` estimate at a slice). Along
`(2, δᵢ, 1)`-split, static and selfsimilar rows with `δᵢ → 0`, at slices of age in `[1, 2]`,
`‖Δ_f q - 4 + q/τ‖_{L¹(ν)} → 0`.

Why it is true. `Δ_f q = 4τ(Δf - |∇f|²) - Σ (2|∇yⱼ|² + 2yⱼ Δ_f yⱼ)`. The almost
selfsimilarity gives `τ(R + Δf) - n/2 → 0` and `τ(2Δf - |∇f|² + R) + f - n - W → 0` in `L¹(ν)`
on the slice, and the staticity gives `τ R → 0`; so `4τ(Δf - |∇f|²) - 2n + 4(f - W) → 0`. The
splitting gives `|∇yⱼ|² → 1`, `Δyⱼ = ∂ₜyⱼ → 0` and `2τ⟨∇f, ∇yⱼ⟩ - yⱼ → 0`, so
`-2yⱼ Δ_f yⱼ → yⱼ²/τ`, with `yⱼ` in `L²(ν)` by the Poincaré inequality. With
`q/τ = 4(f - W) - Σ yⱼ²/τ` the combination tends to zero, `2n - 2k = 4`. The available Lean
estimates (`almostRadial_homogeneous_estimates`) are time-integrated; this is slicewise. -/
def RowSliceDriftDefectLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  Tendsto (fun i => rowSliceDriftDefect (X i) (y i) (t i)) atTop (𝓝 0)

/-- **The slice gradient defect tends to zero** (Bamler III, `RF-30-arxiv-2.tex`,
`Prop_construction_almost_radial`, line 5751, the `|∇q|² - 4q` estimate at a slice). Along
`(2, δᵢ, 1)`-split, static and selfsimilar rows with `δᵢ → 0`, at slices of age in `[1, 2]`,
`‖|∇q|² - 4q‖_{L¹(ν)} → 0`.

Why it is true. `|∇q|² - 4q = 16τ(τ|∇f|² - f + W) - 16τ Σ yⱼ⟨∇f, ∇yⱼ⟩ + 4Σ yⱼ yₗ⟨∇yⱼ, ∇yₗ⟩
+ 4Σ yⱼ²`; selfsimilarity and staticity give `τ|∇f|² - f + W → 0` in `L¹(ν)` on the slice
(`τ(|∇f|² + R) - f + W ≈ 0`, `τR ≈ 0`), the splitting gives `⟨∇yⱼ, ∇yₗ⟩ → δⱼₗ` and
`2τ⟨∇f, ∇yⱼ⟩ - yⱼ → 0` (from `∇yⱼ ≈` the gradient of a linear coordinate of the soliton
potential); the remaining terms cancel. On the model `ℝ² × C(N)`, `|∇q|² = 4q` exactly. -/
def RowSliceGradientDefectLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  Tendsto (fun i => rowSliceGradientDefect (X i) (y i) (t i)) atTop (𝓝 0)

/-! ## The assembly -/

/-- **The tested radial identity at level two, over the three slice children.** The slice
bound `a⁻¹ D + a⁻² G` tends to zero, so it is eventually `< ε`. -/
theorem rowSliceRadialTestLevelTwo_of_children
    (hbound : RowSliceRadialTestSliceBoundStatement.{u} E)
    (hdrift : RowSliceDriftDefectLevelTwoStatement.{u} E)
    (hgrad : RowSliceGradientDefectLevelTwoStatement.{u} E) :
    RowSliceRadialTestLevelTwoStatement.{u} E := by
  intro hdim A X δ y hrows htime hself t hage a ha ε hε
  have hD := hdrift hdim A X δ y hrows htime hself t hage
  have hG := hgrad hdim A X δ y hrows htime hself t hage
  have hsum : Tendsto (fun i => a⁻¹ * rowSliceDriftDefect (X i) (y i) (t i) +
      a⁻¹ ^ 2 * rowSliceGradientDefect (X i) (y i) (t i)) atTop (𝓝 0) := by
    have h := (hD.const_mul a⁻¹).add (hG.const_mul (a⁻¹ ^ 2))
    rwa [mul_zero, mul_zero, add_zero] at h
  filter_upwards [hsum.eventually (gt_mem_nhds hε)] with i hi
  obtain ⟨hint, hle⟩ := hbound hdim A X δ y hrows t hage a ha i
  exact ⟨hint, hle.trans hi.le⟩

end RicciFlow.Bamler.Structure
