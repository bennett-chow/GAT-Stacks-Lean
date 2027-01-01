/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueMapsCoreTendsto
import RicciFlow.Bamler.Structure.LimitRowGlueLocal
import RicciFlow.Bamler.Structure.LimitRowGlueSmoothSlice
import RicciFlow.Bamler.Structure.LimitRowGlueJointSmooth
import RicciFlow.Bamler.Structure.LimitRowGlueSliceMetric
import RicciFlow.Bamler.Structure.LimitRowGlueLocalJointMetricClosed
import RicciFlow.Bamler.Structure.LimitRowGlueJointTime
import RicciFlow.Bamler.Structure.LimitRowGlueLocalDensityClosed
import RicciFlow.Bamler.Structure.LimitRowGlueKernelLocalClosed
import RicciFlow.Bamler.Structure.LimitRowGlueLocalCloseProof
import RicciFlow.Bamler.Structure.LimitRowGlueLocalSeparatedProof

/-! # The local atlas of maps into the rows, with point convergence

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(c),
l.5430; journal Theorem 9.21(c)), proof l.6018–6186, in atlas form.

`limitRowGlueLocalAtlasTendsto_of_tendsto` proves the frozen
`LimitRowGlueLocalAtlasTendstoStatement E` from one chartwise child,
`LimitRowGlueLocalTendstoStatement E` (**point convergence of one atlas member**): for an atlas
member `K` of the window family along `τ`, `x ∈ W_K`, slab times `sₖ → t(x)` and row points
`yₖ` with `d_{g_k(T_k + t(x))}(yₖ, ψ^K_k x) → 0`, the row points `(yₖ, sₖ)` converge to `x`
within `C` along `k ↦ τ k + M`.

*The assembly* (proved here) is that of `limitRowGlueLocalAtlas_of_children`: the window
subsequence `σ' j = σ (j + M) - M`, Theorem 9.21 in atlas form along `σ'`
(`thm921_atlas_of_setting_isOpen`), domains `lrglChartDom (K α)` and maps `lrglMap (K α)`, with
the nine chartwise fields supplied by their closed proofs (`limitRowGlueLocalSliceSmooth`, …,
`limitRowGlueLocalSeparated`). The point-convergence clause at `x ∈ W_α` is the child for the
member `K α` along `τ = σ' ∘ ns`, since `σ (ns k + M) = σ' (ns k) + M`.
`limitRowGlueLocalAtlasTendsto_of_children` is the same assembly over all ten chartwise
statements.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The chartwise child -/

variable (E) in
/-- **Child (point convergence of one atlas member, Bamler II Theorem 9.21(c)).** For an atlas
member `K` of the window family along `τ`, a point `x ∈ W_K`, slab times `sₖ → t(x)` with
`sₖ ∈ [shiftStart, 0)`, and row points `yₖ` with `d_{g_k(T_k + t(x))}(yₖ, ψ^K_k x) → 0`, the
row points `(yₖ, sₖ)` converge to `x` within `C` along `k ↦ τ k + M`.

*Why it is true.* `ψ^K_k(K.lim(p, t)) = φ_k(toCarrier_k p, t)`, and `toCarrier_k` is eventually
an injective local diffeomorphism with `(ψ^K_k)^* g_k → g^∞` (`metric_tendsto`). With
`x = K.lim(p, t(x))`, a closed ball `B̄(p, r)` of the limit chart lies in the chart, and the
capture lemma (`RicciFlow.Geometry.chartBallCapture'`, pulled-back metric `≥ λ g^∞` for large
`k`) shows that `yₖ = ψ^K_k(K.lim(p''ₖ, t(x)))` with `p''ₖ → p`. The stage charts of a row are
static in `M_k` (`∂_t` of the regular chart is `∂_t` of the Ricci flow), so
`(yₖ, sₖ) = φ_k(toCarrier_k p''ₖ, sₖ)` once `sₖ` lies in the chart times, and these chart points
converge to `K.lim(p, t(x)) = x`, so by `K.converges_iff` (Theorem 9.21(c)) they converge within
the window correspondence, which is the restriction of `C` (`limitRowWindowCorrespondence`).
Rows are connected and closed, so every point of `M_k` is in the support of the slab pair at
every slab time, and the early terms are immaterial. Size: about 400–700 lines (capture,
static-in-time reading of the stage charts, and the window-to-slab transfer of within-limits). -/
def LimitRowGlueLocalTendstoStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ τ : ℕ → ℕ, StrictMono τ →
      ∀ K : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map τ))
        ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map τ)) (∅ ∩ Ioo a 0),
      ∀ x ∈ lrglChartDom K, ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 (x.time : ℝ)) →
        (∀ k, s k ∈ Ico (Z (φ (τ k + M))).shiftStart 0) →
        ∀ y : ∀ k, (Z (φ (τ k + M))).M,
        (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
          riemannianEDistOf (I := 𝓘(ℝ, E))
            ((Z (φ (τ k + M))).S.base.metric ((Z (φ (τ k + M))).T + x.time))
            (y k) (lrglMap K k x) < ENNReal.ofReal ε) →
        LimitRowPointsConvergeWithin C (fun k => τ k + M) s y x

/-! ## The assembly -/

/-- **The local atlas with point convergence over its ten chartwise children** (the nine of
`limitRowGlueLocalAtlas_of_children` and point convergence). -/
theorem limitRowGlueLocalAtlasTendsto_of_children
    (hss : LimitRowGlueLocalSliceSmoothStatement.{u} E)
    (hjs : LimitRowGlueLocalJointSmoothStatement.{u} E)
    (hsm : LimitRowGlueLocalSliceMetricStatement.{u} E)
    (hjm : LimitRowGlueLocalJointMetricStatement.{u} E)
    (htv : LimitRowGlueLocalTimeVectorStatement.{u} E)
    (hdn : LimitRowGlueLocalDensityStatement.{u} E)
    (hkp : LimitRowGlueLocalKernelStatement.{u} E)
    (hcl : LimitRowGlueLocalCloseStatement.{u} E)
    (hsp : LimitRowGlueLocalSeparatedStatement.{u} E)
    (htd : LimitRowGlueLocalTendstoStatement.{u} E) :
    LimitRowGlueLocalAtlasTendstoStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  have hσle : ∀ j, j ≤ σ j := fun j => hσ.id_le j
  set σ' : ℕ → ℕ := fun j => σ (j + M) - M with hσ'def
  have hσ' : StrictMono σ' := by
    intro i j hij
    have h1 := hσ (show i + M < j + M by omega)
    have h2 := hσle (i + M)
    simp only [hσ'def]
    omega
  obtain ⟨ns, hns, ι, hι, K, hU, -, -, -, -, -⟩ :=
    thm921_atlas_of_setting_isOpen hS hI hIn hcompat σ' hσ'
  have hτ : StrictMono (σ' ∘ ns) := hσ'.comp hns
  refine ⟨fun k => ns k + M, fun i j h => Nat.add_lt_add_right (hns h) M, ?_⟩
  have hκ : σ ∘ (fun k => ns k + M) = fun k => (σ' ∘ ns) k + M := by
    funext k
    have := hσle (ns k + M)
    simp only [Function.comp, hσ'def]
    omega
  suffices key : ∀ κ : ℕ → ℕ, κ = (fun k => (σ' ∘ ns) k + M) →
      ∃ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        ∀ α, ∀ x ∈ A.dom α, ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 (x.time : ℝ)) →
          (∀ k, s k ∈ Ico (Z (φ (κ k))).shiftStart 0) →
          ∀ y : ∀ k, (Z (φ (κ k))).M,
          (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
            riemannianEDistOf (I := 𝓘(ℝ, E))
              ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + x.time))
              (y k) (A.map α k x) < ENNReal.ofReal ε) →
          LimitRowPointsConvergeWithin C κ s y x from key _ hκ
  rintro κ rfl
  have hdomS : ∀ α, lrglChartDom (K α) ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
    rintro α x ⟨hsw, hx⟩
    have h : limitRowWindowPoint Z φ R M a x.time.2 hsw x.point ∈
        ⋃ β, range (K β).lim.toSpaceTime := mem_iUnion.2 ⟨α, hx⟩
    rw [hU] at h
    exact ⟨hsw, h.1⟩
  have hcov : limitRowStar Z φ R C M a hI hIn hcompat ⊆ ⋃ α, lrglChartDom (K α) := by
    rintro x ⟨hsw, hx⟩
    have h1 : a < (x.time : ℝ) := hsw.1
    have h2 : (x.time : ℝ) < 0 := hsw.2
    have h : limitRowWindowPoint Z φ R M a x.time.2 hsw x.point ∈
        smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0) hI hIn hcompat ∩
          {z | ∃ s ∈ Iic (0 : ℝ) ∩ Ioo a 0, (z.time : ℝ) < s} :=
      ⟨hx, (x.time : ℝ) / 2, ⟨show (x.time : ℝ) / 2 ≤ 0 by linarith, by linarith, by linarith⟩,
        show (x.time : ℝ) < (x.time : ℝ) / 2 by linarith⟩
    obtain ⟨α, hα⟩ := mem_iUnion.1 (hU.symm.subset h)
    exact mem_iUnion.2 ⟨α, hsw, hα⟩
  refine ⟨{
    ι := ι
    countable := hι
    dom := fun α => lrglChartDom (K α)
    dom_open := fun α => isOpen_lrglDom hZ.2.1 (K α).lim.isOpen_range_toSpaceTime
    dom_subset := hdomS
    cover := hcov
    map := fun α => lrglMap (K α)
    eventually_injOn := fun α L _ hL => (lrglMap_eventually_injective (K α)).mono
      fun _ hk x hx y hy => hk x (hL hx) y (hL hy)
    eventually_slice_smooth := fun α L hL hLd =>
      hss Y Z hlim φ R C hZ a M hlt hS _ hτ (K α) L hL hLd
    eventually_joint_smooth := fun α L hL hLd =>
      hjs Y Z hlim φ R C hZ a M hlt hS _ hτ (K α) L hL hLd
    slice_metric := fun α => hsm Y Z hlim φ R C hZ a M hlt hS _ hτ (K α)
    joint_metric := fun α => hjm Y Z hlim φ R C hZ a M hlt hS _ hτ (K α)
    time_vector := fun α => htv Y Z hlim φ R C hZ a M hlt hS _ hτ (K α)
    density_joint := fun α => hdn Y Z hlim φ R C hZ a M hlt hS _ hτ (K α)
    kernel_pairs := fun α β => hkp Y Z hlim φ R C hZ a M hlt hS _ hτ (K α) (K β)
    close := fun α β => hcl Y Z hlim φ R C hZ a M hlt hS _ hτ (K α) (K β)
    separated := fun α β => hsp Y Z hlim φ R C hZ a M hlt hS _ hτ (K α) (K β) }, ?_⟩
  intro α x hx s hs hsI y hy
  exact htd Y Z hlim φ R C hZ a M hlt hS _ hτ (K α) x hx s hs hsI y hy

/-- **The local atlas with point convergence over its one remaining child**, the nine other
chartwise fields being closed. -/
theorem limitRowGlueLocalAtlasTendsto_of_tendsto
    (htd : LimitRowGlueLocalTendstoStatement.{u} E) :
    LimitRowGlueLocalAtlasTendstoStatement.{u} E :=
  limitRowGlueLocalAtlasTendsto_of_children (E := E) limitRowGlueLocalSliceSmooth
    limitRowGlueLocalJointSmooth limitRowGlueLocalSliceMetric (limitRowGlueLocalJointMetric E)
    limitRowGlueLocalTimeVector (limitRowGlueLocalDensity E) limitRowGlueLocalKernel
    limitRowGlueLocalClose limitRowGlueLocalSeparated htd

end RicciFlow.Bamler.Structure
