/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelLimitConvergenceChildren
import RicciFlow.Bamler.Structure.CentredBaseKernelTimeEquicontinuityRow

/-! # (β-t) Time equicontinuity of the base-pole kernels, split by chart dimension

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7125 (`SYNChangeBaseConv`). The frozen child `CentredBaseKernelTimeEquicontinuityStatement`
(`CentredBaseKernelLimitConvergenceChildren.lean`, Lane B) is closed here by
`centredBaseKernelTimeEquicontinuity_of_children`, over two named children that split the
chart dimension `c.dim` of the regular chart `c` carrying the slice convergence `Lc`:

* **(β-t-4) Full-dimensional charts, proved**
  (`CentredBaseKernelTimeEquicontinuityFullDimStatement`,
  `centredBaseKernelTimeEquicontinuity_fullDim`). With `c.dim = 4 = dim E`, the row-level
  theorem `SliceConvergence.offsetKernel_time_equicontinuous` applies to the limit rows
  `h.limitRow Y hent` (pole `(pᵢ, zᵢ + 1/2)`, tolerance `→ 0`), the pole moved back by `a = 1/2`
  to the base pole `(pᵢ, zᵢ)`, and `t = s < -1/2`. Its inputs are the proved conjugate chart core
  and the proved Shi-type chart metric bound, with the curvature-radius floor `Lc.radius_lower`
  on a compact neighbourhood of `K`; `η₁` depends only on that floor, on `s` and on `K`.
* **(β-t-low) Charts of other dimension, open**
  (`CentredBaseKernelTimeEquicontinuityLowDimStatement`).
  The frozen statement does not tie `c.dim` to `dim E`: the charts `Lc.chart i : N → Mᵢ` are
  only smooth, injective and metrically convergent, so `N` may be a lower-dimensional
  submanifold (`c.dim > 4` is excluded by the metric convergence, since the pulled back metrics
  converge to a positive definite one). The chart route above needs `dim N = dim E` to read the
  conjugate heat equation in the chart. Why true: the kernel bound and time-derivative bound at
  the row points `Lc.chart i x` are intrinsic: `r_Rm ≥ r` there (`Lc.radius_lower`), so
  `|Rm| ≤ r⁻²` on a two-sided parabolic ball; Bamler's Lemma 9.15(a) (interior, order `(0, 1)`,
  away from the bottom slice), with volume non-collapsing at scale `r` from the entropy floor
  (Bamler II, Theorem 8.1 / Lemma 9.15 hypotheses) and `∫ K = 1`, bounds `∂ₜ K` uniformly near
  `(Lc.chart i x, zᵢ + s + 1/2)`; the mean value theorem gives the statement.

`centredBaseKernelTimeEquicontinuity_of_lowDim` is the closing theorem over the open child only.

No `hBoot`, Box210 nullity, `Thm214Nash`, all-`φ` or all-`Δ` input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(β-t-4) Child, proved: full-dimensional charts.**
`CentredBaseKernelTimeEquicontinuityStatement` for regular charts `c` with `c.dim = 4`. -/
def CentredBaseKernelTimeEquicontinuityFullDimStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times),
    c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ (c : R.flow.RegularChart), c.dim = 4 → ∀ s : ℝ, s ∈ c.times → s < -1 / 2 →
    ∀ Lc : SliceConvergence (h.limitRow Y hent) φ s (c.metric s),
    ∀ K : Set c.Carrier, IsCompact K →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∃ η₁ : ℝ, 0 < η₁ ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ n, xs n ∈ K) →
      ∀ (σs : ℕ → ℝ) (σ : ℝ), (∀ n, σs n ∈ Icc (-η₁) η₁) → σ ∈ Icc (-η₁) η₁ →
        Tendsto σs atTop (𝓝 σ) →
        Tendsto (fun n =>
          (h.poleSource (φ (κ (κ' (ψ n))))).kernel (p (φ (κ (κ' (ψ n)))))
              (z (φ (κ (κ' (ψ n))))).time (Lc.chart (κ (κ' (ψ n))) (xs n))
              ((z (φ (κ (κ' (ψ n))))).time + (s + 1 / 2) + σs n) -
            (h.poleSource (φ (κ (κ' (ψ n))))).kernel (p (φ (κ (κ' (ψ n)))))
              (z (φ (κ (κ' (ψ n))))).time (Lc.chart (κ (κ' (ψ n))) (xs n))
              ((z (φ (κ (κ' (ψ n))))).time + (s + 1 / 2) + σ))
          atTop (𝓝 0)

/-- **(β-t-low) Child, open: charts of dimension other than `4`.**
`CentredBaseKernelTimeEquicontinuityStatement` for regular charts `c` with `c.dim ≠ 4`. See the
module docstring for why it is true and why the chart route does not apply. -/
def CentredBaseKernelTimeEquicontinuityLowDimStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times),
    c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ (c : R.flow.RegularChart), c.dim ≠ 4 → ∀ s : ℝ, s ∈ c.times → s < -1 / 2 →
    ∀ Lc : SliceConvergence (h.limitRow Y hent) φ s (c.metric s),
    ∀ K : Set c.Carrier, IsCompact K →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∃ η₁ : ℝ, 0 < η₁ ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ n, xs n ∈ K) →
      ∀ (σs : ℕ → ℝ) (σ : ℝ), (∀ n, σs n ∈ Icc (-η₁) η₁) → σ ∈ Icc (-η₁) η₁ →
        Tendsto σs atTop (𝓝 σ) →
        Tendsto (fun n =>
          (h.poleSource (φ (κ (κ' (ψ n))))).kernel (p (φ (κ (κ' (ψ n)))))
              (z (φ (κ (κ' (ψ n))))).time (Lc.chart (κ (κ' (ψ n))) (xs n))
              ((z (φ (κ (κ' (ψ n))))).time + (s + 1 / 2) + σs n) -
            (h.poleSource (φ (κ (κ' (ψ n))))).kernel (p (φ (κ (κ' (ψ n)))))
              (z (φ (κ (κ' (ψ n))))).time (Lc.chart (κ (κ' (ψ n))) (xs n))
              ((z (φ (κ (κ' (ψ n))))).time + (s + 1 / 2) + σ))
          atTop (𝓝 0)

/-- **(β-t-4), proved.** For `c.dim = 4`, from `SliceConvergence.offsetKernel_time_equicontinuous`
applied to the limit rows `h.limitRow Y hent`, the base pole `zᵢ = (zᵢ + 1/2) - 1/2` and `t = s`. -/
theorem centredBaseKernelTimeEquicontinuity_fullDim :
    CentredBaseKernelTimeEquicontinuityFullDimStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ _ _ _
    c hc4 s _ hs' Lc K hK κ' hκ'
  have hd : c.dim = Module.finrank ℝ E := hc4.trans hdim.symm
  have hθ : ∀ i, (z i).time = (h.limitRow Y hent i).T - 1 / 2 := fun i => by
    change _ = (z i).time + 1 / 2 - 1 / 2
    ring
  obtain ⟨η₁, hη₁, hrow⟩ := Lc.offsetKernel_time_equicontinuous
    (h.limitRow_tolerance_tendsto Y hent) hlim.1 (by linarith) hd (θ := fun i => (z i).time)
    (a := 1 / 2) (by norm_num) (by linarith) hθ hK
  refine ⟨η₁, hη₁, fun ψ hψ xs hxs σs σ hσs hσ hσlim => ?_⟩
  have hν : Tendsto (fun n => κ (κ' (ψ n))) atTop atTop :=
    (hκ.comp (hκ'.comp hψ)).tendsto_atTop
  have e : ∀ i (v : ℝ), (h.limitRow Y hent i).T + s + v = (z i).time + (s + 1 / 2) + v :=
    fun i v => by
      change (z i).time + 1 / 2 + s + v = _
      ring
  refine (hrow (fun n => κ (κ' (ψ n))) hν xs hxs σs σ hσs hσ hσlim).congr fun n => ?_
  simp only [e]

/-- **(β-t) over its children.** `CentredBaseKernelTimeEquicontinuityStatement` from (β-t-4) and
(β-t-low), by cases on `c.dim = 4`. -/
theorem centredBaseKernelTimeEquicontinuity_of_children
    (hF : CentredBaseKernelTimeEquicontinuityFullDimStatement.{u} E)
    (hL : CentredBaseKernelTimeEquicontinuityLowDimStatement.{u} E) :
    CentredBaseKernelTimeEquicontinuityStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hd ht hconv
    c s hs hs'
  by_cases hc : c.dim = 4
  · exact hF hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hd ht hconv
      c hc s hs hs'
  · exact hL hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hd ht hconv
      c hc s hs hs'

/-- **(β-t), closing theorem for Lane B.** `CentredBaseKernelTimeEquicontinuityStatement`, open
only in the child (β-t-low) `CentredBaseKernelTimeEquicontinuityLowDimStatement`. -/
theorem centredBaseKernelTimeEquicontinuity_of_lowDim
    (hL : CentredBaseKernelTimeEquicontinuityLowDimStatement.{u} E) :
    CentredBaseKernelTimeEquicontinuityStatement.{u} E :=
  centredBaseKernelTimeEquicontinuity_of_children centredBaseKernelTimeEquicontinuity_fullDim hL

end RicciFlow.Bamler.Structure
