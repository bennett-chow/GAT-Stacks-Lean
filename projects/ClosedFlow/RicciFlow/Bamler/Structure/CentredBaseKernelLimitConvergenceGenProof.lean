/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredRepointedKernelPointLimitGenProof
import RicciFlow.Bamler.Structure.CentredBaseKernelLimitConvergenceChildren
import RicciFlow.Bamler.Structure.CentredBaseKernelChartIdentificationChildren
import RicciFlow.Bamler.Structure.CentredBaseKernelTimeEquicontinuityClosed

/-! # (β-Gen) The base-pole kernel converges on chart images, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7125 (`SYNChangeBaseConv`); Bamler II, arXiv:2008.09298v2, Theorems 6.40 and 9.31.

Target: `CentredBaseKernelLimitConvergenceStatementGen E n` (`CentredBaseKernelFloorGenSplit.lean`,
job J133), an implication from (BP-Gen).

**Not an adapter.** The `n = 4` closure `centredBaseKernelLimitConvergence_of_children`
(`CentredBaseKernelLimitConvergenceChildren.lean:252`) rests on the chart identification
`CentredBaseKernelChartIdentificationStatement` (`:154`) and the time equicontinuity
`CentredBaseKernelTimeEquicontinuityStatement` (`:210`), both stated over `CentredPastRows`
(`e : E ≃L[ℝ] ℝ⁴`, two-scalar fiber `z`), which cannot be built from `CentredSplitRowsGen n`.
Their proofs read the rows only through `h.limitRow` and its tolerance and slab-start facts, so
the ports below are statement-level, with `h.pastLimitRow`, row times `sᵢ` for `(zᵢ).time` and
chart time `t`.

* (β-t-Gen) **Time equicontinuity, proved** (`centredBaseKernelTimeEquicontinuityGen`). The
  `n = 4` proof (`CentredBaseKernelTimeEquicontinuity.lean:145`,
  `CentredBaseKernelTimeEquicontinuityClosed.lean:36`) is dimension-free: a nonempty chart has
  `c.dim = dim E` (`limitRowSliceEngine`, any `LimitRow` sequence), and then the row lemma
  `SliceConvergence.offsetKernel_time_equicontinuous` applies with `θ = s`, `a = 1/2`.
* (β-i-Gen) **Identification**, closed over its two `n = 4` children, ported here as the open
  children of this file:
  - (β-i-a-Gen) `CentredBaseKernelChartSliceIdentificationStatementGen`, port of
    `CentredBaseKernelChartSliceIdentificationStatement`
    (`CentredBaseKernelChartIdentificationChildren.lean:121`), proved at `n = 4` by
    `centredBaseKernelChartSliceIdentification_of_approx centredBaseKernelChartSliceApprox`;
  - (β-i-b-Gen) `CentredBaseKernelChartTimeShiftStatementGen`, port of
    `CentredBaseKernelChartTimeShiftStatement` (`:174`), proved at `n = 4` by
    `centredBaseKernelChartTimeShift_of_localCapture centredBaseKernelChartLocalCapture`.
  The density part is the generic `exists_isBaseKernelChartDensity`.
* (β-ii) **Upgrade, ported** (`centredBaseKernelLimitConvergenceGen_of_children`): the generic
  `continuousOn_of_seqLimit` and `eventually_uniform_of_seqLimit` on `K × [-η, η]`.

No `hBoot`, Box210 nullity, `Thm214Nash`, all-`φ` or all-`Δ` input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (β-t-Gen) Time equicontinuity, proved -/

/-- **(β-t-Gen) Asymptotic equicontinuity in time of the base-pole kernels on chart images**,
in dimension `n`. Port of `CentredBaseKernelTimeEquicontinuityStatement`
(`CentredBaseKernelLimitConvergenceChildren.lean:210`), with chart time `t` and row times `sᵢ`. -/
def CentredBaseKernelTimeEquicontinuityStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times),
    c₀.dim = n → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ (c : R.flow.RegularChart) (t : ℝ), t ∈ c.times → t < -1 / 2 →
    ∀ Lc : SliceConvergence (h.pastLimitRow Y hent) φ t (c.metric t),
    ∀ K : Set c.Carrier, IsCompact K →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∃ η₁ : ℝ, 0 < η₁ ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ j, xs j ∈ K) →
      ∀ (σs : ℕ → ℝ) (σ : ℝ), (∀ j, σs j ∈ Icc (-η₁) η₁) → σ ∈ Icc (-η₁) η₁ →
        Tendsto σs atTop (𝓝 σ) →
        Tendsto (fun j =>
          (h.pastPoleSource (φ (κ (κ' (ψ j))))).kernel (p (φ (κ (κ' (ψ j)))))
              (s (φ (κ (κ' (ψ j))))) (Lc.chart (κ (κ' (ψ j))) (xs j))
              (s (φ (κ (κ' (ψ j)))) + (t + 1 / 2) + σs j) -
            (h.pastPoleSource (φ (κ (κ' (ψ j))))).kernel (p (φ (κ (κ' (ψ j)))))
              (s (φ (κ (κ' (ψ j))))) (Lc.chart (κ (κ' (ψ j))) (xs j))
              (s (φ (κ (κ' (ψ j)))) + (t + 1 / 2) + σ))
          atTop (𝓝 0)

/-- **(β-t-Gen), proved.** Port of `centredBaseKernelTimeEquicontinuity_fullDim` and
`centredBaseKernelTimeEquicontinuityLowDim`: a nonempty chart has `c.dim = dim E`
(`limitRowSliceEngine`), so the row lemma `SliceConvergence.offsetKernel_time_equicontinuous`
applies to `h.pastLimitRow` (pole `sᵢ + 1/2`, base pole `sᵢ`, `a = 1/2`); an empty chart is
vacuous. -/
theorem centredBaseKernelTimeEquicontinuityGen {n : ℕ} :
    CentredBaseKernelTimeEquicontinuityStatementGen.{u} E n := by
  intro _ _ _ A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ _ _ _
    c t ht ht' Lc K hK κ' hκ'
  by_cases hne : Nonempty c.Carrier
  · have hd : c.dim = Module.finrank ℝ E :=
      (limitRowSliceEngine Y (h.pastLimitRow Y hent) (h.pastLimitRow_tolerance_tendsto Y hent)
        φ R C hlim c t ht (by linarith)).1 hne
    have hθ : ∀ i, s i = (h.pastLimitRow Y hent i).T - 1 / 2 := fun i => by
      change _ = s i + 1 / 2 - 1 / 2
      ring
    obtain ⟨η₁, hη₁, hrow⟩ := Lc.offsetKernel_time_equicontinuous
      (h.pastLimitRow_tolerance_tendsto Y hent) hlim.1 (by linarith) hd (θ := s)
      (a := 1 / 2) (by norm_num) (by linarith) hθ hK
    refine ⟨η₁, hη₁, fun ψ hψ xs hxs σs σ hσs hσ hσlim => ?_⟩
    have hν : Tendsto (fun j => κ (κ' (ψ j))) atTop atTop :=
      (hκ.comp (hκ'.comp hψ)).tendsto_atTop
    have e : ∀ i (v : ℝ), (h.pastLimitRow Y hent i).T + t + v = s i + (t + 1 / 2) + v :=
      fun i v => by
        change s i + 1 / 2 + t + v = _
        ring
    refine (hrow (fun j => κ (κ' (ψ j))) hν xs hxs σs σ hσs hσ hσlim).congr fun j => ?_
    simp only [e]
  · exact ⟨1, one_pos, fun _ _ xs _ _ _ _ _ _ => absurd ⟨xs 0⟩ hne⟩

/-! ## (β-i-Gen) Identification, over two open children -/

/-- **(β-i-a-Gen) Child: slice identification**, in dimension `n`. Port of
`CentredBaseKernelChartSliceIdentificationStatement`
(`CentredBaseKernelChartIdentificationChildren.lean:121`), with chart time `t`.

*`n = 4` counterpart:* PROVED,
`centredBaseKernelChartSliceIdentification_of_approx centredBaseKernelChartSliceApprox`
(`CentredBaseKernelChartSliceIdentification.lean:333`, 469-line file, over
`CentredBaseKernelChartSliceApproxProof.lean:57`, 133-line file, and the pointwise capture
`centredBaseKernelChartSeqCapture`, `CentredBaseKernelChartIdentificationCapture.lean:82`,
145-line file). Those proofs read the rows only through `h.limitRow`,
`h.limitRow_tolerance_tendsto` and `h.PoleEntropy`.

*Why true.* Bamler II Theorem 9.31(a),(c): along a diagonal subsequence the chart images of a
countable net of `K` converge within `C` to regular chart points at time `t` (capture of points
with `r_Rm ≥ r`); the charts are asymptotically `1`-Lipschitz (`Lc.metric_converges`), so the
limit extends to `K` and every `x'ₙ → x` gives the same limit. No step reads `n`. -/
def CentredBaseKernelChartSliceIdentificationStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ →
    ∀ (c : R.flow.RegularChart) (t : ℝ), t ∈ c.times → t < -1 / 2 →
    ∀ Lc : SliceConvergence (h.pastLimitRow Y hent) φ t (c.metric t),
    ∀ K : Set c.Carrier, IsCompact K →
    ∃ κ₁ : ℕ → ℕ, StrictMono κ₁ ∧
      ∀ x ∈ K, ∃ (c₁ : R.flow.RegularChart) (ht₁ : t ∈ c₁.times) (y₁ : c₁.Carrier),
        ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ j, xs j ∈ K) →
          Tendsto xs atTop (𝓝 x) →
          CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ ψ)) (fun _ => t)
            (fun j => Lc.chart (κ (κ₁ (ψ j))) (xs j)) (c₁.toSpaceTime (y₁, ⟨t, ht₁⟩))

/-- **(β-i-b-Gen) Child: time shift along the worldlines**, in dimension `n`. Port of
`CentredBaseKernelChartTimeShiftStatement`
(`CentredBaseKernelChartIdentificationChildren.lean:174`), with chart time `t` and shifted time
`τ = t + σ`.

*`n = 4` counterpart:* PROVED,
`centredBaseKernelChartTimeShift_of_localCapture centredBaseKernelChartLocalCapture`
(`CentredBaseKernelChartTimeShiftForward.lean:414`, 419-line file, over
`CentredBaseKernelChartLocalCaptureProof.lean:53`, 71-line file, and
`CentredBaseKernelChartTimeShiftChildren.lean:188`, 270-line file). Those proofs read the rows
only through `h.limitRow`, its tolerance, and `h.limitRow_shiftStart_tendsto_atBot` (here
`h.pastLimitRow_shiftStart = -(1/2 + δᵢ⁻¹)`).

*Why true.* Bamler II Theorem 9.31(b),(c): the captured limit map is continuous on `K`, its
image is a compact subset of the open set `ℛ`, so for small `η` the worldlines through it stay in
finitely many regular charts on `[t - η, t + η]`, and the row worldlines follow them
(`ψ_k^* ∂_t → ∂_t`) in both time directions. No step reads `n`. -/
def CentredBaseKernelChartTimeShiftStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ →
    ∀ (c : R.flow.RegularChart) (t : ℝ), t ∈ c.times → t < -1 / 2 →
    ∀ Lc : SliceConvergence (h.pastLimitRow Y hent) φ t (c.metric t),
    ∀ K : Set c.Carrier, IsCompact K →
    ∀ κ₁ : ℕ → ℕ, StrictMono κ₁ →
    (∀ x ∈ K, ∃ (c₁ : R.flow.RegularChart) (ht₁ : t ∈ c₁.times) (y₁ : c₁.Carrier),
        ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ j, xs j ∈ K) →
          Tendsto xs atTop (𝓝 x) →
          CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ ψ)) (fun _ => t)
            (fun j => Lc.chart (κ (κ₁ (ψ j))) (xs j)) (c₁.toSpaceTime (y₁, ⟨t, ht₁⟩))) →
    ∃ κ₂ : ℕ → ℕ, StrictMono κ₂ ∧ ∃ η : ℝ, 0 < η ∧ η < -(t + 1 / 2) ∧
      ∀ x ∈ K, ∀ σ ∈ Icc (-η) η, ∃ (c' : R.flow.RegularChart) (τ : ℝ) (hτ : τ ∈ c'.times)
        (y' : c'.Carrier), τ = t + σ ∧
        ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ j, xs j ∈ K) →
          Tendsto xs atTop (𝓝 x) →
          CentredLimitPointsConverge C (κ ∘ ((κ₁ ∘ κ₂) ∘ ψ)) (fun _ => τ)
            (fun j => Lc.chart (κ (κ₁ (κ₂ (ψ j)))) (xs j)) (c'.toSpaceTime (y', ⟨τ, hτ⟩))

/-- **(β-i-Gen) Identification of the chart points with regular points of the limit**, in
dimension `n`. Port of `CentredBaseKernelChartIdentificationStatement`
(`CentredBaseKernelLimitConvergenceChildren.lean:154`), with chart time `t`. -/
def CentredBaseKernelChartIdentificationStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times),
    c₀.dim = n → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ (c : R.flow.RegularChart) (t : ℝ), t ∈ c.times → t < -1 / 2 →
    ∀ Lc : SliceConvergence (h.pastLimitRow Y hent) φ t (c.metric t),
    ∀ K : Set c.Carrier, IsCompact K →
    ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ η : ℝ, 0 < η ∧ η < -(t + 1 / 2) ∧
      ∀ x ∈ K, ∀ σ ∈ Icc (-η) η, ∃ (c' : R.flow.RegularChart) (τ : ℝ) (hτ : τ ∈ c'.times)
        (hle : τ ≤ ((c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)).time : ℝ)) (y' : c'.Carrier)
        (v : c'.Carrier → ℝ), τ = t + σ ∧
        IsBaseKernelChartDensity R.flow (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) c' τ hτ hle v ∧
        ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ j, xs j ∈ K) →
          Tendsto xs atTop (𝓝 x) →
          CentredLimitPointsConverge C (κ ∘ (κ' ∘ ψ)) (fun _ => τ)
            (fun j => Lc.chart (κ (κ' (ψ j))) (xs j)) (c'.toSpaceTime (y', ⟨τ, hτ⟩))

/-- **(β-i-Gen) over its two children.** Line-for-line port of
`centredBaseKernelChartIdentification_of_children`
(`CentredBaseKernelChartIdentificationChildren.lean:212`); the density is the generic
`exists_isBaseKernelChartDensity` for `h.pastLimitRow`. -/
theorem centredBaseKernelChartIdentificationGen_of_children {n : ℕ}
    (ha : CentredBaseKernelChartSliceIdentificationStatementGen.{u} E n)
    (hb : CentredBaseKernelChartTimeShiftStatementGen.{u} E n) :
    CentredBaseKernelChartIdentificationStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ _ _ _
    c t ht ht' Lc K hK
  obtain ⟨κ₁, hκ₁, hid⟩ :=
    ha hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c t ht ht' Lc K hK
  obtain ⟨κ₂, hκ₂, η, hη, hηt, hsh⟩ :=
    hb hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c t ht ht' Lc K hK κ₁ hκ₁ hid
  refine ⟨κ₁ ∘ κ₂, hκ₁.comp hκ₂, η, hη, hηt, ?_⟩
  intro x hx σ hσ
  obtain ⟨c', τ, hτ', y', hτσ, hcv⟩ := hsh x hx σ hσ
  have hτlt : τ < ((c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)).time : ℝ) := by
    change τ < -1 / 2
    rw [hτσ]
    linarith [hσ.2]
  obtain ⟨v, hv⟩ := exists_isBaseKernelChartDensity (E := E)
    (h.pastLimitRow_tolerance_tendsto Y hent) hlim _ c' τ hτ' hτlt.le hτlt
  exact ⟨c', τ, hτ', hτlt.le, y', v, hτσ, hv, hcv⟩

/-! ## (β-Gen) Closing -/

/-- **(β-Gen) over (β-i-Gen) and (β-t-Gen).** Line-for-line port of
`centredBaseKernelLimitConvergence_of_children`
(`CentredBaseKernelLimitConvergenceChildren.lean:252`): (BP-Gen) gives convergence at moving
points at a fixed time, (β-t-Gen) moves the time, and continuous convergence on the compact
`K × [-η, η]` gives a continuous limit and uniform convergence. -/
theorem centredBaseKernelLimitConvergenceGen_of_children {n : ℕ}
    (hI : CentredBaseKernelChartIdentificationStatementGen.{u} E n)
    (hT : CentredBaseKernelTimeEquicontinuityStatementGen.{u} E n) :
    CentredBaseKernelLimitConvergenceStatementGen.{u} E n := by
  intro hBP _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hd hc₀ hconv
    c t ht ht' Lc K hK
  obtain ⟨κ', hκ', η₀, hη₀, hη₀t, hid⟩ :=
    hI hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hd hc₀ hconv
      c t ht ht' Lc K hK
  obtain ⟨η₁, hη₁, heq⟩ :=
    hT hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hd hc₀ hconv
      c t ht ht' Lc K hK κ' hκ'
  set η := min η₀ η₁ with hη
  have hηpos : 0 < η := lt_min hη₀ hη₁
  have hη0 : η ≤ η₀ := min_le_left _ _
  have hη1 : η ≤ η₁ := min_le_right _ _
  have hIcc0 : ∀ σ ∈ Icc (-η) η, σ ∈ Icc (-η₀) η₀ := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hIcc1 : ∀ σ ∈ Icc (-η) η, σ ∈ Icc (-η₁) η₁ := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  let F : ℕ → c.Carrier × ℝ → ℝ := fun j q =>
    (h.pastPoleSource (φ (κ (κ' j)))).kernel (p (φ (κ (κ' j)))) (s (φ (κ (κ' j))))
      (Lc.chart (κ (κ' j)) q.1) (s (φ (κ (κ' j))) + (t + 1 / 2) + q.2)
  -- the limit value at each point, with its density and its moving-point convergence
  have hval : ∀ x ∈ K, ∀ σ ∈ Icc (-η) η, ∃ a : ℝ,
      (∃ (c' : R.flow.RegularChart) (τ : ℝ) (hτ : τ ∈ c'.times)
        (hle : τ ≤ ((c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)).time : ℝ)) (y' : c'.Carrier)
        (v : c'.Carrier → ℝ), τ = t + σ ∧
        IsBaseKernelChartDensity R.flow (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) c' τ hτ hle v ∧
        a = v y') ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ j, xs j ∈ K) →
        Tendsto xs atTop (𝓝 x) → Tendsto (fun j => F (ψ j) (xs j, σ)) atTop (𝓝 a) := by
    intro x hx σ hσ
    obtain ⟨c', τ, hτ', hle, y', v, hτσ, hv, hcv⟩ := hid x hx σ (hIcc0 σ hσ)
    refine ⟨v y', ⟨c', τ, hτ', hle, y', v, hτσ, hv, rfl⟩, ?_⟩
    intro ψ hψ xs hxs hxlim
    have hτlt : τ < -1 / 2 := by rw [hτσ]; linarith [hσ.2]
    have hlim' := hBP hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hconv
      c' τ hτ' hle hτlt v hv (κ' ∘ ψ) (hκ'.comp hψ)
      (fun j => Lc.chart (κ (κ' (ψ j))) (xs j)) y' (hcv ψ hψ xs hxs hxlim)
    subst hτσ
    simp only [Function.comp_apply,
      show ∀ r : ℝ, r + 1 / 2 + (t + σ) = r + (t + 1 / 2) + σ from fun r => by ring]
      at hlim'
    exact hlim'
  choose! u hu using hval
  -- continuous convergence on `K × [-η, η]`
  have hF : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ qs : ℕ → c.Carrier × ℝ,
      (∀ j, qs j ∈ K ×ˢ Icc (-η) η) → ∀ q ∈ K ×ˢ Icc (-η) η, Tendsto qs atTop (𝓝 q) →
      Tendsto (fun j => F (ψ j) (qs j)) atTop (𝓝 (u q.1 q.2)) := by
    intro ψ hψ qs hqs q hq hqlim
    have hx : Tendsto (fun j => (qs j).1) atTop (𝓝 q.1) :=
      (continuous_fst.tendsto _).comp hqlim
    have hσ : Tendsto (fun j => (qs j).2) atTop (𝓝 q.2) :=
      (continuous_snd.tendsto _).comp hqlim
    have hA := heq ψ hψ (fun j => (qs j).1) (fun j => (hqs j).1) (fun j => (qs j).2) q.2
      (fun j => hIcc1 _ (hqs j).2) (hIcc1 _ hq.2) hσ
    have hB := (hu q.1 hq.1 q.2 hq.2).2 ψ hψ (fun j => (qs j).1) (fun j => (hqs j).1) hx
    have hC := hA.add hB
    rw [zero_add] at hC
    refine hC.congr fun j => ?_
    simp only [F, sub_add_cancel]
  have hS : IsCompact (K ×ˢ Icc (-η) η) := hK.prod isCompact_Icc
  have : TopologicalSpace.MetrizableSpace c.Carrier := Manifold.metrizableSpace (𝓡 c.dim) _
  refine ⟨κ', hκ', η, hηpos, lt_of_le_of_lt hη0 hη₀t, u,
    continuousOn_of_seqLimit (F := F) (u := fun q => u q.1 q.2) hF, ?_, ?_⟩
  · intro x hx σ hσ
    obtain ⟨c', τ, hτ', hle, y', v, hτσ, hv, hav⟩ := (hu x hx σ hσ).1
    exact ⟨c', τ, hτ', hle, y', v, hτσ, hv, hav⟩
  · intro ε hε
    filter_upwards [eventually_uniform_of_seqLimit hS (F := F)
      (u := fun q => u q.1 q.2) hF ε hε] with j hj σ hσ x hx
    exact hj (x, σ) ⟨hx, hσ⟩

/-- **(β-Gen) over the two open identification children**, (β-t-Gen) being proved. -/
theorem centredBaseKernelLimitConvergenceGen_of_open {n : ℕ}
    (ha : CentredBaseKernelChartSliceIdentificationStatementGen.{u} E n)
    (hb : CentredBaseKernelChartTimeShiftStatementGen.{u} E n) :
    CentredBaseKernelLimitConvergenceStatementGen.{u} E n :=
  centredBaseKernelLimitConvergenceGen_of_children
    (centredBaseKernelChartIdentificationGen_of_children ha hb)
    centredBaseKernelTimeEquicontinuityGen

/-- **(α1′-Gen) over (α-Gen) and the two open identification children of (β-Gen).** -/
theorem centredLimitWindowCoordinateGen'_of_identification {n : ℕ}
    (hα : CentredPoleChartSubconvergeStatementGen.{u} E n)
    (ha : CentredBaseKernelChartSliceIdentificationStatementGen.{u} E n)
    (hb : CentredBaseKernelChartTimeShiftStatementGen.{u} E n) :
    CentredLimitWindowCoordinateStatementGen'.{u} E n :=
  centredLimitWindowCoordinateGen'_of_floorOpen hα
    (centredBaseKernelLimitConvergenceGen_of_open ha hb)

end RicciFlow.Bamler.Structure
