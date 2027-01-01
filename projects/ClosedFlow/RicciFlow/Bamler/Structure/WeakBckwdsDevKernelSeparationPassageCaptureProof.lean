/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevKernelSeparationEarlierTimeProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarLimitFlatSplit
import RicciFlow.Bamler.Structure.Thm1528SublevelCoverProof

/-! # (P1) capture of bounded-moment points is the Bamler II capture (B3-c) (job J636)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7244–7277; Bamler II point compactness under `𝔽`-convergence.

Target: (P1) `WeakBckwdsDevKernelSeparationPassageCaptureStatement`
(`WeakBckwdsDevKernelSeparationSlabPassageProof.lean`).

**Finding.** (P1) is exactly the Bamler II capture (B3-c)
`WeakBckwdsDevSlabFarPointCaptureStatement` (`WeakBckwdsDevSlabFarLimitFlatSplit.lean`) at the
slice times `s₀ := t`, read along the subsequence `κ₀ ∘ φ`. No proved point-compactness lemma
for points of bounded `W₁` distance exists in the library (the proved
`exists_pointConvergesWithin_of_full_times` runs the other way: it approximates a given limit
point by row points). So (P1) is closed here over the (B3-c) binder, which is already a binder of
`weakBckwdsFlatDevelopmentWA_of_fiveLeaves`; no new binder enters the hDevWA closure.

**Proof.** Apply (B3-c) to the rows along `ξ ∘ κ₀ ∘ φ` (whose slab rows are definitionally
the rows `κ₀ (φ k)` of the original slab rows), with the slab limit `(id, Rl, Cr')`,
`Cr' = thm1528SubseqCorrespondence … Cr φ` (`isLimitRowSlabLimit_subseq`), the points `qₖ` and
the times `s₀ₖ := tₖ ∈ [Tₖ - 131, tₖ]`; the moment hypothesis of (B3-c) is the base moment
bound. The limit time lies in `[-2, -1]` since `tₖ - Tₖ ∈ [-2, -1]`. Convergence within `Cr'`
along `κ` is convergence within `Cr` along `φ ∘ κ`
(`centredLimitPointsConverge_of_subseqCorrespondence`, the reverse of
`centredLimitPointsConverge_toSubseq`).

* `weakBckwdsDevKernelSeparationPassageCapture_of_farPointCapture`: (P1) ⇐ (B3-c).
* `weakBckwdsDevKernelSeparationSlabPassage_of_farPointCapture`: (KS-L1) ⇐ (B3-c) + (P3), using
  the proved (P2) `weakBckwdsDevKernelSeparationEarlierTime`.

No proof here uses `LemWeakBckwdsPseudoStatement`, (SC), (SC-a), (FX), (WC1), (WC2), (PW-*),
(K′), (D), (D-K), (K1)/(K1-a), CurvBall lemmas, `hstar`, `NashRowOriginalRadius*`, `hDevWA`,
hLim-Gen, CSR, Prop 17.1 or any spine box. No statement uses `d_s|ℛ = d_g`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange RicciFlow.Bamler.Transport
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Reverse subsequence transport -/

/-- Point convergence within heterogeneously equal correspondences of heterogeneously equal
families. -/
private theorem pcw_heq_transport_j636 {A J : Set ℝ} {I₁ I₂ : Option ℕ → Set ℝ}
    {P₁ : ∀ o, MetricFlowPair.{u} (I₁ o)} {P₂ : ∀ o, MetricFlowPair.{u} (I₂ o)}
    (hI : I₁ = I₂) (hP : HEq P₁ P₂)
    {C₁ : MetricFlow.Correspondence.{u, u} (fun o => (P₁ o).flow) A}
    {C₂ : MetricFlow.Correspondence.{u, u} (fun o => (P₂ o).flow) A} (hC : HEq C₁ C₂)
    {X₁ : ∀ o, (P₁ o).flow.SpaceTime} {X₂ : ∀ o, (P₂ o).flow.SpaceTime} (hX : HEq X₁ X₂)
    (h : C₂.PointConvergesWithin (fun o => (X₂ o).time) (fun o => (X₂ o).point) J) :
    C₁.PointConvergesWithin (fun o => (X₁ o).time) (fun o => (X₁ o).point) J := by
  subst hI
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hC
  obtain rfl := eq_of_heq hX
  exact h

/-- Reindexing respects heterogeneous equality of correspondences. -/
private theorem reindex_heq_j636 {A : Set ℝ} {I₁ I₂ : Option ℕ → Set ℝ}
    {P₁ : ∀ o, MetricFlowPair.{u} (I₁ o)} {P₂ : ∀ o, MetricFlowPair.{u} (I₂ o)}
    (hI : I₁ = I₂) (hP : HEq P₁ P₂)
    {C₁ : MetricFlow.Correspondence.{u, u} (fun o => (P₁ o).flow) A}
    {C₂ : MetricFlow.Correspondence.{u, u} (fun o => (P₂ o).flow) A} (hC : HEq C₁ C₂)
    (g : Option ℕ → Option ℕ) : HEq (C₁.reindex g) (C₂.reindex g) := by
  subst hI
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hC
  rfl

/-- **Convergence within the subsequence correspondence is convergence along the composite.**
Row points of `φ ∘ ψ` converging along `κ` within `thm1528SubseqCorrespondence Z φ R C ψ`
converge along `ψ ∘ κ` within `C` (the reverse of `centredLimitPointsConverge_toSubseq`). -/
theorem centredLimitPointsConverge_of_subseqCorrespondence [NeZero (Module.finrank ℝ E)]
    {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {ψ κ : ℕ → ℕ} {s : ℕ → ℝ} {x : ∀ n, (Z (φ (ψ (κ n)))).M}
    {p : R.flow.SpaceTime}
    (h : CentredLimitPointsConverge (thm1528SubseqCorrespondence Z φ R C ψ) κ s x p) :
    CentredLimitPointsConverge C (ψ ∘ κ) s x p := by
  obtain ⟨xs, hxs, hc⟩ := h
  refine ⟨xs, hxs, ?_⟩
  have hC₁ : HEq ((thm1528SubseqCorrespondence Z φ R C ψ).reindex (Option.map κ))
      ((C.reindex (Option.map ψ)).reindex (Option.map κ)) :=
    reindex_heq_j636 (thm1528_subseq_domains_eq Z φ ψ) (thm1528_subseq_family_heq Z φ ψ R)
      (thm1528SubseqCorrespondence_heq Z φ R C ψ) (Option.map κ)
  have hf : Option.map ψ ∘ Option.map κ = Option.map (ψ ∘ κ) :=
    funext fun o => Option.map_map ψ κ o
  have key : ∀ f f' : Option ℕ → Option ℕ, f = f' → HEq (C.reindex f) (C.reindex f') := by
    rintro f f' rfl
    rfl
  have hC₂ : HEq (C.reindex (Option.map (ψ ∘ κ)))
      ((C.reindex (Option.map ψ)).reindex (Option.map κ)) :=
    key _ _ hf.symm
  refine pcw_heq_transport_j636 (P₁ := fun o => limitRowFamily Z φ R (o.map (ψ ∘ κ)))
    (P₂ := fun o => limitRowFamily Z (φ ∘ ψ) R (o.map κ)) ?_ ?_ (hC₂.trans hC₁.symm)
    (X₂ := MetricFlow.SmoothConvergence.extend
      (P := fun o => limitRowFamily Z (φ ∘ ψ) R (o.map κ)) p xs) ?_ hc
  · funext o
    cases o <;> rfl
  · refine Function.hfunext rfl fun o o' ho => ?_
    obtain rfl := eq_of_heq ho
    cases o <;> rfl
  · refine Function.hfunext rfl fun o o' ho => ?_
    obtain rfl := eq_of_heq ho
    cases o <;> rfl

/-! ## (P1) over (B3-c) -/

/-- **(P1) ⇐ (B3-c).** The capture of bounded-base-moment points is the Bamler II capture
(B3-c) at the slice times `s₀ := t`, applied to the rows along `ξ ∘ κ₀ ∘ φ` with the slab
limit `(id, Rl, thm1528SubseqCorrespondence … Cr φ)`. -/
theorem weakBckwdsDevKernelSeparationPassageCapture_of_farPointCapture
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevKernelSeparationPassageCaptureStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t ht L hL D' ξ hξ hD κ₀ Rl Cr hlim φ hφ q hq
  have hξ' : StrictMono (ξ ∘ κ₀ ∘ φ) := hξ.comp (hlim.1.comp hφ)
  have hD' : ∀ j, 1 < D (L.subsequence ((ξ ∘ κ₀ ∘ φ) j)) := fun j => hD (κ₀ (φ j))
  have hsub := isLimitRowSlabLimit_subseq hlim hφ
  have hlim' : IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ' hD') id Rl
      (thm1528SubseqCorrespondence (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr φ) :=
    ⟨strictMono_id, hsub.2⟩
  have hs₀ : ∀ k, t (L.subsequence ((ξ ∘ κ₀ ∘ φ) k)) ∈
      Icc ((X (L.subsequence ((ξ ∘ κ₀ ∘ φ) k))).time - 131)
        (t (L.subsequence ((ξ ∘ κ₀ ∘ φ) k))) := fun k =>
    ⟨by linarith [(ht (L.subsequence ((ξ ∘ κ₀ ∘ φ) k))).2], le_rfl⟩
  obtain ⟨κ, hκ, slim, qlim, -, hqt, htend, hconv⟩ :=
    hB3c n hdim h2n Y X D ε y U ψ h t ht L hL D' (ξ ∘ κ₀ ∘ φ) hξ' hD'
      (fun k => t (L.subsequence ((ξ ∘ κ₀ ∘ φ) k))) q hs₀ hq id Rl _ hlim'
  subst hqt
  refine ⟨κ, hκ, qlim, ?_, htend, ?_⟩
  · refine isClosed_Icc.mem_of_tendsto htend (Eventually.of_forall fun k => ?_)
    have hk := ht (L.subsequence ((ξ ∘ κ₀ ∘ φ) (id (κ k))))
    exact ⟨by linarith [hk.2], by linarith [hk.1]⟩
  · exact centredLimitPointsConverge_of_subseqCorrespondence
      (Z := weakBckwdsDevSlabRows h L hξ hD) (φ := κ₀) (C := Cr) (ψ := φ) (κ := κ) hconv

/-! ## (KS-L1) over (B3-c) and (P3) -/

/-- **(KS-L1) ⇐ (B3-c) + (P3).** J621's glue over (P1) ⇐ (B3-c) (above), the proved (P2)
`weakBckwdsDevKernelSeparationEarlierTime` (J627) and the fixed-time passage (P3). -/
theorem weakBckwdsDevKernelSeparationSlabPassage_of_farPointCapture
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hPass : WeakBckwdsDevKernelSeparationFixedTimePassageStatement.{u} E) :
    WeakBckwdsDevKernelSeparationSlabPassageStatement.{u} E :=
  weakBckwdsDevKernelSeparationSlabPassage_of_children
    (weakBckwdsDevKernelSeparationPassageCapture_of_farPointCapture hB3c)
    weakBckwdsDevKernelSeparationEarlierTime hPass

end RicciFlow.Bamler.Structure
