/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkCylinderSubconvergeChildren

/-! # (κ1b-2-i-b-1) over its two children: cylinder subconvergence

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131. This file closes the frozen
`CentredLimitWindowLinkCylinderSubconvergeStatement` (`CentredLimitWindowLinkKernelFloorChildren`)
over `CentredLimitWindowLinkWorldlineConvergeStatement` and
`CentredLimitWindowCylinderCaptureStatement` (`CentredLimitWindowLinkCylinderSubconvergeChildren`).

* Compactness: the slice times `sₖ ∈ [-5/8, -1/2 - ε]` converge to some `s∞` along `ν`.
* Link-worldline convergence (child 1, along `ψ ∘ μ ∘ ν`): the link points `(xₙ, T + s_{ν k})`
  converge within `C` to the regular point `c'(b, s∞)` of the link chart of `WindowFiberLink`.
* Cylinder capture (child 2), fed by the frozen curvature floor on `J_ε` at the link points: a
  further subsequence `μ''` of the cylinder points converges within `C` to `x∞ ∈ ℛ`.
* The time limit: `𝔱 x∞ = lim (s'ₖ - T) ≤ -1/2 - ε < -1/2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] neZero_finrank_euclidean_four

/-- **The limit time of convergence within `C`** is the limit of the shifted times. -/
theorem centredLimitPointsConverge_tendsto_time [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    {σ : ℕ → ℕ} {s : ℕ → ℝ} {x : ∀ n, (Z (φ (σ n))).M} {q : R.flow.SpaceTime}
    (h : CentredLimitPointsConverge C σ s x q) :
    Tendsto s atTop (𝓝 (q.time : ℝ)) := by
  obtain ⟨xs, hxs, hc⟩ := h
  exact hc.1.congr fun n => (hxs n).1

/-- **(κ1b-2-i-b-1) over its two children** (see the module docstring). -/
theorem centredLimitWindowLinkCylinderSubconverge_of_children
    (h1 : CentredLimitWindowLinkWorldlineConvergeStatement.{u} E)
    (h2 : CentredLimitWindowCylinderCaptureStatement.{u} E) :
    CentredLimitWindowLinkCylinderSubconvergeStatement.{u} E := by
  intro _ _hEps hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim _hflat κ hκ c₀ q₀ _hq₀ hc₀d
    hc₀t _hp κ' hκ' c _q hq _yinf _hcd _hci _hcq _hsm _hid _hy0 _hconv _hcpt _hext Lc hreach ψ hψ
    _yS _hcoord _hgram _hhess _Φ _hΦ _hΦ0 _hadd _hvec x q' hlink ε hε _hε8 r hr0 hr1 hrev μ hμ
    sq s'q wq hsq hs'q hwq
  obtain ⟨c', b, _h₁, h₂, hsub, -, hb⟩ := hlink
  obtain ⟨sinf, hsinf, ν, hν, hlimν⟩ := isCompact_Icc.tendsto_subseq hsq
  have hsc : sinf ∈ c'.times :=
    hsub (Icc_subset_uIcc ⟨hsinf.1, by linarith [hsinf.2]⟩)
  have hreg : c'.toSpaceTime (b, ⟨sinf, hsc⟩) ∈ R.flow.regularPart := by
    rcases eq_or_lt_of_le hsinf.1 with h58 | h58
    · subst h58
      exact (show c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩) ∈ R.flow.regularPart by
        rw [hb]
        exact ((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart).2)
    · have hlt : sinf < -1 / 2 := by linarith [hsinf.2]
      exact ⟨c', mem_nhdsWithin_of_mem_nhds (mem_of_superset (Ioo_mem_nhds h58 hlt)
        fun t ht => hsub (Icc_subset_uIcc (Ioo_subset_Icc_self ht))), ⟨(b, ⟨sinf, hsc⟩), rfl⟩⟩
  have hsq' : ∀ k, (sq ∘ ν) k ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := fun k =>
    ⟨(hsq (ν k)).1, show sq (ν k) ≤ -1 / 2 by linarith [(hsq (ν k)).2]⟩
  have hc1 := h1 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim c₀ q₀ hc₀d hc₀t Lc (κ ∘ κ')
    (hκ.comp hκ') x (hreach x) c' b h₂ hsub hb (ψ ∘ μ ∘ ν) (hψ.comp (hμ.comp hν)) (sq ∘ ν) hsq'
    sinf hsc hlimν
  have hfloor : ∀ᶠ k in atTop, ENNReal.ofReal r ≤
      curvatureRadius (X (φ ((κ ∘ κ') ((ψ ∘ μ ∘ ν) k)))).data.S
        (Lc.chart ((κ ∘ κ') ((ψ ∘ μ ∘ ν) k)) x)
        ((h.limitRow Y hent (φ ((κ ∘ κ') ((ψ ∘ μ ∘ ν) k)))).T + (sq ∘ ν) k) :=
    ((hμ.comp hν).tendsto_atTop.eventually hrev).mono fun k hk => hk _ (hsq (ν k))
  obtain ⟨μ'', hμ'', xinf, hxreg, hxc⟩ := h2 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim
    ((κ ∘ κ') ∘ (ψ ∘ μ ∘ ν)) ((hκ.comp hκ').comp (hψ.comp (hμ.comp hν)))
    (fun k => Lc.chart ((κ ∘ κ') ((ψ ∘ μ ∘ ν) k)) x) (sq ∘ ν)
    (c'.toSpaceTime (b, ⟨sinf, hsc⟩)) hreg hsq' hc1 r hr0 hr1
    hfloor (s'q ∘ ν) (fun k => wq (ν k)) (fun k => hs'q (ν k)) (fun k => hwq (ν k))
  refine ⟨ν ∘ μ'', hν.comp hμ'', xinf, hxreg, ?_, hxc⟩
  have ht := centredLimitPointsConverge_tendsto_time hxc
  have hle := le_of_tendsto' ht fun k =>
    sub_le_iff_le_add.mpr ((hs'q (ν (μ'' k))).2.trans
      ((add_le_add (le_refl _) (hsq (ν (μ'' k))).2).trans_eq (add_comm _ _)))
  linarith

end RicciFlow.Bamler.Structure
