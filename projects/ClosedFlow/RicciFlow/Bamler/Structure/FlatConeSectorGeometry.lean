/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173StagedChartsGen

/-! # The geometry of the cone sector map, in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5742–5777). Proof of the child `NConeSectorGeometryStatementGen`
(`Prop173StagedChartsGen`): for an arc-length parametrization `γ` of a link circle, the cone
sector map `(θ, r, u) ↦ S.cone (γ θ, r, u)` is smooth on `r > 0` and pulls the limit metric
back to `dr² + r² dθ² + |du|²`.

Near `p` with `r > 0`, with `c` the link chart at `γ p.1`, the map is `K_c ∘ ψ` with
`K_c z = S.cone (c⁻¹ z₁, z₂)` (smooth by `cone_smooth`) and `ψ q = (c (γ q.1), q.2)`; the chain
rule and `cone_isometry` give the pullback `v_r² + r² g^N(γ' v_θ, γ' v_θ) + |v_u|²`, and `γ` has
unit speed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Manifold
open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`NConeSectorGeometryStatementGen` holds.** -/
theorem nConeSectorGeometryGen (n : ℕ) : NConeSectorGeometryStatementGen.{u} E n := by
  intro X y t S ℓ γ hγ
  have hγc : Continuous γ := hγ.smooth.continuous
  have key : ∀ p : NSplitConeModel (n - 2), 0 < p.2.1 →
      ContMDiffAt 𝓘(ℝ, NSplitConeModel (n - 2)) (𝓡 n) ∞ (nConeSectorMap S γ) p ∧
      ∀ v : NSplitConeModel (n - 2),
        S.metric.inner (nConeSectorMap S γ p)
          (mfderiv 𝓘(ℝ, NSplitConeModel (n - 2)) (𝓡 n) (nConeSectorMap S γ) p v)
          (mfderiv 𝓘(ℝ, NSplitConeModel (n - 2)) (𝓡 n) (nConeSectorMap S γ) p v) =
        nSplitConeQuadratic p v := by
    intro p hp
    set c := chartAt (EuclideanSpace ℝ (Fin 1)) (γ p.1) with hcdef
    have hc : c ∈ atlas (EuclideanSpace ℝ (Fin 1)) S.Link := chart_mem_atlas _ _
    have hsrc : γ p.1 ∈ c.source := mem_chart_source _ _
    let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun θ => c (γ θ)
    let ψ : NSplitConeModel (n - 2) →
        EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin (n - 2)) := fun q => (f q.1, q.2)
    let Kc : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin (n - 2)) → S.Limit :=
      fun z => S.cone (c.symm z.1, z.2.1, z.2.2)
    have hUθ : γ ⁻¹' c.source ∈ 𝓝 p.1 :=
      hγc.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hsrc)
    have hev : nConeSectorMap S γ =ᶠ[𝓝 p] Kc ∘ ψ := by
      have : (fun q : NSplitConeModel (n - 2) => q.1) ⁻¹' (γ ⁻¹' c.source) ∈ 𝓝 p :=
        continuous_fst.continuousAt.preimage_mem_nhds hUθ
      filter_upwards [this] with q hq
      simp only [nConeSectorMap, Function.comp_apply, Kc, ψ, f, c.left_inv hq]
    have hfm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ f p.1 :=
      (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hsrc)).comp p.1
        hγ.smooth.contMDiffAt
    have hfd : ContDiffAt ℝ ∞ f p.1 := contMDiffAt_iff_contDiffAt.1 hfm
    set f' := fderiv ℝ f p.1 with hf'
    have hψd : HasFDerivAt ψ ((f'.comp (ContinuousLinearMap.fst ℝ ℝ _)).prod
        (ContinuousLinearMap.snd ℝ ℝ _)) p :=
      ((hfd.differentiableAt (by simp)).hasFDerivAt.comp p hasFDerivAt_fst).prodMk
        hasFDerivAt_snd
    have hψc : ContMDiffAt 𝓘(ℝ, NSplitConeModel (n - 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin (n - 2))) ∞ ψ p :=
      contMDiffAt_iff_contDiffAt.2 ((hfd.comp p contDiffAt_fst).prodMk contDiffAt_snd)
    have hmem : ψ p ∈ c.target ×ˢ
        (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (n - 2))))) :=
      ⟨c.map_source hsrc, hp, mem_univ _⟩
    have hopen : IsOpen (c.target ×ˢ
        (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (n - 2)))))) :=
      c.open_target.prod (isOpen_Ioi.prod isOpen_univ)
    have hKc : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin (n - 2)))
        (𝓡 n) ∞ Kc (ψ p) :=
      (S.cone_smooth c hc).contMDiffAt (hopen.mem_nhds hmem)
    refine ⟨(hKc.comp p hψc).congr_of_eventuallyEq hev, fun v => ?_⟩
    have hKcd : MDifferentiableAt
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin (n - 2))) (𝓡 n) Kc (ψ p) :=
      hKc.mdifferentiableAt (by simp)
    have hψmd : MDifferentiableAt 𝓘(ℝ, NSplitConeModel (n - 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin (n - 2))) ψ p :=
      hψc.mdifferentiableAt (by simp)
    have hψv : mfderiv 𝓘(ℝ, NSplitConeModel (n - 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin (n - 2))) ψ p v =
        (f' v.1, v.2.1, v.2.2) := by
      rw [(hasMFDerivAt_iff_hasFDerivAt.2 hψd).mfderiv]
      rfl
    have hmf : mfderiv 𝓘(ℝ, NSplitConeModel (n - 2)) (𝓡 n) (nConeSectorMap S γ) p v =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin (n - 2))) (𝓡 n) Kc
          (ψ p) (f' v.1, v.2.1, v.2.2) := by
      rw [hev.mfderiv_eq]
      change mfderiv 𝓘(ℝ, NSplitConeModel (n - 2)) (𝓡 n) (Kc ∘ ψ) p v = _
      refine (mfderiv_comp_apply p hKcd hψmd v).trans ?_
      rw [hψv]
    have hbase : nConeSectorMap S γ p = Kc (ψ p) := hev.eq_of_nhds
    rw [hmf, hbase, S.cone_isometry c hc (ψ p) hmem]
    have hsymm : MDifferentiableAt (𝓡 1) (𝓡 1) c.symm (f p.1) :=
      ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
        (c.open_target.mem_nhds (c.map_source hsrc))).mdifferentiableAt (by simp)
    have hfmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) f p.1 :=
      hfm.mdifferentiableAt (by simp)
    have hγd : ∀ w : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ p.1 w =
        mfderiv (𝓡 1) (𝓡 1) c.symm (f p.1) (f' w) := by
      intro w
      have hev' : γ =ᶠ[𝓝 p.1] c.symm ∘ f := by
        filter_upwards [hUθ] with θ hθ
        simp only [Function.comp_apply, f, c.left_inv hθ]
      have e3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) f p.1 w = f' w := by
        rw [mfderiv_eq_fderiv]
        rfl
      rw [hev'.mfderiv_eq]
      change mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (c.symm ∘ f) p.1 w = _
      refine (mfderiv_comp_apply p.1 hsymm hfmd w).trans ?_
      rw [e3]
    have hlink : mfderiv (𝓡 1) (𝓡 1) c.symm (f p.1) (f' v.1) =
        v.1 • mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ p.1 1 := by
      have e1 : f' v.1 = v.1 • f' 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      refine ((congrArg (fun w => mfderiv (𝓡 1) (𝓡 1) c.symm (f p.1) w) e1).trans
        (map_smul _ _ _)).trans ?_
      exact (congrArg (fun w => v.1 • w) (hγd 1)).symm
    have hb : c.symm (f p.1) = γ p.1 := c.left_inv hsrc
    change v.2.1 * v.2.1 + p.2.1 ^ 2 * S.linkMetric.inner (c.symm (f p.1))
        (mfderiv (𝓡 1) (𝓡 1) c.symm (f p.1) (f' v.1))
        (mfderiv (𝓡 1) (𝓡 1) c.symm (f p.1) (f' v.1)) + ⟪v.2.2, v.2.2⟫ = _
    rw [hlink, hb]
    simp only [map_smul, smul_apply, smul_eq_mul, hγ.unit_speed p.1,
      nSplitConeQuadratic, real_inner_self_eq_norm_sq]
    ring
  exact ⟨fun p hp => (key p hp).1.contMDiffWithinAt, fun p hp v => (key p hp).2 v⟩

end RicciFlow.Bamler.Structure
