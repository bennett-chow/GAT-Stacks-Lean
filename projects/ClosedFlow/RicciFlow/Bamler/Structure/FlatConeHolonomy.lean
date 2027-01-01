/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LemWeakBckwdsPseudoConeProduced
import RicciFlow.Bamler.Structure.FlatConeSectorGeometry
import RicciFlow.Analysis.Manifold.ArcLengthCircle
import RicciFlow.Analysis.Manifold.FlatConeHolonomy

/-! # The holonomy child `FlatConeDevelopmentLinkLengthStatement`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7299: a link component of a flat
cone `C(N₀) × ℝ^k` that develops locally isometrically into `ℝ^{k+2}` has length `≥ 2π`.

`flatConeDevelopmentLinkLength_of_children` proves the frozen
`FlatConeDevelopmentLinkLengthStatement` over two existing generic children:

* `ArcLengthCircleStatement` (`RicciFlow.Analysis.Manifold.ArcLengthCircle`): the component
  `N₀ ∋ θ₀` is parametrized by an `ℓ`-periodic unit-speed curve `γ`, with
  `vol N₀ = ℓ`;
* `NConeSectorGeometryStatementGen` (`Prop173StagedChartsGen`): the cone sector map
  `(θ, r, y) ↦ L.cone (γ θ, r, y)` is smooth on `r > 0` and pulls `L.metric` back to
  `dr² + r² dθ² + |dy|²`.

Composing with the development `F`, `Φ = F ∘ cone ∘ (γ × id)` is an `ℓ`-periodic flat
development of the cone coordinates into `ℝ^{k+2}`, and
`two_pi_le_of_flatConeDevelopment` (proved, `Analysis.Manifold.FlatConeHolonomy`) gives
`2π ≤ ℓ`.

The second child is proved (`nConeSectorGeometryGen`, `FlatConeSectorGeometry`), so
`flatConeDevelopmentLinkLength_of_arcLength` rests on `ArcLengthCircleStatement` alone, and
`lemWeakBckwdsPseudo_of_flatDevelopment` gives `Lem_weak_bckwds_pseudo` over the working
assumption at `Δ = 2`, the cone engine, the analytic flat-development child
`WeakBckwdsFlatDevelopmentStatement` and `ArcLengthCircleStatement`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Manifold
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`FlatConeDevelopmentLinkLengthStatement` over the arc-length circle and the cone
sector geometry children.** -/
theorem flatConeDevelopmentLinkLength_of_children (hArc : ArcLengthCircleStatement.{u})
    (hGeom : ∀ n : ℕ, NConeSectorGeometryStatementGen.{u} E n) :
    FlatConeDevelopmentLinkLengthStatement.{u} E := by
  intro n k hn X y t L θ₀ F hF
  subst hn
  obtain ⟨ℓ, γ, hγ0, hγ⟩ := hArc L.Link L.linkMetric θ₀
  obtain ⟨hKs₀, hKiso₀⟩ := hGeom (k + 2) X y t L ℓ γ hγ
  have hKs : ContMDiffOn 𝓘(ℝ, NSplitConeModel k) (𝓡 (k + 2)) ∞ (nConeSectorMap L γ)
      {p | 0 < p.2.1} := hKs₀
  have hKiso : ∀ p : NSplitConeModel k, 0 < p.2.1 → ∀ v : NSplitConeModel k,
      L.metric.inner (nConeSectorMap L γ p)
          (mfderiv 𝓘(ℝ, NSplitConeModel k) (𝓡 (k + 2)) (nConeSectorMap L γ) p v)
          (mfderiv 𝓘(ℝ, NSplitConeModel k) (𝓡 (k + 2)) (nConeSectorMap L γ) p v) =
        nSplitConeQuadratic p v := hKiso₀
  let _ : MeasurableSpace L.Link := borel L.Link
  have : BorelSpace L.Link := ⟨rfl⟩
  have hcomp : range γ = connectedComponent θ₀ := by rw [hγ.range_eq, hγ0]
  have hγm : Measurable γ := hγ.smooth.continuous.measurable
  have hvol : riemannianVolumeMeasure (𝓡 1) L.Link L.linkMetric (connectedComponent θ₀) =
      ENNReal.ofReal ℓ := by
    rw [← hcomp, ← Measure.restrict_apply_univ, hγ.volume_eq,
      Measure.map_apply hγm MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico, sub_zero]
  change ENNReal.ofReal (2 * Real.pi) ≤
    riemannianVolumeMeasure (𝓡 1) L.Link L.linkMetric (connectedComponent θ₀)
  rw [hvol]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmaps : MapsTo (nConeSectorMap L γ) {p | 0 < p.2.1} (L.sector θ₀) := fun p hp =>
    ⟨(γ p.1, p.2.1, p.2.2), ⟨hcomp ▸ mem_range_self _, hp⟩, rfl⟩
  let Φ : NSplitConeModel k → EuclideanSpace ℝ (Fin (k + 2)) := F ∘ (nConeSectorMap L γ)
  have hopen : IsOpen {p : NSplitConeModel k | 0 < p.2.1} := isOpen_flatConeSector
  have hKd : ∀ p : NSplitConeModel k, 0 < p.2.1 →
      MDifferentiableAt 𝓘(ℝ, NSplitConeModel k) (𝓡 (k + 2)) (nConeSectorMap L γ) p :=
    fun p hp =>
    (hKs.contMDiffAt (hopen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hFd : ∀ p : NSplitConeModel k, 0 < p.2.1 →
      MDifferentiableAt (𝓡 (k + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) F
        (nConeSectorMap L γ p) := by
    intro p hp
    by_contra hnd
    have h1 := hF.2 (nConeSectorMap L γ p) (hmaps hp)
      (mfderiv 𝓘(ℝ, NSplitConeModel k) (𝓡 (k + 2)) (nConeSectorMap L γ) p (0, 1, 0))
      (mfderiv 𝓘(ℝ, NSplitConeModel k) (𝓡 (k + 2)) (nConeSectorMap L γ) p (0, 1, 0))
    rw [mfderiv_zero_of_not_mdifferentiableAt hnd, hKiso p hp] at h1
    simp only [zero_apply, nSplitConeQuadratic] at h1
    have h0 : (inner ℝ (0 : EuclideanSpace ℝ (Fin (k + 2))) 0 : ℝ) = 0 := inner_zero_left _
    have h1' := h0.symm.trans h1
    norm_num at h1'
  refine two_pi_le_of_flatConeDevelopment (W := EuclideanSpace ℝ (Fin (k + 2)))
    (by simp) Φ hγ.length_pos ?_ ?_ ?_
  · exact contMDiffOn_iff_contDiffOn.1 (hF.1.comp hKs hmaps)
  · intro p
    simp only [Φ, Function.comp_apply, nConeSectorMap, Prod.fst_add, Prod.snd_add,
      add_zero, hγ.periodic p.1]
  · intro p hp v
    have hd : fderiv ℝ Φ p v = mfderiv (𝓡 (k + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) F
        (nConeSectorMap L γ p)
          (mfderiv 𝓘(ℝ, NSplitConeModel k) (𝓡 (k + 2)) (nConeSectorMap L γ) p v) := by
      have e1 : mfderiv 𝓘(ℝ, NSplitConeModel k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) Φ p v =
          fderiv ℝ Φ p v := by
        rw [mfderiv_eq_fderiv]
        rfl
      rw [← e1]
      exact mfderiv_comp_apply p (hFd p hp) (hKd p hp) v
    rw [hd]
    refine (real_inner_self_eq_norm_sq _).symm.trans ?_
    refine (hF.2 (nConeSectorMap L γ p) (hmaps hp) _ _).trans ?_
    rw [hKiso p hp v]
    rfl

/-- **`FlatConeDevelopmentLinkLengthStatement` over the arc-length circle child only.** -/
theorem flatConeDevelopmentLinkLength_of_arcLength (hArc : ArcLengthCircleStatement.{u}) :
    FlatConeDevelopmentLinkLengthStatement.{u} E :=
  flatConeDevelopmentLinkLength_of_children hArc fun n => nConeSectorGeometryGen n

/-- **Bamler III, `Lem_weak_bckwds_pseudo`, over the working assumption at `Δ = 2`, the cone
engine, the analytic flat-development child and the arc-length circle child.** -/
theorem lemWeakBckwdsPseudo_of_flatDevelopment (hWA : WorkingAssumptionStatement.{u} E 2)
    (hCone : ∀ n : ℕ, SplitConeLimitStatementGen'.{u} E n (n - 2) 1 2)
    (hDev : WeakBckwdsFlatDevelopmentStatement.{u} E)
    (hArc : ArcLengthCircleStatement.{u}) :
    LemWeakBckwdsPseudoStatement.{u} E :=
  lemWeakBckwdsPseudo_of_development hWA hCone hDev
    (flatConeDevelopmentLinkLength_of_arcLength hArc)

end RicciFlow.Bamler.Structure
