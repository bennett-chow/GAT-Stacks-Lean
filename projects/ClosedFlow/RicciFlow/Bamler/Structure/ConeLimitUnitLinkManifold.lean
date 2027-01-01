/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitHessianConeChart
import RicciFlow.Bamler.Structure.ConeLimitUnitLink
import DifferentialGeometry.Topology.Manifold.SubmersionFiber
import DifferentialGeometry.Geometry.Metric.Pullback.Local

/-! # The unit link of a static split limit is a compact manifold

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (lines 5742–5830). We prove `UnitLinkManifoldStatement`
(`unitLinkManifold`): for `m + k = 3`, the unit link `N = {q = 1, y = 0}` of a static
split limit with the radial identities and compact shells is a compact nonempty
`m`-manifold, smoothly and injectively mapped onto `{q = 1, y = 0}`, with the pulled
back metric.

* `F = (q, y) : Limit → ℝ × ℝᵏ` is a submersion on `{q > 0}`
  (`mfderiv_radialCoordinateMap_surjective`), so `(1, 0)` is a regular value;
* the regular fibre `F⁻¹(1, 0)` is an embedded submanifold modelled on
  `ℝ^(4 - (1 + k)) = ℝ^m` (`submersionFiberChartedSpace`, the complement transported
  to `EuclideanSpace ℝ (Fin m)`), the inclusion is smooth with injective differential;
* the fibre is the compact shell `{q ∈ [1, 1], |yₐ| ≤ 0}`, nonempty by the compact
  shells hypothesis;
* the metric is the pullback of the limit metric by the inclusion
  (`SmoothRiemannianMetric.pullbackOfImmersion`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The unit link manifold** (`UnitLinkManifoldStatement`). The regular fibre
`F⁻¹(1, 0)` of `F = (q, y)`, with the submersion charts and the pulled back metric. -/
theorem unitLinkManifold {k m : ℕ} : UnitLinkManifoldStatement.{u} E k m := by
  intro hmk X y t L hR hP
  let f : L.Limit → ℝ × (Fin k → ℝ) := L.radialCoordinateMap
  let c : ℝ × (Fin k → ℝ) := (1, 0)
  have hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ × (Fin k → ℝ)) ∞ f := L.radialCoordinateMap_contMDiff
  have hpos (x : L.Limit) (hx : f x = c) : 0 < L.radialPotential x := by
    have h1 : L.radialPotential x = 1 := congrArg Prod.fst hx
    rw [h1]
    exact one_pos
  have hrank : Module.finrank ℝ
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) -
        Module.finrank ℝ (ℝ × (Fin k → ℝ))) → ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [Module.finrank_fin_fun, finrank_euclideanSpace, Fintype.card_fin,
      finrank_euclideanSpace, Fintype.card_fin, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fin_fun]
    omega
  let e := ContinuousLinearEquiv.ofFinrankEq hrank
  have h (x : L.Limit) (hx : f x = c) : Manifold.IsSubmersionAtOfComplement
      (EuclideanSpace ℝ (Fin m)) (𝓡 4) 𝓘(ℝ, ℝ × (Fin k → ℝ)) ∞ f x :=
    (isSubmersionAtOfComplement_of_surjective_mfderiv f hf x
      (L.mfderiv_radialCoordinateMap_surjective hR (hpos x hx))).trans_F e
  let _ := submersionFiberChartedSpace f c h
  have _ := submersionFiberIsManifold f c h
  have hset : {x : L.Limit | f x = c} =
      {x | L.radialPotential x ∈ Icc 1 1 ∧ ∀ i, |L.coordinate i x| ≤ 0} := by
    ext x
    simp only [mem_ofPred_eq, Icc_self, mem_singleton_iff, abs_nonpos_iff, f, c,
      SplitStaticLimit.radialCoordinateMap, Prod.mk.injEq, funext_iff, Pi.zero_apply]
  have hcpt : IsCompact {x : L.Limit | f x = c} := by
    rw [hset]
    exact hP.2 1 1 0 one_pos
  have _ : CompactSpace {x : L.Limit // f x = c} := isCompact_iff_compactSpace.mp hcpt
  have hincl := contMDiff_submersionFiberInclusion f c h
  have hinj := mfderiv_submersionFiberInclusion_injective f c h
  obtain ⟨x0, hx0q, hx0y⟩ := hP.1
  refine ⟨{
    Link := {x : L.Limit // f x = c}
    link_nonempty := ⟨⟨x0, Prod.ext hx0q (funext hx0y)⟩⟩
    incl := Subtype.val
    incl_smooth := hincl
    incl_injective := Subtype.val_injective
    range_incl := ?_
    linkMetric := L.metric.pullbackOfImmersion Subtype.val hincl hinj
    linkMetric_inner := fun n v w =>
      L.metric.pullbackOfImmersion_inner Subtype.val hincl hinj n v w }⟩
  rw [Subtype.range_val_subtype]
  ext x
  simp only [mem_ofPred_eq, f, c, SplitStaticLimit.radialCoordinateMap, Prod.mk.injEq,
    funext_iff, Pi.zero_apply]

end RicciFlow.Bamler.Structure
