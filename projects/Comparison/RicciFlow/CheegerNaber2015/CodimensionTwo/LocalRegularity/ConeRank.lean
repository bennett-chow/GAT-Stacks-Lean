import RicciFlow.Geometry.Metric.EuclideanCone.Recognition.CompactLink
import RicciFlow.CheegerNaber2015.RicciLimits.Dimension.CenteredSymmetry

/-! Lowering the Euclidean rank of a cone by taking the angular link of its transverse product. -/
noncomputable section
open WithLp
namespace Metric
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- Absorb a single Euclidean axis into the compact angular link, preserving the vertex. -/
theorem SplitCone.exists_lower_rank_isometry (k : ℕ) (Z : Type u) [MetricSpace Z] [CompactSpace Z] :
    ∃ (W : Type u) (_ : MetricSpace W) (_ : CompactSpace W)
      (e : SplitCone (k + 1) Z ≃ᵢ SplitCone k W), e vertex = vertex := by
  let A : WithLp 2 (Euc k × ℝ) ≃ₗᵢ[ℝ] Euc (k + 1) :=
    (((EuclideanSpace.basisFun (Fin k) ℝ).prod
      (OrthonormalBasis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv).repr
  let P := (ConeDilations.ofInnerProductSpace ℝ).withLpProd
    (EuclideanCone.coneDilations (Y := Z))
  let E := ((IsometryEquiv.withLpProdCongr 2 A.symm.toIsometryEquiv
    (IsometryEquiv.refl (EuclideanCone Z))).trans (IsometryEquiv.withLpProdAssoc 2 _ _ _)).trans
    (IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.refl _) P.polarIsometry.symm)
  refine ⟨P.UnitLink, inferInstance, inferInstance, E, ?_⟩
  change toLp 2 ((A.symm 0).fst, P.polarIsometry.symm (toLp 2 ((A.symm 0).snd, _))) = _
  rw [map_zero]
  exact congrArg (fun z => toLp 2 ((0 : Euc k), z))
    (P.polarIsometry.symm_apply_eq.mpr P.polarIsometry_vertex.symm)

/-- Every higher-rank compact-link cone is symmetric in all smaller ranks. -/
theorem IsKSymmetric.mono_rank {X : Type u} [MetricSpace X] {k j : ℕ} (h : IsKSymmetric j X)
    (hkj : k ≤ j) : IsKSymmetric k X := by
  induction j, hkj using Nat.le_induction with
  | base => exact h
  | succ i _ ih =>
    obtain ⟨Z, _, _, ⟨J⟩⟩ := h
    obtain ⟨W, _, _, e, _⟩ := SplitCone.exists_lower_rank_isometry i Z
    exact ih ⟨W, inferInstance, inferInstance, ⟨J.trans e⟩⟩

end Metric
