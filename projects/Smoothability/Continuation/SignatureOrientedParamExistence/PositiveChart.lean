import Continuation.DeterminantOrientation.Donor.ManifoldOrientation
import Continuation.SignatureTangentOrientation.LocalFamily
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-! A centered positively oriented partial chart at each interior point. -/
noncomputable section
open Set Filter Manifold Bundle Module
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

private def positiveChartTranslation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ where
  toEquiv := Equiv.addRight v
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

private def restrictPositiveChart
    {E F H G M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
    (φ : PartialDiffeomorph I J M N ∞) (U : Set M) (hU : IsOpen U) :
    PartialDiffeomorph I J M N ∞ where
  __ := φ.toOpenPartialHomeomorph.restrOpen U hU
  contMDiffOn_toFun := φ.contMDiffOn_toFun.mono inter_subset_left
  contMDiffOn_invFun := φ.contMDiffOn_invFun.mono inter_subset_left

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Every interior point of an oriented manifold of positive dimension has a centered
coordinate map whose differential preserves the prescribed orientation. -/
theorem exists_centered_positive_affineChart_of_isInteriorPoint {m : ℕ}
    (o : ManifoldOrientation I M (m + 1)) (p : M) (hpInterior : I.IsInteriorPoint p) :
    ∃ c : PartialDiffeomorph 𝓘(ℝ, Fin (m + 1) → ℝ) I (Fin (m + 1) → ℝ) M ∞,
    ∃ L : (Fin (m + 1) → ℝ) ≃L[ℝ] E,
      0 ∈ c.source ∧ c 0 = p ∧
      (∀ x (hx : x ∈ c.source), Orientation.map (Fin (m + 1))
        ((c.isLocalDiffeomorphAt _ _ ∞ hx).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        (Pi.basisFun ℝ (Fin (m + 1))).orientation = o.orientation (c x)) ∧
      MapsTo c c.source (extChartAt I p).source ∧
      ∀ y ∈ c.source, extChartAt I p (c y) = L y + extChartAt I p p := by
  classical
  let c := TauCeti.extChartPartialDiffeomorph I ∞ p
  have hp : p ∈ c.source := (TauCeti.mem_extChartPartialDiffeomorph_source I ∞ p).mpr hpInterior
  have hpT : p ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact mem_chart_source H p
  obtain ⟨U, hUo, hpU, hUT, hU⟩ := o.locally_constant p p hpT
  let oE := Orientation.map (Fin (m + 1)) (tangentChartEquiv I M p p hpT) (o.orientation p)
  let b := oE.someBasis (by simpa using o.dimension_eq.symm)
  let L : (Fin (m + 1) → ℝ) ≃L[ℝ] E :=
    ((Pi.basisFun ℝ (Fin (m + 1))).equiv b (Equiv.refl _)).toContinuousLinearEquiv
  let d := L.toDiffeomorph.trans (positiveChartTranslation (c p))
  let F := d.toPartialDiffeomorph.trans c.symm
  have hF0 : (0 : Fin (m + 1) → ℝ) ∈ F.source := by
    refine ⟨mem_univ _, ?_⟩
    change L 0 + c p ∈ c.target
    rw [map_zero, zero_add]
    exact c.map_source' hp
  have hFp : F (0 : Fin (m + 1) → ℝ) = p := by
    change c.symm (L 0 + c p) = p
    rw [map_zero, zero_add]
    exact c.left_inv' hp
  let A := F.source ∩ F ⁻¹' U
  have hAo : IsOpen A := F.toOpenPartialHomeomorph.isOpen_inter_preimage hUo
  have h0A : (0 : Fin (m + 1) → ℝ) ∈ A := ⟨hF0, by
    change F 0 ∈ U
    rwa [hFp]⟩
  refine ⟨restrictPositiveChart F A hAo, L, ⟨hF0, h0A⟩, hFp, ?_, ?_, ?_⟩
  · intro x hx
    have hxF : x ∈ F.source := hx.1
    have hxU : F x ∈ U := hx.2.2
    let T : E ≃ₗ[ℝ] E := tangentChartEquiv I M p (F x) (hUT hxU)
    let B : (Fin (m + 1) → ℝ) ≃L[ℝ] E :=
      (F.isLocalDiffeomorphAt _ _ ∞ hxF).mfderivToContinuousLinearEquiv (by simp)
    have hT (v : E) : T v = mfderiv I 𝓘(ℝ, E) c (F x) v := by
      have hc : ⇑c = (extChartAt I p : M → E) := TauCeti.coe_extChartPartialDiffeomorph I ∞ p
      rw [hc]
      change (trivializationAt E (TangentSpace I) p).linearEquivAt ℝ (F x) (hUT hxU) v = _
      erw [Trivialization.linearEquivAt_apply]
      erw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ
        (trivializationAt E (TangentSpace I) p) (hUT hxU)]
      erw [TangentBundle.continuousLinearMapAt_trivializationAt
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hUT hxU)]
      rfl
    have hcomp : B.toLinearEquiv.trans T = L.toLinearEquiv := by
      ext v
      change T (mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) I F x v) = L v
      erw [hT, ← mfderiv_comp_apply x (c.mdifferentiableAt (by simp) (c.symm.map_source' hxF.2))
        (F.mdifferentiableAt (by simp) hxF)]
      have heq : (c ∘ F) =ᶠ[𝓝 x] d := by
        filter_upwards [F.open_source.mem_nhds hxF] with y hy
        exact c.right_inv' hy.2
      rw [heq.mfderiv_eq]
      change mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, E) (fun y => L y + c p) x v = L v
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (fun y => L y + c p) x v = L v
      rw [(L.hasFDerivAt.add_const (c p)).fderiv]
      rfl
    have hL : Orientation.map (Fin (m + 1)) L.toLinearEquiv
        (Pi.basisFun ℝ (Fin (m + 1))).orientation = oE := by
      rw [← Basis.orientation_map]
      have hb : (Pi.basisFun ℝ (Fin (m + 1))).map L.toLinearEquiv = b := by
        ext i : 1
        exact Basis.equiv_apply _ _ _ _
      rw [hb]
      exact oE.someBasis_orientation _
    apply (Orientation.map (Fin (m + 1)) T).injective
    change Orientation.map (Fin (m + 1)) T
      (Orientation.map (Fin (m + 1)) B.toLinearEquiv
        (Pi.basisFun ℝ (Fin (m + 1))).orientation) =
      Orientation.map (Fin (m + 1)) T (o.orientation (F x))
    rw [← DifferentialGeometry.orientation_map_trans, hcomp, hL]
    exact (hU (F x) hxU).symm
  · intro y hy
    have hyc : F y ∈ c.source := c.symm.map_source' hy.1.2
    rw [TauCeti.extChartPartialDiffeomorph_source] at hyc
    exact hyc.1
  · intro y hy
    have hcc : ⇑c = (extChartAt I p : M → E) := TauCeti.coe_extChartPartialDiffeomorph I ∞ p
    rw [← hcc]
    exact c.right_inv' hy.1.2

/-- Every interior point of an oriented manifold of positive dimension has a centered
coordinate map whose differential preserves the prescribed orientation. -/
theorem exists_centered_positive_partialDiffeomorph_of_isInteriorPoint {m : ℕ}
    (o : ManifoldOrientation I M (m + 1)) (p : M) (hpInterior : I.IsInteriorPoint p) :
    ∃ c : PartialDiffeomorph 𝓘(ℝ, Fin (m + 1) → ℝ) I (Fin (m + 1) → ℝ) M ∞,
      0 ∈ c.source ∧ c 0 = p ∧
      ∀ x (hx : x ∈ c.source), Orientation.map (Fin (m + 1))
        ((c.isLocalDiffeomorphAt _ _ ∞ hx).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        (Pi.basisFun ℝ (Fin (m + 1))).orientation = o.orientation (c x) := by
  obtain ⟨c, _, h0, hcp, hc, _, _⟩ :=
    exists_centered_positive_affineChart_of_isInteriorPoint o p hpInterior
  exact ⟨c, h0, hcp, hc⟩

end DifferentialGeometry.Topology
