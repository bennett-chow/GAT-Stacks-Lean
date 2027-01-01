import Smoothability.ConnectedSum.Oriented

/-! Oriented geometric chart sums with the two original pinch maps kept on record. -/
noncomputable section
open Set Topology ContinuousMap DifferentialGeometry.Topology IndexTheory.Donaldson
open Smoothability.TopOrientation
open scoped Manifold ContDiff
namespace Smoothability.ChartConnectedSum
variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  (f : C(Model4, M)) (hf : IsOpenEmbedding f) (g : C(Model4, N)) (hg : IsOpenEmbedding g)

/-- The two pinch maps agree up to homotopy with the original punctured-piece inclusions
and push the fundamental orientation of the actual quotient to both specified classes. -/
def HasOrientedPinches (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg))
    (uM : integralSingularHomology 4 M) (uN : integralSingularHomology 4 N) : Prop :=
  ∃ (P : C(ChartConnectedSum f hf g hg, M)) (Q : C(ChartConnectedSum f hf g hg, N)),
    Homotopic (P.comp (left f hf g hg)) (ContinuousMap.subtypeVal _) ∧
    Homotopic (P.comp (right f hf g hg)) (ContinuousMap.const _ (f 0)) ∧
    Homotopic (Q.comp (left f hf g hg)) (ContinuousMap.const _ (g 0)) ∧
    Homotopic (Q.comp (right f hf g hg)) (ContinuousMap.subtypeVal _) ∧
    integralSingularHomologyMap 4 P u = uM ∧ integralSingularHomologyMap 4 Q u = uN

variable [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
  [ChartedSpace Model4 M] [ChartedSpace Model4 N]
  [SimplyConnectedSpace M] [SimplyConnectedSpace N]

omit [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N] in
/-- The integral form of this oriented geometric sum splits with the prescribed signs. -/
theorem HasOrientedPinches.isometry {u : integralSingularHomology 4 (ChartConnectedSum f hf g hg)}
    {uM : integralSingularHomology 4 M} {uN : integralSingularHomology 4 N}
    (h : HasOrientedPinches f hf g hg u uM uN) :
    Nonempty (@LinearMap.BilinForm.IsometryEquiv ℤ
      (IntegralH2 (ChartConnectedSum f hf g hg)) (IntegralH2 M × IntegralH2 N)
      _ _ _ _ Prod.instModule (intersectionForm u)
      (LinearMap.BilinForm.prod (intersectionForm uM) (intersectionForm uN))) := by
  obtain ⟨P, Q, hPl, hPr, hQl, hQr, hPu, hQu⟩ := h
  have hform (a b : IntegralH2 (ChartConnectedSum f hf g hg)) :
      intersectionForm u a b =
        intersectionForm uM (integralH2Equiv f hf g hg a).1 (integralH2Equiv f hf g hg b).1 +
        intersectionForm uN (integralH2Equiv f hf g hg a).2 (integralH2Equiv f hf g hg b).2 := by
    have h := intersectionForm_split f hf g hg u
      (integralH2Equiv f hf g hg a).1 (integralH2Equiv f hf g hg b).1
      (integralH2Equiv f hf g hg a).2 (integralH2Equiv f hf g hg b).2
    simp only [Prod.mk.eta, LinearEquiv.symm_apply_apply] at h
    rw [intersectionForm_pinchLeft f hf g hg P hPl hPr,
      intersectionForm_pinchRight f hf g hg Q hQl hQr, hPu, hQu] at h
    exact h
  let e := (integralH2Equiv f hf g hg).toAddEquiv.toIntLinearEquiv
    (modM := inferInstance) (modM₂ := Prod.instModule)
  let : Module ℤ (IntegralH2 M × IntegralH2 N) := Prod.instModule
  refine ⟨{ toLinearEquiv := e, map_app' := ?_ }⟩
  intro a b
  rw [LinearMap.BilinForm.prod_apply]
  exact (hform a b).symm

variable [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ N]

/-- Chart surgery on the two actual summands realizes both selected orientations. -/
theorem exists_smooth_chart_sum_with_pinches
    (uM : integralSingularHomology 4 M) (hM : IsFundamentalClass4 uM)
    (uN : integralSingularHomology 4 N) (hN : IsFundamentalClass4 uN) :
    ∃ (f : C(Model4, M)) (hf : IsOpenEmbedding f) (g : C(Model4, N)) (hg : IsOpenEmbedding g),
      IsManifold (𝓡 4) ∞ (ChartConnectedSum f hf g hg) ∧
      ∃ u : integralSingularHomology 4 (ChartConnectedSum f hf g hg),
        IsFundamentalClass4 u ∧ HasOrientedPinches f hf g hg u uM uN := by
  obtain ⟨v, hv⟩ := exists_norm_eq Model4 (show (0 : ℝ) ≤ 1 by norm_num)
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv
    norm_num at hv
  have hdim : Module.finrank ℝ Model4 = 4 := by simp [Model4]
  have hc := exists_integralLocalHomology_generator v
  rw [hdim] at hc
  obtain ⟨c, hc⟩ := hc
  have hnc : Function.Bijective (fun k : ℤ => k • (-c)) := by
    simpa only [Function.comp_def, zsmul_neg] using neg_bijective.comp hc
  obtain ⟨f, hf, _, hfs, q, hqs, hqf, hfclass⟩ :=
    exists_smooth_coordinates_with_localHomologyPullback hdim v (Classical.arbitrary M)
      c hc uM (hM _)
  obtain ⟨g, hg, _, hgs, r, hrs, hrg, hgclass⟩ :=
    exists_smooth_coordinates_with_localHomologyPullback hdim v (Classical.arbitrary N)
      (-c) hnc uN (hN _)
  have hs := isManifold f hf g hg hfs hgs q hqs hqf r hrs hrg
  refine ⟨f, hf, g, hg, hs, ?_⟩
  obtain ⟨P, hPl, hPr, hPf, hPv⟩ := exists_pinchLeft f hf g hg
  obtain ⟨Q, hQl, hQr, hQf, hQv⟩ := exists_pinchRight f hf g hg
  obtain ⟨u, hu, hPu, hQu⟩ := exists_fundamentalClass_map_pinches_of_compatible f hf g hg
    P hPf hPv Q hQf hQv ⟨v, hv0⟩ hv uM hM uN (by rw [hgclass, hfclass])
  exact ⟨u, hu, P, Q, hPl, hPr, hQl, hQr, hPu, hQu⟩

end Smoothability.ChartConnectedSum
