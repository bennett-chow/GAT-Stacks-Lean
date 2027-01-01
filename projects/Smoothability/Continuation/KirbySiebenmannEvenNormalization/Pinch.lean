import Smoothability.ConnectedSum.Intersection
import Smoothability.Topology.FourManifoldTopEvaluation
import Smoothability.Topology.ModTwoNaturality

/-! Mod-two top cohomology under the two geometric collapses of the original TOP connected sum. -/
noncomputable section
open Set Topology ContinuousMap DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

/-- A continuous map that carries the given fundamental class to a fundamental class
preserves evaluation on mod-two top cohomology. -/
theorem modTwoTopEvaluationEquiv_pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    [ChartedSpace Model4 X] [ChartedSpace Model4 Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X, Y)) (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)
    (hf : IsFundamentalClass4 (integralSingularHomologyMap 4 f u))
    (a : singularModuleCohomology (ZMod 2) 4 Y) :
    modTwoTopEvaluationEquiv X u hu (singularModuleCohomologyMap (ZMod 2) 4 f a) =
      modTwoTopEvaluationEquiv Y (integralSingularHomologyMap 4 f u) hf a := by
  rw [modTwoTopEvaluationEquiv_singularEvaluation, modTwoTopEvaluationEquiv_singularEvaluation,
    singularModuleEvaluation_natural, integralHomologyModTwoMap_naturality]

namespace ChartConnectedSum
variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
  [ChartedSpace Model4 M] [ChartedSpace Model4 N]
  [SimplyConnectedSpace M] [SimplyConnectedSpace N]
  (f : C(Model4, M)) (hf : IsOpenEmbedding f) (g : C(Model4, N)) (hg : IsOpenEmbedding g)

/-- The actual left and right pinch maps of a closed TOP four-dimensional connected sum
induce bijections on H⁴ over F₂. A sum of their pullbacks evaluates as the sum of the two
original characteristic numbers on the induced integral fundamental classes. -/
theorem exists_pinches_top_modTwo_evaluation
    (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg)) (hu : IsFundamentalClass4 u) :
    ∃ (P : C(ChartConnectedSum f hf g hg, M)) (Q : C(ChartConnectedSum f hf g hg, N)),
      Homotopic (P.comp (left f hf g hg)) (ContinuousMap.subtypeVal _) ∧
      Homotopic (P.comp (right f hf g hg)) (ContinuousMap.const _ (f 0)) ∧
      Homotopic (Q.comp (left f hf g hg)) (ContinuousMap.const _ (g 0)) ∧
      Homotopic (Q.comp (right f hf g hg)) (ContinuousMap.subtypeVal _) ∧
      ∃ (hP : IsFundamentalClass4 (integralSingularHomologyMap 4 P u))
        (hQ : IsFundamentalClass4 (integralSingularHomologyMap 4 Q u)),
        Function.Bijective (singularModuleCohomologyMap (ZMod 2) 4 P) ∧
        Function.Bijective (singularModuleCohomologyMap (ZMod 2) 4 Q) ∧
        ∀ (a : singularModuleCohomology (ZMod 2) 4 M) (b : singularModuleCohomology (ZMod 2) 4 N),
          modTwoTopEvaluationEquiv (ChartConnectedSum f hf g hg) u hu
            (singularModuleCohomologyMap (ZMod 2) 4 P a +
              singularModuleCohomologyMap (ZMod 2) 4 Q b) =
            modTwoTopEvaluationEquiv M (integralSingularHomologyMap 4 P u) hP a +
              modTwoTopEvaluationEquiv N (integralSingularHomologyMap 4 Q u) hQ b := by
  obtain ⟨P, hPl, hPr, hPf, hPu⟩ := exists_pinchLeft f hf g hg
  obtain ⟨Q, hQl, hQr, hQf, hQu⟩ := exists_pinchRight f hf g hg
  let hP := isFundamentalClass4_map_pinchLeft f hf g hg P hPf hPu u hu
  let hQ := isFundamentalClass4_map_pinchRight f hf g hg Q hQf hQu u hu
  let e := modTwoTopEvaluationEquiv (ChartConnectedSum f hf g hg) u hu
  let eP := modTwoTopEvaluationEquiv M (integralSingularHomologyMap 4 P u) hP
  let eQ := modTwoTopEvaluationEquiv N (integralSingularHomologyMap 4 Q u) hQ
  have hPm (a) : singularModuleCohomologyMap (ZMod 2) 4 P a = e.symm (eP a) :=
    e.injective ((modTwoTopEvaluationEquiv_pullback P u hu hP a).trans (e.apply_symm_apply _).symm)
  have hQm (b) : singularModuleCohomologyMap (ZMod 2) 4 Q b = e.symm (eQ b) :=
    e.injective ((modTwoTopEvaluationEquiv_pullback Q u hu hQ b).trans (e.apply_symm_apply _).symm)
  refine ⟨P, Q, hPl, hPr, hQl, hQr, hP, hQ, ?_, ?_, ?_⟩
  · rw [show ⇑(singularModuleCohomologyMap (ZMod 2) 4 P) = e.symm ∘ eP from funext hPm]
    exact e.symm.bijective.comp eP.bijective
  · rw [show ⇑(singularModuleCohomologyMap (ZMod 2) 4 Q) = e.symm ∘ eQ from funext hQm]
    exact e.symm.bijective.comp eQ.bijective
  · intro a b
    rw [map_add, modTwoTopEvaluationEquiv_pullback P u hu hP,
      modTwoTopEvaluationEquiv_pullback Q u hu hQ]

end ChartConnectedSum
end Smoothability
