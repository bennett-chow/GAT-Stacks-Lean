import Continuation.KirbySiebenmannEvenNormalization.Pinch
import Continuation.KirbySiebenmannEvenNormalization.StableRokhlin

/-! Tests on the original collapse maps and on an actual sphere-product stabilization. -/
noncomputable section
open Set Topology Smoothability Smoothability.ChartConnectedSum
open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff
variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
  [ChartedSpace Model4 M] [ChartedSpace Model4 N] [SimplyConnectedSpace M] [SimplyConnectedSpace N]

-- The left and right geometric pinch maps induce the same normalized class on the original sum.
example (f : C(Model4, M)) (hf : IsOpenEmbedding f) (g : C(Model4, N)) (hg : IsOpenEmbedding g)
    (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg)) (hu : IsFundamentalClass4 u) :
    ∃ (P : C(ChartConnectedSum f hf g hg, M)) (Q : C(ChartConnectedSum f hf g hg, N)),
      ∃ (hP : IsFundamentalClass4 (integralSingularHomologyMap 4 P u))
        (hQ : IsFundamentalClass4 (integralSingularHomologyMap 4 Q u)),
        singularModuleCohomologyMap (ZMod 2) 4 P
          (modTwoTopClass M (integralSingularHomologyMap 4 P u) hP) =
        singularModuleCohomologyMap (ZMod 2) 4 Q
          (modTwoTopClass N (integralSingularHomologyMap 4 Q u) hQ) := by
  obtain ⟨P, Q, _, _, _, _, hP, hQ, _, _, _⟩ := exists_pinches_top_modTwo_evaluation f hf g hg u hu
  refine ⟨P, Q, hP, hQ, (modTwoTopEvaluationEquiv _ u hu).injective ?_⟩
  rw [modTwoTopEvaluationEquiv_pullback P u hu hP, modTwoTopEvaluationEquiv_pullback Q u hu hQ]
  simp only [modTwoTopClass, LinearEquiv.apply_symm_apply]

-- Both signs of signature eight obstruct a smoothing of this actual connected sum.
example (f : C(Model4, M)) (hf : IsOpenEmbedding f)
    (g : C(Model4, Realization.SphereProduct)) (hg : IsOpenEmbedding g)
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (he : ∀ a : IntegralH2 M, Even (intersectionForm u a a))
    (hσ : intersectionSignature u hu = 8 ∨ intersectionSignature u hu = -8) :
    ¬Smoothable (𝓡 4) (ChartConnectedSum f hf g hg) := by
  intro hs
  have h := sixteen_dvd_signature_of_smoothable_sphereProduct_sum f hf g hg hs u hu he
  omega
