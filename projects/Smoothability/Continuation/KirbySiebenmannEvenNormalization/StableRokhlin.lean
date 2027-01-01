import Continuation.SmoothRokhlin.Atlas
import Smoothability.ConnectedSum.Invariants
import Smoothability.Realization.SphereProduct

/-! Detecting signature divisibility after a genuine topological connected-sum stabilization. -/
noncomputable section
open Topology DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff

namespace Smoothability.ChartConnectedSum
variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
  [ChartedSpace Model4 M] [ChartedSpace Model4 N] [SimplyConnectedSpace M] [SimplyConnectedSpace N]

/-- A smoothing of the actual connected sum with an even signature-zero summand forces
sixteen-divisibility on the original left summand for either integral fundamental orientation. -/
theorem sixteen_dvd_signature_left_of_smoothable_sum
    (f : C(Model4, M)) (hf : IsOpenEmbedding f) (g : C(Model4, N)) (hg : IsOpenEmbedding g)
    (hs : Smoothable (𝓡 4) (ChartConnectedSum f hf g hg))
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (huEven : ∀ a : IntegralH2 M, Even (intersectionForm u a a))
    (v : integralSingularHomology 4 N) (hv : IsFundamentalClass4 v)
    (hvEven : ∀ a : IntegralH2 N, Even (intersectionForm v a a))
    (hvZero : intersectionSignature v hv = 0) : (16 : ℤ) ∣ intersectionSignature u hu := by
  obtain ⟨w, hw⟩ := exists_fundamentalClass f hf g hg
  obtain ⟨u', v', hu', hv', hsig, hpar⟩ := exists_intersection_invariants f hf g hg w hw
  have hEven := hpar.mpr ⟨(Smoothability.intersectionForm_even_iff u u' hu hu').mpr huEven,
    (Smoothability.intersectionForm_even_iff v v' hv hv').mpr hvEven⟩
  have hdiv := sixteen_dvd_intersectionSignature_of_smoothable_of_even hs w hw hEven
  have hzero : intersectionSignature v' hv' = 0 := by
    have h := abs_intersectionSignature_eq v v' hv hv'
    rwa [hvZero, abs_zero, abs_eq_zero] at h
  rw [hsig, hzero, add_zero] at hdiv
  rcases fundamentalClass4_eq_or_eq_neg u u' hu hu' with h | h
  · subst u'
    exact hdiv
  · subst u'
    rw [intersectionSignature_neg u hu] at hdiv
    exact dvd_neg.mp hdiv

/-- The previous theorem on a literal S²×S² stabilization takes its evenness and
signature zero from the original product's singular cup form. -/
theorem sixteen_dvd_signature_of_smoothable_sphereProduct_sum
    (f : C(Model4, M)) (hf : IsOpenEmbedding f)
    (g : C(Model4, Realization.SphereProduct)) (hg : IsOpenEmbedding g)
    (hs : Smoothable (𝓡 4) (ChartConnectedSum f hf g hg))
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (he : ∀ a : IntegralH2 M, Even (intersectionForm u a a)) :
    (16 : ℤ) ∣ intersectionSignature u hu := by
  obtain ⟨v, hv⟩ := exists_fundamentalClass4 Realization.SphereProduct
  exact sixteen_dvd_signature_left_of_smoothable_sum f hf g hg hs u hu he v hv
    (Realization.sphereProduct_intersectionForm_even v hv)
    (Realization.sphereProduct_intersectionSignature v hv)

end Smoothability.ChartConnectedSum
