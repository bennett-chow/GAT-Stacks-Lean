import IndexTheory.Geometry.CollarNeckWeightSmooth
import IndexTheory.Geometry.NeckCutoffSupport

/-! # Smooth supported complements of the fixed product-neck cutoff -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open scoped Topology Manifold ContDiff
namespace IndexTheory.Collar
variable {Y M : Type*} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [CompactSpace Y]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [T2Space M]
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞)

/-- The indicator complement of a fixed neck cutoff is globally smooth when its
support window lies strictly inside the actual product neck. -/
theorem contMDiff_indicator_complement_neckChi {K : Set M} (hK : IsClosed K)
    {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (hside : ∀ y t, t ∈ Ioo (-ε) ε → (c (y,t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    {s : ℝ} (hs : 0 < s) (hsε : s / 2 < ε) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (K.indicator (fun z => 1-neckWeight c (neckChi s) z)) := by
  apply contMDiff_indicator_one_sub_neckWeight c hK hε hsrc hside hfr (contDiff_neckChi s)
    (neckChi_eventually_eq_one hs (by constructor <;> linarith))
    (R := s) (η := s/2)
  · intro u hu
    exact neckChi_eq_zero_of_ge hs (by linarith)
  · intro u hu
    exact neckChi_eq_zero_of_le hs (by linarith)
  · intro p hp
    exact hsrc ⟨mem_univ _,by linarith [hp.2.1],by linarith [hp.2.2]⟩

end IndexTheory.Collar
