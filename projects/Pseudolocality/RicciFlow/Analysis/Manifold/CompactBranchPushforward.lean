/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.FiniteBranchPresentation
import RicciFlow.Topology.LocalHomeomorph.CompactFibers
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Algebra.Support

/-! # Smooth pushforward of a compactly supported weight by a local diffeomorphism -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Manifold
variable {E H M E' H' X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace X] [ChartedSpace H' X] [T2Space X]

/-- A smooth weight whose nearby nonzero fiber contributions lie in one compact
set has a smooth actual fiber sum near the target point, provided the original
map is locally invertible on that compact set. The inverse branches are
constructed from compactness; they are not supplied as hypotheses. -/
theorem contMDiffAt_fiber_sum_of_local_compact_support
    (F : X → M) (hF : Continuous F) (f : X → ℝ)
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (y : M)
    {K : Set X} (hK : IsCompact K) {V₀ : Set M} (hV₀ : V₀ ∈ nhds y)
    (hsupport : ∀ x, f x ≠ 0 → F x ∈ V₀ → x ∈ K)
    (hloc : IsLocalDiffeomorphOn J I ∞ F K) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun z => ∑' x : F ⁻¹' {z}, f x) y := by
  classical
  have hfin := RicciFlow.Topology.finite_compact_fiber hF hK hloc.isLocalHomeomorphOn y
  let ι := K ∩ F ⁻¹' {y}
  let : Fintype ι := hfin.fintype
  obtain ⟨φ, _, _, hnear⟩ := exists_finite_branch_presentation F hF f y hK hV₀ hsupport hloc
  have hsmooth (i : ι) : ContMDiffAt I 𝓘(ℝ) ∞ (fun z => f ((φ i).invFun z)) y := by
    have hy := (Filter.Eventually.self_of_nhds hnear).1 i
    exact hf.contMDiffAt.comp y (((φ i).contMDiffOn_invFun y hy).contMDiffAt
      ((φ i).open_target.mem_nhds hy))
  apply (contMDiffAt_finsetSum (t := Finset.univ) (fun i _ => hsmooth i)).congr_of_eventuallyEq
  filter_upwards [hnear] with z hz
  simpa only [tsum_fintype] using hz.2

/-- A smooth compactly supported weight has a smooth fiber sum under a map
locally invertible near its support, without a global covering assumption. -/
theorem contMDiff_fiber_sum_of_compact_support
    (F : X → M) (hF : Continuous F) (f : X → ℝ)
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hcompact : HasCompactSupport f)
    (hloc : IsLocalDiffeomorphOn J I ∞ F (tsupport f)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y => ∑' x : F ⁻¹' {y}, f x) := by
  intro y
  exact contMDiffAt_fiber_sum_of_local_compact_support F hF f hf y hcompact
    (V₀ := univ) Filter.univ_mem (fun _ hx _ => subset_closure hx) hloc

end RicciFlow.Analysis.Manifold
