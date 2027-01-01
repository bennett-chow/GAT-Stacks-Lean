/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarScaleCount
import RicciFlow.Analysis.Heat.Evolving.KernelConnected

/-! # An actual selfsimilar scale with a uniform positive lower bound

The finite bad-scale count gives the radius adjustment used in the proof of
`Prop_eps_regularity_np2`, arXiv:2009.03243v2. The original Nash bound is the
only quantitative input; the scale and selfsimilarity are conclusions.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Some actual selfsimilar radius lies between the explicit uniform positive
fraction of the original radius and that original radius. No good-scale witness,
entropy-drop estimate, connectedness or counting bound is assumed. -/
theorem exists_selfsimilar_scale_in_uniform_interval
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T ε r Y σ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (ha : a ≤ T - r ^ 2) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (p : M)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p) :
    ∃ ρ : ℝ, ρ ∈ Icc (σ ^ selfsimilarBadScaleBound (Module.finrank ℝ E) Y ε σ * r) r ∧
      IsAlmostSelfsimilar S K T ε ρ p := by
  classical
  let : PreconnectedSpace M := hK.preconnectedSpace
    ((ha.trans_lt (sub_lt_self _ (sq_pos_of_pos hr))).trans_le hTb)
  let : ConnectedSpace M := ⟨⟨p⟩⟩
  let B := selfsimilarBadScaleBound (Module.finrank ℝ E) Y ε σ
  have hj : ∃ j : ℕ, j ≤ B ∧ IsAlmostSelfsimilar S K T ε (σ ^ j * r) p := by
    by_contra! hbad
    have hh := card_not_selfsimilar_geometric_scales_le S hS hK hg hTb hflow hcarrier
      ha hε hr hσ p hanchor (B + 1)
    have hfilter : (Finset.range (B + 1)).filter
        (fun j => ¬ IsAlmostSelfsimilar S K T ε (σ ^ j * r) p) = Finset.range (B + 1) :=
      Finset.filter_eq_self.mpr (fun j hj => hbad j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    rw [hfilter, Finset.card_range] at hh
    change B + 1 ≤ B at hh
    omega
  obtain ⟨j, hj, hss⟩ := hj
  refine ⟨σ ^ j * r, ⟨?_, ?_⟩, hss⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hσ.1.le hσ.2.le hj) hr.le
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (pow_le_one₀ hσ.1.le hσ.2.le (n := j)) hr.le

end RicciFlow.Bamler.Structure
