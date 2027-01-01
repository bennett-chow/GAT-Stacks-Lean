import IndexTheory.Index.HermitianSectionNestedCutoff
import IndexTheory.Index.SpinorChartCoefficients4
import IndexTheory.Index.MetricComplexCotangent
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.Spin4.CommonDiracChartCutoffs4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionChartL2 ChartCoefficients4 MetricComplexCotangent
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) {κ : Type*} (Q : MetricCoframeCover g κ)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))

include ha hb in
omit [I.Boundaryless] [Fintype J] in
/-- At every point, actual geometry supplies a defining spin chart, an
independent metric coframe chart, the product cutoff chi=xi*rho_j, a larger
cutoff equal to one near its whole support, and its genuine compact Euclidean
support. Only xi and the outer eta have plateau assertions; chi is nonzero. -/
theorem exists_common_cutoffs (p : M) :
    ∃ (j : J) (ξ η : C^∞⟮I, M; ℝ⟯),
      ρ j p ≠ 0 ∧ (∀ᶠ x in 𝓝 p, ξ x = 1) ∧
      tsupport (ξ : M → ℝ) ⊆ (chartAt H (a j)).source ∧
      tsupport (ξ : M → ℝ) ⊆ C.baseSet (C.indexAt (b j)) ∧
      tsupport (ξ : M → ℝ) ⊆ Q.baseSet (Q.indexAt p) ∧
      (ξ * ρ j) p ≠ 0 ∧
      tsupport ((ξ * ρ j) : M → ℝ) ⊆ (chartAt H (a j)).source ∧
      tsupport ((ξ * ρ j) : M → ℝ) ⊆ C.baseSet (C.indexAt (b j)) ∧
      tsupport ((ξ * ρ j) : M → ℝ) ⊆ Q.baseSet (Q.indexAt p) ∧
      tsupport (η : M → ℝ) ⊆ (chartAt H (a j)).source ∧
      tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt (b j)) ∧
      tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt p) ∧
      (∀ᶠ x in 𝓝ˢ (tsupport ((ξ * ρ j) : M → ℝ)), η x = 1) ∧
      ∃ K : Set EuStd, IsCompact K ∧
        K ⊆ chartCoefficientDomain (C := C) (a j) (b j) ∧
        (fun x => toEuclidean (extChartAt I (a j) x)) ''
          tsupport ((ξ * ρ j) : M → ℝ) ⊆ K := by
  obtain ⟨j,hj⟩ := ρ.exists_pos_of_mem (mem_univ p)
  have hn : ρ j p ≠ 0 := ne_of_gt hj
  have hp : p ∈ tsupport (ρ j) := subset_closure hn
  let Ω := (chartAt H (a j)).source ∩ C.baseSet (C.indexAt (b j)) ∩ Q.baseSet (Q.indexAt p)
  have hΩ : IsOpen Ω := ((chartAt H (a j)).open_source.inter
    (C.isOpen_baseSet (C.indexAt (b j)))).inter (Q.isOpen_baseSet (Q.indexAt p))
  have hpΩ : p ∈ Ω := ⟨⟨ha j hp,hb j hp⟩,Q.mem_baseSet_at p⟩
  obtain ⟨xi,hxi,_,hxs,hxp,_⟩ := NestedChartCutoff.exists_smooth_cutoff_of_compact_subset
    I isCompact_singleton hΩ (singleton_subset_iff.mpr hpΩ)
  let ξ : C^∞⟮I, M; ℝ⟯ := ⟨xi,hxi⟩
  have hxpn : ∀ᶠ x in 𝓝 p, ξ x = 1 := by
    change ∀ᶠ x in 𝓝 p, xi x = 1
    simpa only [nhdsSet_singleton] using hxp
  have hx1 : ξ p = 1 := hxpn.self_of_nhds
  have hchi : tsupport ((ξ * ρ j) : M → ℝ) ⊆ Ω :=
    tsupport_mul_subset_left.trans hxs
  obtain ⟨eta,heta,_,hes,hep,_⟩ := NestedChartCutoff.exists_smooth_cutoff_of_compact_subset
    I (isClosed_tsupport ((ξ * ρ j) : M → ℝ)).isCompact hΩ hchi
  let η : C^∞⟮I, M; ℝ⟯ := ⟨eta,heta⟩
  have hca : tsupport ((ξ * ρ j) : M → ℝ) ⊆ (chartAt H (a j)).source := fun x hx => (hchi hx).1.1
  have hcb : tsupport ((ξ * ρ j) : M → ℝ) ⊆ C.baseSet (C.indexAt (b j)) := fun x hx => (hchi hx).1.2
  refine ⟨j,ξ,η,hn,hxpn,(fun x hx => (hxs hx).1.1),
    (fun x hx => (hxs hx).1.2),(fun x hx => (hxs hx).2),?_,hca,hcb,
    (fun x hx => (hchi hx).2),(fun x hx => (hes hx).1.1),
    (fun x hx => (hes hx).1.2),(fun x hx => (hes hx).2),hep,?_⟩
  · change ξ p * ρ j p ≠ 0
    simpa only [hx1,one_mul] using hn
  · let K := (fun x => toEuclidean (extChartAt I (a j) x)) '' tsupport ((ξ * ρ j) : M → ℝ)
    have hK : IsCompact K := by
      have hc := (image_extChartAt_compact_subset_target_of_subset (I := I)
        (isClosed_tsupport ((ξ * ρ j) : M → ℝ)).isCompact hca).1
      simpa only [K,Set.image_image,Function.comp_apply] using hc.image toEuclidean.continuous
    refine ⟨K,hK,?_,Subset.rfl⟩
    rintro y ⟨x,hx,rfl⟩
    have hxa : x ∈ (extChartAt I (a j)).source := by simpa only [extChartAt_source] using hca hx
    refine ⟨extChartAt I (a j) x,⟨(extChartAt I (a j)).map_source hxa,?_⟩,rfl⟩
    simpa only [Set.mem_preimage,(extChartAt I (a j)).left_inv hxa] using hcb hx

end IndexTheory.Index.Spin4.CommonDiracChartCutoffs4
#lint- only unusedArguments simpNF synTaut
