import Continuation.KirbySiebenmannSmoothReduction.Filling
import Continuation.KirbySiebenmannGlobalBundle.Transitions

/-! The actual smooth tangent cocycle on any admissible diagonal total neighborhood. -/
noncomputable section
open Bundle Manifold Set Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Smoothability
open IndexTheory.Donaldson
local notation "I₄" => 𝓘(ℝ, Model4)
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]
  [IsManifold I₄ ∞ M]

/-- Transporting the preferred tangent charts across one bundle isomorphism gives
filling charts on an independently chosen neighborhood. Their whole-fiber transitions
are exactly the native tangent-bundle linear coordinate changes. -/
theorem exists_smooth_diagonal_linear_atlas (N : Opens (M × M))
    (hN : IsDiagonalBundleNeighborhoodOn N ⊤) :
    ∃ a : M → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M)),
      (∀ p, (a p).baseSet = (diagonalTangentChart I₄ p).baseSet) ∧
      (∀ p, (a p).FillsOverBase N) ∧ ∀ p q x : M,
        x ∈ (a p).baseSet → x ∈ (a q).baseSet → ∀ v : Model4,
          (a q).chart ((a p).chart.symm (x, v)) = (x,
            (trivializationAt Model4 (TangentSpace I₄) p).coordChangeL ℝ
              (trivializationAt Model4 (TangentSpace I₄) q) x v) := by
  classical
  let D := diagonalNeighborhood I₄ M
  let A := diagonalTangentChart (M := M) I₄
  obtain ⟨H, hp, _, hs⟩ := exists_diagonal_bundle_neighborhood_isomorphism D N
    smooth_diagonal_neighborhood_is_full hN
  have hzero (y : M) (hy : (y, y) ∈ D) : (H ⟨(y, y), hy⟩).val = (y, y) := by
    obtain ⟨c, hc, _, hfill⟩ := hN.2 y trivial
    have he : c.chart.source = (N : Set (M × M)) ∩ Prod.fst ⁻¹' (c.baseSet : Set M) := hfill
    have hm : (y, y) ∈ (N : Set (M × M)) ∩ Prod.fst ⁻¹' (c.baseSet : Set M) :=
      he ▸ c.section_mem_source y hc
    exact congrArg Subtype.val (hs y hy hm.1)
  choose a ha hfill heval using fun p : M => exists_transport_full_neighborhood_chart
    (topologicalDiagonalSection (M := M)) topologicalDiagonalProjection D N H hp hzero
    (A p) (diagonalTangentChart_fills_neighborhood I₄ p)
  refine ⟨a, ha, hfill, fun p q x hxp hxq v => ?_⟩
  have hx₁ : x ∈ (A p).baseSet := ha p ▸ hxp
  have hx₂ : x ∈ (A q).baseSet := ha q ▸ hxq
  let w := (trivializationAt Model4 (TangentSpace I₄) p).coordChangeL ℝ
    (trivializationAt Model4 (TangentSpace I₄) q) x v
  have hmain : (A q).chart ((A p).chart.symm (x, v)) = (x, w) :=
    diagonalTangentChart_transition I₄ p q x ⟨hx₁, hx₂⟩ v
  have hdom : (A p).chart.symm (x, v) ∈ (A q).chart.source :=
    diagonalTangentChart_symm_mem_source I₄ p q x ⟨hx₁, hx₂⟩ v
  have hback : (A q).chart.symm (x, w) = (A p).chart.symm (x, v) :=
    (congrArg (A q).chart.symm hmain).symm.trans ((A q).chart.left_inv hdom)
  obtain ⟨z, hza, hz⟩ := heval p ⟨x, hx₁⟩ v
  obtain ⟨u, hua, hu⟩ := heval q ⟨x, hx₂⟩ w
  have he : z = u := Subtype.ext (hza.trans (hback.symm.trans hua.symm))
  have hnew : (a p).chart.symm (x, v) = (a q).chart.symm (x, w) :=
    hz.trans ((congrArg (fun s : D => (H s).val) he).trans hu.symm)
  have ht : (x, w) ∈ (a q).chart.target := (a q).target_eq.symm ▸ ⟨hxq, trivial⟩
  exact (congrArg (a q).chart hnew).trans ((a q).chart.right_inv ht)

end Smoothability
