/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors (Codex-assisted)
-/
import DifferentialGeometry.Topology.PiecewiseLinear.Moise352Producer

/-!
# Three-manifold charts

A quantitative extension lemma for changing coordinates on an open overlap,
its PL application, and the finite triangulation used to obtain a smooth atlas.

Check with Lean 4.35.0-rc3 at DifferentialGeometry
10ddf1ae376ca4679fbeca5631e37de9f1a32342 using lake lean ThreeManifoldCharts.lean
-/

open Set
open DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.Manifold (AtlasOn)
open scoped Manifold ContDiff

namespace RicciFlow.Topology.ThreeManifoldCharts

universe u

-- BEGIN READER controlled_extension
/-- A homeomorphism of an open region moving each point by at most half its distance
to every exterior point extends by the identity. Both directions have quantitative
control relative to every fixed exterior point. -/
theorem controlled_extension {X : Type*} [MetricSpace X] {O : Set X}
    (f : OpenPartialHomeomorph X X) (hs : f.source = O) (ht : f.target = O)
    (h : ∀ x ∈ O, ∀ p ∉ O, 2 * dist (f x) x ≤ dist x p) :
    ∃ F : X ≃ₜ X, EqOn F f O ∧ EqOn F id Oᶜ ∧
      ∀ p ∉ O, ∀ x, dist (F x) p ≤ 3 / 2 * dist x p ∧
        dist (F.symm x) p ≤ 2 * dist x p := by
  classical
  let g := O.piecewise f id
  let k := O.piecewise f.symm id
  have inside : ∀ x ∈ O, f x ∈ O := fun x hx => ht ▸ f.map_source (hs.symm ▸ hx)
  have back : ∀ y ∈ O, f.symm y ∈ O := fun y hy => hs ▸ f.map_target (ht.symm ▸ hy)
  have left : Function.LeftInverse k g := by
    intro x
    by_cases hx : x ∈ O
    · simp only [g, k, piecewise_eq_of_mem O _ _ hx, piecewise_eq_of_mem O _ _ (inside x hx)]
      exact f.left_inv (hs.symm ▸ hx)
    · simp [g, k, hx]
  have right : Function.RightInverse k g := by
    intro y
    by_cases hy : y ∈ O
    · simp only [g, k, piecewise_eq_of_mem O _ _ hy, piecewise_eq_of_mem O _ _ (back y hy)]
      exact f.right_inv (ht.symm ▸ hy)
    · simp [g, k, hy]
  have bounds (p : X) (hp : p ∉ O) (x : X) :
      dist (g x) p ≤ 3 / 2 * dist x p ∧ dist (k x) p ≤ 2 * dist x p := by
    by_cases hx : x ∈ O
    · rw [show g x = f x by simp [g, hx], show k x = f.symm x by simp [k, hx]]
      have hi := h _ (back x hx) p hp
      rw [f.right_inv (ht.symm ▸ hx), dist_comm x (f.symm x)] at hi
      exact ⟨by linarith [h x hx p hp, dist_triangle (f x) x p],
        by linarith [dist_triangle (f.symm x) x p]⟩
    · simp only [g, k, piecewise_eq_of_notMem O _ _ hx, id_eq]
      constructor <;> linarith [dist_nonneg (x := x) (y := p)]
  have cont (e : OpenPartialHomeomorph X X) (he : e.source = O)
      (b : ∀ p ∉ O, ∀ x, dist (O.piecewise e id x) p ≤ 2 * dist x p) :
      Continuous (O.piecewise e id) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : p ∈ O
    · have hop : IsOpen O := he ▸ e.open_source
      apply (e.continuousAt (he.symm ▸ hp)).congr
      filter_upwards [hop.mem_nhds hp] with x hx using (piecewise_eq_of_mem O _ _ hx).symm
    · refine Metric.continuousAt_iff.mpr fun ε hε => ⟨ε / 2, by positivity, fun {x} hx => ?_⟩
      rw [piecewise_eq_of_notMem O _ _ hp, id_eq]
      linarith [b p hp x]
  have cg : Continuous g := cont f hs fun p hp x => by
    change dist (g x) p ≤ _
    linarith [(bounds p hp x).1, dist_nonneg (x := x) (y := p)]
  have ck : Continuous k := cont f.symm ht fun p hp x => (bounds p hp x).2
  exact ⟨⟨⟨g, k, left, right⟩, cg, ck⟩, fun _ hx => piecewise_eq_of_mem O _ _ hx,
    fun _ hx => piecewise_eq_of_notMem O _ _ hx, bounds⟩
-- END READER controlled_extension

-- BEGIN READER pl_overlap
/-- Change coordinates on just the overlap of two partial PL atlases in dimension three.
The correction is PL from the first atlas to the second and fixes the entire complement. -/
theorem pl_overlap {X : Type u} [MetricSpace X] [SecondCountableTopology X]
    {O : Set X} (hO : IsOpen O) (A B : AtlasOn (plGroupoid 3) O) :
    ∃ F : X ≃ₜ X, EqOn F id Oᶜ ∧
      (∀ p ∉ O, ∀ x, dist (F x) p ≤ 3 / 2 * dist x p ∧
        dist (F.symm x) p ≤ 2 * dist x p) ∧
      ∀ a ∈ A.charts, ∀ b ∈ B.charts,
        a.symm ≫ₕ F.toOpenPartialHomeomorph ≫ₕ b ∈ plGroupoid 3 := by
  classical
  let ε := fun x => if Oᶜ.Nonempty then Metric.infDist x Oᶜ / 2 else (1 : ℝ)
  have hc : Continuous ε := by
    by_cases hn : Oᶜ.Nonempty
    · simpa [ε, hn] using (Metric.continuous_infDist_pt (s := Oᶜ)).div_const 2
    · simp [ε, hn, continuous_const]
  have hp (x : X) (hx : x ∈ O) : 0 < ε x := by
    by_cases hn : Oᶜ.Nonempty
    · have hd := (hO.isClosed_compl.notMem_iff_infDist_pos hn).mp (notMem_compl_iff.mpr hx)
      simpa [ε, hn] using half_pos hd
    · simp [ε, hn]
  obtain ⟨f, hs, ht, hd, hpl⟩ := plApproximation_three A B
    (OpenPartialHomeomorph.ofSet O hO) rfl rfl ε hc.continuousOn hp
  have h (x : X) (hx : x ∈ O) (p : X) (hp' : p ∉ O) : 2 * dist (f x) x ≤ dist x p := by
    have hh : dist (f x) x < ε x := hd x hx
    have hn : Oᶜ.Nonempty := ⟨p, hp'⟩
    simp only [ε, ite_eq_left hn] at hh
    have hi : Metric.infDist x Oᶜ ≤ dist x p := Metric.infDist_le_dist_of_mem hp'
    linarith
  obtain ⟨F, hFo, hFc, bounds⟩ := controlled_extension f hs ht h
  refine ⟨F, hFc, bounds, ?_⟩
  intro a ha b hb
  refine (plGroupoid 3).mem_of_eqOnSource (hpl a ha b hb) ?_
  have mem (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ a.target) : a.symm y ∈ O :=
    A.source_subset a ha (a.map_target hy)
  constructor
  · ext y
    change (y ∈ a.target ∧ a.symm y ∈ univ ∧ F (a.symm y) ∈ b.source) ↔
      (y ∈ a.target ∧ a.symm y ∈ f.source ∧ f (a.symm y) ∈ b.source)
    rw [hs]
    by_cases hy : y ∈ a.target
    · simp [hy, mem y hy, hFo (mem y hy)]
    · simp [hy]
  · intro y hy
    exact congrArg b (hFo (mem y hy.1))
-- END READER pl_overlap

-- BEGIN READER finite_triangulation
/-- A finite combinatorial triangulation of a nonempty closed topological three-manifold.
The initial chart family need only have continuous transitions. -/
theorem finite_triangulation (X : Type u) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [Nonempty X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] :
    ∃ (d : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))),
      Finite K.faces ∧ IsCombinatorialManifold 3 K ∧ Nonempty (K.space ≃ₜ X) := by
  have sc : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (H := EuclideanSpace ℝ (Fin 3)) (M := X)
  obtain ⟨C, hC⟩ := exists_chartedSpace_hasGroupoid_plGroupoid_of_plApproximation
    (X := X) plApproximation_three
  let _ := C
  obtain ⟨T, hT⟩ := plManifoldTriangulation 3 C hC
  exact ⟨T.ambientDim, T.complex, T.finite_faces, hT,
    ⟨T.toPieceIn.homeomorph.trans (Homeomorph.Set.univ X)⟩⟩
-- END READER finite_triangulation

-- BEGIN READER smooth_of_triangulation
/-- Transfer the smooth model of a finite combinatorial three-manifold along the
given topological identification. No charts on X are required. -/
theorem smooth_of_triangulation {X : Type u} [TopologicalSpace X]
    {d : ℕ} (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d)))
    [Finite K.faces] (hK : IsCombinatorialManifold 3 K) (e : K.space ≃ₜ X) :
    ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X, letI := C; IsManifold (𝓡 3) ∞ X := by
  obtain ⟨N, t, c, s, b, ⟨h⟩⟩ := exists_boundarylessManifold_of_isCombinatorialManifold_three K hK
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N :=
    DifferentialGeometry.Manifold.interiorChartedSpace (𝓡∂ 3) ∞ (M := N)
  have sm : IsManifold (𝓡 3) ∞ N :=
    DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 3) ∞ (M := N)
  let g := e.symm.trans h
  exact ⟨DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace g,
    DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback (I := 𝓡 3) (n := ∞) g⟩
-- END READER smooth_of_triangulation

end RicciFlow.Topology.ThreeManifoldCharts
