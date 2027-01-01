/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSignedHeatSliceConvergence
import RicciFlow.Bamler.MetricFlow.ConvergenceChartConjugateShift

/-! # Reading a spacetime heat limit on the prescribed physical slice maps -/
noncomputable section
open Set Filter TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open Bamler.MetricFlow.SmoothConvergence
open scoped ContDiff Manifold Topology
namespace RicciFlow.VolumeDichotomy
variable {M : Type*} [TopologicalSpace M]

/-- Evaluation at a fixed time transfers the full locally uniform convergence
to the actual row functions on a prescribed chart. Eventual continuity there
also gives continuity of the limiting slice. -/
theorem closedLine_comparison_slice_values (W : Opens M) {J : Set ℝ}
    (F : ℕ → ℝ × M → ℝ) (u : ℝ × M → ℝ) {t : ℝ} (ht : t ∈ J) (f : ℕ → W → ℝ)
    (he : ∀ᶠ i in atTop, ∀ x : W, f i x = F i (t,x.val))
    (hc : ∀ᶠ i in atTop, Continuous (f i))
    (h : TendstoLocallyUniformlyOn F u atTop (J ×ˢ (W : Set M))) :
    Continuous (fun x : W => u (t,x.val)) ∧
      TendstoLocallyUniformly f (fun x : W => u (t,x.val)) atTop := by
  have hh := tendstoLocallyUniformlyOn_univ.mp (h.comp (fun x : W => (t,x.val))
    (fun x _ => ⟨ht,x.property⟩) (continuous_const.prodMk continuous_subtype_val).continuousOn)
  have hf : TendstoLocallyUniformly f (fun x : W => u (t,x.val)) atTop := by
    intro V hV x
    obtain ⟨S,hS,hs⟩ := hh V hV x
    refine ⟨S,hS, ?_⟩
    filter_upwards [he, hs] with i h₁ h₂ y hy
    simpa only [Function.comp_apply, h₁] using h₂ y hy
  exact ⟨hf.continuous hc.frequently, hf⟩

variable {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]

/-- Spatial jets on the given physical maps retain exactly the spacetime
subsequence. The closed fields need only be jointly smooth on a tail. -/
theorem closedLine_comparison_slice_jets (W : Opens M) {J : Set ℝ} (hJ : IsOpen J)
    (F : ℕ → ℝ × M → ℝ) (u : ℝ × M → ℝ) {t : ℝ} (ht : t ∈ J) (f : ℕ → W → ℝ)
    (he : ∀ᶠ i in atTop, ∀ x : W, f i x = F i (t,x.val))
    (hf : ∀ᶠ i in atTop, ContMDiffOn (𝓘(ℝ).prod (𝓡 d)) 𝓘(ℝ) ∞ (F i) (J ×ˢ (W : Set M)))
    (hu : ContMDiffOn (𝓘(ℝ).prod (𝓡 d)) 𝓘(ℝ) ∞ u (J ×ˢ (W : Set M)))
    (hj : CInfLocConvergesOn (n := d) (J ×ˢ (W : Set M)) F u) (p : W) :
    MapCInfConvergenceOnCompacts (extChartAt (𝓡 d) p).target
      (fun i => scalarOnE (I := 𝓡 d) p (f i))
      (scalarOnE (I := 𝓡 d) p (fun x : W => u (t,x))) := by
  classical
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡 d)
  let D := J ×ˢ (W : Set M)
  let G (i : ℕ) := if ContMDiffOn (𝓘(ℝ).prod (𝓡 d)) 𝓘(ℝ) ∞ (F i) D then F i else 0
  have hg (i : ℕ) : ContMDiffOn (𝓘(ℝ).prod (𝓡 d)) 𝓘(ℝ) ∞ (G i) D := by
    dsimp only [G]
    split
    · assumption
    · exact contMDiffOn_const
  have heq : ∀ᶠ i in atTop, G i = F i := hf.mono fun _ hi => ite_eq_left hi
  have hG : CInfLocConvergesOn (n := d) D G u := CInfLocConvergesOn.congr_eventually
    (hJ.prod W.isOpen) hj (fun _ hz _ => ⟨D,hJ.prod W.isOpen,hz,
      heq.mono fun i hi _ _ => congrFun hi _⟩) (fun _ _ => rfl)
  have hc := hG.2
  have hs := closedLine_spatial_chart_of_joint_heat_limit W hJ G u hg hu (by
    have he : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    generalize Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = k at he ⊢
    subst k
    exact hc) ht p
  apply hs.congr_eventually (isOpen_extChartAt_target p) _ (fun _ _ => rfl)
  filter_upwards [he,heq] with i hi hi' z _
  change f i _ = G i (t,_)
  rw [hi,hi']

end RicciFlow.VolumeDichotomy
