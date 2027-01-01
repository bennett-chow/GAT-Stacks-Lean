/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSignedHeatSliceConvergence
import RicciFlow.Bamler.MetricFlow.ConvergenceChart

/-! # Spatial jets of a native spacetime density on an open chart domain -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.CheegerGromovCompactness
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- A convergent sequence in Bamler's spacetime charts gives all spatial
jets in the ordinary chart of the chosen open submanifold at each interior
time. Smoothness of the original functions is needed only on a tail. -/
theorem closedRegular_density_slice_jets {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (W : Opens M) {J : Set ℝ} (hJ : IsOpen J)
    (f : ℕ → ℝ × M → ℝ) (u : ℝ × M → ℝ)
    (hc : CInfLocConvergesOn (n := d) {z : ℝ × M | z.1 ∈ J} f u)
    (hf : ∀ᶠ i in atTop, ContMDiffOn (𝓘(ℝ).prod (𝓡 d)) 𝓘(ℝ) ∞ (f i)
      {z : ℝ × M | z.1 ∈ J})
    (hu : ContMDiffOn (𝓘(ℝ).prod (𝓡 d)) 𝓘(ℝ) ∞ u {z : ℝ × M | z.1 ∈ J})
    {t : ℝ} (ht : t ∈ J) (x : W) :
    MapCInfConvergenceOnCompacts (extChartAt (𝓡 d) x).target
      (fun i => scalarOnE (I := 𝓡 d) x (fun y : W => f i (t, y.val)))
      (scalarOnE (I := 𝓡 d) x (fun y : W => u (t, y.val))) := by
  classical
  let D := J ×ˢ (W : Set M)
  let G (i : ℕ) := if ContMDiffOn (𝓘(ℝ).prod (𝓡 d)) 𝓘(ℝ) ∞ (f i) D then f i else u
  have hsub : D ⊆ {z : ℝ × M | z.1 ∈ J} := fun _ h => h.1
  have hs (i : ℕ) : ContMDiffOn (𝓘(ℝ).prod (𝓡 d)) 𝓘(ℝ) ∞ (G i) D := by
    dsimp only [G]
    split
    · assumption
    · exact hu.mono hsub
  have hsame : ∀ᶠ i in atTop, G i = f i :=
    hf.mono fun _ hi => ite_eq_left (hi.mono hsub)
  have hfull (c : OpenPartialHomeomorph (ℝ × M) (ℝ × EuclideanSpace ℝ (Fin d)))
      (hcs : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) (𝓘(ℝ).prod (𝓡 d))
        ∞ c.symm c.target) :
      MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' D)
        (fun i z => G i (c.symm z)) (fun z => u (c.symm z)) := by
    have H : MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' D)
        (fun i z => f i (c.symm z)) (fun z => u (c.symm z)) :=
      fun A hA hAD => hc.2 c hcs A hA (fun z hz => ⟨(hAD hz).1, hsub (hAD hz).2⟩)
    exact H.congr_eventually (c.isOpen_inter_preimage_symm (hJ.prod W.isOpen))
      (hsame.mono fun _ he z _ => congrFun he (c.symm z)) (fun _ _ => rfl)
  let Jets (n : ℕ) := ∀ c : OpenPartialHomeomorph (ℝ × M) (ℝ × EuclideanSpace ℝ (Fin n)),
    ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (𝓘(ℝ).prod (𝓡 d)) ∞ c.symm c.target →
      MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' D)
        (fun i z => G i (c.symm z)) (fun z => u (c.symm z))
  have dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hj : Jets (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
    (congrArg Jets dim).mpr hfull
  have H := closedLine_spatial_chart_of_joint_heat_limit W hJ G u hs (hu.mono hsub) hj ht x
  exact H.congr_eventually (isOpen_extChartAt_target x)
    (hsame.mono fun i he z _ => by rw [he]) (fun _ _ => rfl)

end RicciFlow.VolumeDichotomy
