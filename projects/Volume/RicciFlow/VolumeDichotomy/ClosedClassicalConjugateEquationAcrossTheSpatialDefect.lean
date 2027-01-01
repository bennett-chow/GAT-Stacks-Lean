/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPersistentConjugateSliceDensities

/-! # The full pointwise conjugate equation for the smooth slice-density representative -/
noncomputable section
open Set Filter Metric MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open scoped Topology ENNReal ContDiff
namespace RicciFlow.VolumeDichotomy
private abbrev V := EuclideanSpace ℝ (Fin 4)
private abbrev I := Fin (Module.finrank ℝ V)

/-- The classical scalar parabolic operator in backward age, including the zeroth-order
potential. -/
def chartParabolicResidual (A : ℝ × V → Matrix I I ℝ) (β : ℝ × V → I → ℝ)
    (c u : ℝ × V → ℝ) (z : ℝ × V) : ℝ :=
  -(∑ i, ∑ j, A z i j * fderiv ℝ (fderiv ℝ u) z
    (0, chartModelBasis V i) (0, chartModelBasis V j)) +
    (∑ i, β z i * fderiv ℝ u z (0, chartModelBasis V i)) +
    fderiv ℝ u z (1,0) + c z * u z

/-- The original conjugate equation holds classically at all points of the extension.
Its smooth representative induces the original absolutely continuous slice measures. -/
theorem classical_slice_density_across_cubic_spatial_set
    {Ω : Set (ℝ × V)} (op : IsOpen Ω) {S : Set V}
    {C R : ℝ} (hR : 0 < R) (tube : ∀ r, 0 < r → r < R →
      volume (thickening r S) < ⊤ ∧ volume.real (thickening r S) ≤ C * r ^ 3)
    {A : ℝ × V → Matrix I I ℝ} {β : ℝ × V → I → ℝ} {c u : ℝ × V → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω)
    (sc : ContDiffOn ℝ ∞ c Ω) (pos : ∀ z ∈ Ω, (A z).PosDef)
    (meas : letI : MeasurableSpace V := borel V
      AEStronglyMeasurable u ((volume : Measure ℝ).prod (modelHaar (E := V))))
    (bounded : ∀ K, IsCompact K → K ⊆ Ω → ∃ B, ∀ z ∈ K, ‖u z‖ ≤ B)
    (sm : ContDiffOn ℝ ∞ u (Ω \ (Prod.snd ⁻¹' closure S)))
    (eqn : ∀ z ∈ Ω \ (Prod.snd ⁻¹' closure S),
      -(∑ i, ∑ j, A z i j * fderiv ℝ (fderiv ℝ u) z
        (0, chartModelBasis V i) (0, chartModelBasis V j)) +
      (∑ i, β z i * fderiv ℝ u z (0, chartModelBasis V i)) +
      fderiv ℝ u z (1,0) + c z * u z = 0)
    (p : ℝ × V) (hp : p ∈ Ω) :
    ∃ (W : Set (ℝ × V)) (w : ℝ × V → ℝ), IsOpen W ∧ p ∈ W ∧ W ⊆ Ω ∧
      ContDiffOn ℝ ∞ w W ∧ EqOn u w (W \ (Prod.snd ⁻¹' closure S)) ∧
      (∀ z ∈ W, chartParabolicResidual A β c w z = 0) ∧
      ∀ (t : ℝ) (m : Measure V), m ≪ volume →
        let a := m.restrict (Prod.mk t ⁻¹' W)
        a.withDensity (fun x => ENNReal.ofReal (u (t,x))) =
          a.withDensity (fun x => ENNReal.ofReal (w (t,x))) := by
  obtain ⟨W,w,opW,mem,sub,sw,agree,mass⟩ :=
    smooth_slice_density_of_classical_equation_off_cubic_set op hR tube sA sB sc pos meas bounded
      sm eqn p hp
  refine ⟨W,w,opW,mem,sub,sw,agree,?_,mass⟩
  let U := W \ (Prod.snd ⁻¹' closure S)
  have openU : IsOpen U := opW.sdiff (isClosed_closure.preimage continuous_snd)
  have dw := sw.fderiv_of_isOpen opW (m := ∞) (by simp)
  have ddw := dw.fderiv_of_isOpen opW (m := ∞) (by simp)
  have second (i j : I) : ContinuousOn (fun z => fderiv ℝ (fderiv ℝ w) z
      (0,chartModelBasis V i) (0,chartModelBasis V j)) W :=
    (ddw.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const
  have first (v : ℝ × V) : ContinuousOn (fun z => fderiv ℝ w z v) W :=
    dw.continuousOn.clm_apply continuousOn_const
  have cont : ContinuousOn (chartParabolicResidual A β c w) W := by
    unfold chartParabolicResidual
    apply ContinuousOn.add _ ((sc.continuousOn.mono sub).mul sw.continuousOn)
    apply ContinuousOn.add _ (first (1,0))
    apply ContinuousOn.add _ (continuousOn_finsetSum _ fun i _ =>
      ((sB i).continuousOn.mono sub).mul (first (0,chartModelBasis V i)))
    exact (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((sA i j).continuousOn.mono sub).mul (second i j)).neg
  have equal : EqOn (chartParabolicResidual A β c w) (fun _ => 0) U := by
    intro z hz
    have germ : u =ᶠ[𝓝 z] w := by
      filter_upwards [openU.mem_nhds hz] with y hy
      exact agree hy
    have jet : fderiv ℝ (fderiv ℝ u) z = fderiv ℝ (fderiv ℝ w) z :=
      (germ.fderiv (𝕜 := ℝ)).fderiv_eq
    simpa only [chartParabolicResidual,germ.eq_of_nhds,germ.fderiv_eq (𝕜 := ℝ),jet] using
      eqn z ⟨sub hz.1,hz.2⟩
  have dense : Dense (closure S)ᶜ := volume.dense_of_ae (by
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using closure_null_of_cubic_spatial_tubes hR tube)
  apply equal.of_subset_closure cont continuousOn_const sdiff_subset
  intro z hz
  apply opW.inter_closure
  refine ⟨hz,?_⟩
  change z ∈ closure ((Prod.snd : ℝ × V → V) ⁻¹' (closure S)ᶜ)
  exact (dense.preimage isOpenMap_snd) z

end RicciFlow.VolumeDichotomy
