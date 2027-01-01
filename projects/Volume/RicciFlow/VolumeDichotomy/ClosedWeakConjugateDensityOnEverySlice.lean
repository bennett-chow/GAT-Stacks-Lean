/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedClassicalConjugateEquationAcrossTheSpatialDefect

/-! # The nonnegative density on every slice from the full weak conjugate equation -/
noncomputable section
open Set Filter Metric MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open scoped Topology ENNReal ContDiff
namespace RicciFlow.VolumeDichotomy
private abbrev V := EuclideanSpace ℝ (Fin 4)
private abbrev I := Fin (Module.finrank ℝ V)

/-- A weak solution on the full cylinder that is nonnegative and classical on the
regular complement has a nonnegative classical representative on every slice.
Only continuity of the assigned density on the complement is used for identification. -/
theorem classical_slice_density_of_weak_equation_and_regular_values
    {Ω : Set (ℝ × V)} (op : IsOpen Ω) {S : Set V}
    {C R : ℝ} (hR : 0 < R) (tube : ∀ r, 0 < r → r < R →
      volume (thickening r S) < ⊤ ∧ volume.real (thickening r S) ≤ C * r ^ 3)
    {A : ℝ × V → Matrix I I ℝ} {β : ℝ × V → I → ℝ} {c u : ℝ × V → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω)
    (sc : ContDiffOn ℝ ∞ c Ω) (pos : ∀ z ∈ Ω, (A z).PosDef)
    (weak : letI : MeasurableSpace V := borel V
      Closing.StationaryPotentialDistributionalEquation (modelHaar (E := V)) A β c u Ω)
    (off : ContinuousOn u (Ω \ (Prod.snd ⁻¹' closure S)))
    (positive : ∀ z ∈ Ω \ (Prod.snd ⁻¹' closure S), 0 ≤ u z)
    (eqn : ∀ z ∈ Ω \ (Prod.snd ⁻¹' closure S), chartParabolicResidual A β c u z = 0)
    (p : ℝ × V) (hp : p ∈ Ω) :
    ∃ (W : Set (ℝ × V)) (w : ℝ × V → ℝ), IsOpen W ∧ p ∈ W ∧ W ⊆ Ω ∧
      ContDiffOn ℝ ∞ w W ∧ EqOn u w (W \ (Prod.snd ⁻¹' closure S)) ∧
      (∀ z ∈ W, 0 ≤ w z ∧ chartParabolicResidual A β c w z = 0) ∧
      ∀ (t : ℝ) (m : Measure V), m ≪ volume →
        let a := m.restrict (Prod.mk t ⁻¹' W)
        a.withDensity (fun x => ENNReal.ofReal (u (t,x))) =
          a.withDensity (fun x => ENNReal.ofReal (w (t,x))) := by
  obtain ⟨W,w,opW,mem,sub,sw,_,agree⟩ :=
    Closing.exists_smooth_potential_extension_on_regular_complement
      op isClosed_closure sA sB sc pos weak off p hp
  refine ⟨W,w,opW,mem,sub,sw,agree,?_,?_⟩
  · let U := W \ (Prod.snd ⁻¹' closure S)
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
      simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using
        closure_null_of_cubic_spatial_tubes hR tube)
    have close (z) (hz : z ∈ W) : z ∈ closure U :=
      opW.inter_closure ⟨hz,(dense.preimage isOpenMap_snd) z⟩
    have zero := equal.of_subset_closure cont continuousOn_const sdiff_subset
      (fun z hz => close z hz)
    intro z hz
    refine ⟨?_,zero hz⟩
    let : (𝓝[U] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (close z hz)
    apply ge_of_tendsto ((sw.continuousOn.continuousAt (opW.mem_nhds hz)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[U] z ≤ 𝓝 z))
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [← agree hy]
    exact positive y ⟨sub hy.1,hy.2⟩
  · intro t m ac a
    apply withDensity_congr_ae
    have conull : ∀ᵐ x ∂m, x ∉ closure S := by
      simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using
        ac (closure_null_of_cubic_spatial_tubes hR tube)
    have openSlice := opW.preimage (continuous_const.prodMk continuous_id : Continuous (Prod.mk t))
    filter_upwards [ae_restrict_mem openSlice.measurableSet,conull.filter_mono
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le] with y hy ok
    exact congrArg ENNReal.ofReal (agree ⟨hy,ok⟩)

end RicciFlow.VolumeDichotomy
