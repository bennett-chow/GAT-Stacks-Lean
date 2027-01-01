/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompactTerminalMeasure
import RicciFlow.Geometry.Flow.RicciFlow.FixedFlowConjugateCompactness
import RicciFlow.Topology.Manifold.CanonicalCompactTests

/-! # Smooth backward evolution of arbitrary terminal probability measures

Compactly supported truncations solve the classical adjoint equation. Their
earlier slice masses are at most one by Tonelli. Fixed-flow parabolic compactness
and monotone convergence identify the smooth density pointwise with the positive
kernel integral, even for terminal measures singular with respect to volume. -/

noncomputable section
open Set Filter Function Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Analysis.Heat.Evolving
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Iₘ" => 𝓘(ℝ, E)

theorem VolumeControlledKernel.exists_terminal_probability_evolution
    {g : ℝ → SmoothRiemannianMetric Iₘ M} {K : KernelFunction M} {a b T : ℝ}
    (hK : VolumeControlledKernel g a b K) (hF : IsRicciFlowOn g univ)
    (ha : a < T) (hb : T ≤ b) (μ : Measure M) [IsProbabilityMeasure μ] :
    ∃ v : ℝ → M → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod Iₘ) 𝓘(ℝ) ∞ (uncurry v) (Ioo a T ×ˢ univ) ∧
      (∀ s ∈ Ioo a T, ∀ y, HasDerivAt (fun r => v r y)
        (-(laplacian (LeviCivita (g s)) (g s) (v s) y - metricScalarAt (g s) y * v s y)) s) ∧
      (∀ s ∈ Ioo a T, ∀ y, 0 ≤ v s y) ∧
      ∀ s ∈ Ioo a T, ∀ y, ENNReal.ofReal (v s y) = ∫⁻ z, ENNReal.ofReal (K z T y s) ∂μ := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  obtain ⟨f,hf,hmono,_,hlim⟩ := RicciFlow.Topology.Manifold.exists_smooth_compact_unit_tests
    (I := Iₘ) (M := M)
  let u := fun n => terminalMeasureEvolution K T μ (f n)
  have hp (s : ℝ) (hs : s ∈ Ioo a T) (x y : M) : 0 ≤ K x T y s :=
    hK.nonneg ((T,x),(s,y)) ⟨hs.1.le,hs.2,hb⟩
  have hcont (s : ℝ) (hs : s ∈ Ioo a T) :
      Continuous (fun p : M × M => K p.2 T p.1 s) := by
    apply continuousOn_univ.mp
    exact hK.smooth.continuousOn.comp
      (((continuousOn_const (c := T)).prodMk continuousOn_snd).prodMk
        ((continuousOn_const (c := s)).prodMk continuousOn_fst))
      (fun _ _ => ⟨hs.1.le,hs.2,hb⟩)
  have hsmooth (n : ℕ) := contMDiffOn_terminalMeasureEvolution μ hK.smooth hb
    (hf n).1.continuous (hf n).2.1
  have htime (n : ℕ) (s : ℝ) (hs : s ∈ Ioo a T) (y : M) :
      HasDerivAt (fun r => u n r y)
        (-(laplacian (LeviCivita (g s)) (g s) (u n s) y - metricScalarAt (g s) y * u n s y)) s := by
    have hd := hasDerivAt_terminalMeasureEvolution μ hK.smooth
      (fun r hr x z => hK.adjoint ((T,x),(r,z)) ⟨hr.1.le,hr.2,hb⟩) hb hs
      (hf n).1.continuous (hf n).2.1 y
    have he := volumeRateWithin_eq_half_trace_of_smooth_collar g isOpen_univ
      (hF.contMDiffOn_of_isOpen isOpen_univ) (ha.trans_le hb) (subset_univ _)
      ⟨hs.1.le,hs.2.le.trans hb⟩ y
    rw [hF.traceTimeDerivMetric_eq (t := s) (by simp)] at he
    change HasDerivAt (fun r => u n r y) _ s at hd
    apply hd.congr_deriv
    rw [he]
    dsimp only [u]
    ring
  have hnon (n : ℕ) (s : ℝ) (hs : s ∈ Ioo a T) (y : M) : 0 ≤ u n s y :=
    integral_nonneg fun z => mul_nonneg ((hf n).2.2 z).1 (hp s hs z y)
  have hval (n : ℕ) (s : ℝ) (hs : s ∈ Ioo a T) (y : M) : ENNReal.ofReal (u n s y) =
      ∫⁻ z, ENNReal.ofReal (f n z * K z T y s) ∂μ := by
    apply ofReal_integral_eq_lintegral_ofReal
    · have hh : Continuous (fun z => f n z * K z T y s) :=
        (hf n).1.continuous.mul ((hcont s hs).comp (continuous_const.prodMk continuous_id))
      exact hh.integrable_of_hasCompactSupport (hf n).2.1.mul_right
    · exact Eventually.of_forall fun z => mul_nonneg ((hf n).2.2 z).1 (hp s hs z y)
  have hmass (n : ℕ) (s : ℝ) (hs : s ∈ Ioo a T) :
      ∫⁻ y, ENNReal.ofReal (u n s y) ∂riemannianVolumeMeasure Iₘ M (g s) ≤ ENNReal.ofReal 1 := by
    let m := riemannianVolumeMeasure Iₘ M (g s)
    let := riemannianVolumeMeasure_sigmaFinite (g s)
    have hm : Measurable (fun p : M × M => ENNReal.ofReal (f n p.2 * K p.2 T p.1 s)) :=
      (((hf n).1.continuous.comp continuous_snd).mul (hcont s hs)).measurable.ennreal_ofReal
    simp_rw [hval n s hs]
    rw [lintegral_lintegral_swap (μ := m) hm.aemeasurable]
    calc
      _ ≤ ∫⁻ _ : M, 1 ∂μ := lintegral_mono fun x => by
        have hpK := hK.earlierMass s T hs.1.le hs.2 hb x
        calc
          _ ≤ ∫⁻ y, ENNReal.ofReal (K x T y s) ∂m := lintegral_mono fun y =>
            ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hp s hs x y) ((hf n).2.2 x).2)
          _ ≤ 1 := by
            rw [← ofReal_integral_eq_lintegral_ofReal hpK.1 (Eventually.of_forall (hp s hs x))]
            simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hpK.2
      _ = _ := by simp
  obtain ⟨θ,v,hθ,hvs,hvl,hvd,hv0⟩ := exists_conjugate_smooth_limit_of_fixed ha
    (hF.mono (subset_univ _)) u hsmooth htime hnon hmass
  refine ⟨v,hvs,hvd,hv0,?_⟩
  intro s hs y
  have hconv := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (hvl.tendsto_at (a := (s,y)) ⟨hs,mem_univ _⟩)
  have hm : Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (f n z * K z T y s) ∂μ)
      atTop (𝓝 (∫⁻ z, ENNReal.ofReal (K z T y s) ∂μ)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun n => ((hf n).1.continuous.mul
        ((hcont s hs).comp (continuous_const.prodMk continuous_id))).measurable.ennreal_ofReal
        |>.aemeasurable
    · exact Eventually.of_forall fun z _ _ h => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hmono z h) (hp s hs z y))
    · exact Eventually.of_forall fun z => ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa only [one_mul] using (hlim z).mul_const (K z T y s))
  exact tendsto_nhds_unique hconv ((hm.comp hθ.tendsto_atTop).congr
    (fun n => (hval (θ n) s hs y).symm))

end RicciFlow.Analysis.Heat.Evolving
