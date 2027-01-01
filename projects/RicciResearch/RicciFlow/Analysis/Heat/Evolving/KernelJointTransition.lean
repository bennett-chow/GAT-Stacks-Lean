/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelTransition
import RicciFlow.Analysis.Heat.Evolving.KernelRegularity
/-!
# Joint measurability of evolving heat transition probabilities

Both times and the source point may vary measurably. The proof uses one
fixed reference volume on the positive-gap region and the actual Dirac
law on the diagonal; it requires no control of the density at zero gap.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open scoped Topology Manifold ContDiff
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- The actual heat probabilities depend jointly measurably on their two
ordered times and source point. The arbitrary measurable parameter also
allows time-dependent starting states without a further measurability
assumption on the resulting transition family. -/
theorem IsEvolvingHeatKernel.measurable_conjugateKernelMeasure_joint
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    {Ω : Type*} [MeasurableSpace Ω] {s t : Ω → ℝ} {x : Ω → M}
    (hs : Measurable s) (ht : Measurable t) (hx : Measurable x)
    (hdom : ∀ p, a ≤ s p ∧ s p ≤ t p ∧ t p ≤ b) :
    Measurable (fun p => conjugateKernelMeasure g K (t p) (x p) (s p)) := by
  classical
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let q := g a
  let μ := sliceVolume g a
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q
  let κ := (kernelDomain M a b).piecewise (kernelUncurry K) (fun _ => 0)
  have hD : MeasurableSet (kernelDomain M a b) :=
    (measurableSet_le measurable_const measurable_snd.fst).inter
      ((measurableSet_lt measurable_snd.fst measurable_fst.fst).inter
        (measurableSet_le measurable_fst.fst measurable_const))
  have hκ : Measurable κ :=
    hK.smooth.contMDiffOn.continuousOn.measurable_piecewise continuousOn_const hD
  let ρ := (Icc a b ×ˢ (univ : Set M)).piecewise
    (fun p : ℝ × M => riemannianVolumeDensity q (g p.1) p.2) (fun _ => 0)
  have hρ : Measurable ρ := by
    apply ContinuousOn.measurable_piecewise _ continuousOn_const
      (measurableSet_Icc.prod MeasurableSet.univ)
    exact riemannianVolumeDensity_family_continuousOn q g
      (fun z i j =>
        (chartGramMatrix_joint_contMDiffOn g (Icc a b) hg.contMDiffOn z i j).continuousOn)
  let F : Ω → Measure M := fun p => μ.withDensity
    (fun y => ENNReal.ofReal (ρ (s p, y)) * ENNReal.ofReal (κ ((t p, x p), (s p, y))))
  have hF : Measurable F := by
    apply measurable_withDensity
    exact ((hρ.comp ((hs.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal).mul
      ((hκ.comp (((ht.comp measurable_fst).prodMk (hx.comp measurable_fst)).prodMk
        ((hs.comp measurable_fst).prodMk measurable_snd))).ennreal_ofReal)
  have hd : Measurable (fun p => Measure.dirac (x p)) :=
    (show Measurable (fun z : M => Measure.dirac z) from by
      have hm : Measurable (fun z : M => (Kernel.id : Kernel M M) z) := Kernel.id.measurable
      simpa only [Kernel.id_apply] using hm).comp hx
  have hm : Measurable ({p | s p = t p}.piecewise (fun p => Measure.dirac (x p)) F) :=
    Measurable.piecewise (measurableSet_eq_fun hs ht) hd hF
  convert hm using 1
  funext p
  symm
  by_cases he : s p = t p
  · simp only [Set.mem_ofPred_eq, he, Set.piecewise_eq_of_mem, conjugateKernelMeasure_self]
  · rw [Set.piecewise_eq_of_notMem _ _ _ (show p ∉ {p | s p = t p} from he),
      conjugateKernelMeasure_of_lt g K
      (lt_of_le_of_ne (hdom p).2.1 he)]
    dsimp only [F, μ, sliceVolume]
    rw [riemannianVolumeMeasure_eq_withDensity q (g (s p))]
    rw [← withDensity_mul]
    · congr 1
      funext y
      rw [show ρ (s p, y) = riemannianVolumeDensity q (g (s p)) y from
        Set.piecewise_eq_of_mem _ _ _ ⟨⟨(hdom p).1, (hdom p).2.1.trans (hdom p).2.2⟩, mem_univ y⟩]
      rw [show κ ((t p, x p), (s p, y)) = K (x p) (t p) y (s p) from
        Set.piecewise_eq_of_mem _ _ _ ⟨(hdom p).1,
          lt_of_le_of_ne (hdom p).2.1 he, (hdom p).2.2⟩]
      rfl
    · exact (riemannianVolumeDensity_contMDiff q (g (s p))).continuous.measurable.ennreal_ofReal
    · exact (hK.smooth.contMDiff_spatial (hdom p).1
        (lt_of_le_of_ne (hdom p).2.1 he) (hdom p).2.2).continuous.measurable.comp
          (measurable_const.prodMk measurable_id) |>.ennreal_ofReal
end RicciFlow.Analysis.Heat.Evolving
