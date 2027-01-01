/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClosedTransitionMeasure
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelWeakEarlier
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelMass
import RicciFlow.Geometry.Metric.Family.UniformVolumeDomination

/-! # Joint continuous-data evolution through every closed time face -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original scalar kernel evolution is jointly continuous in both
closed-triangle endpoint times and the remaining spatial point for every
continuous datum. The proof uses actual varying-volume integration off the
diagonal and the uniform original approximate identity at the diagonal. -/
theorem IsClassicalHeatKernelCore.continuous_evolution_closed
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K)
    (hcK : ContinuousOn (kernelUncurry K) (kernelDomain M a b))
    (hg : MetricFamilyLocallySmoothOn g a b) (φ : M → ℝ) (hφ : Continuous φ) :
    Continuous (fun w : ClosedTimeTriangle a b × M =>
      kernelEvolution g K w.1.val.1.val φ w.1.val.2.val w.2) := by
  let X := ClosedTimeTriangle a b × M
  let S (w : X) := w.1.val.1.val
  let T (w : X) := w.1.val.2.val
  have hS : Continuous S := by dsimp only [S, X]; fun_prop
  have hT : Continuous T := by dsimp only [T, X]; fun_prop
  let U : Set X := {w | S w < T w}
  have hU : IsOpen U := isOpen_lt hS hT
  let μ := sliceVolume g a
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g a)
  have hlocal : LocallySmoothOn g (Icc a b) := hg
  have hρ := riemannianVolumeDensity_family_continuousOn (g a) g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g (Icc a b)
      hlocal.contMDiffOn α i j).continuousOn)
  let F (w : X) (y : M) := riemannianVolumeDensity (g a) (g (S w)) y *
    (K w.2 (T w) y (S w) * φ y)
  have hcF : ContinuousOn (Function.uncurry F) (U ×ˢ univ) := by
    have hρ' : ContinuousOn (fun p : X × M =>
        riemannianVolumeDensity (g a) (g (S p.1)) p.2) (U ×ˢ univ) :=
      hρ.comp ((hS.comp continuous_fst).prodMk continuous_snd).continuousOn
        (fun p _ => ⟨p.1.1.val.1.property, mem_univ _⟩)
    have hK' : ContinuousOn (fun p : X × M => K p.1.2 (T p.1) p.2 (S p.1))
        (U ×ˢ univ) :=
      hcK.comp (((hT.comp continuous_fst).prodMk continuous_fst.snd).prodMk
        ((hS.comp continuous_fst).prodMk continuous_snd)).continuousOn
        (fun p hp => ⟨p.1.1.val.1.property.1, hp.1, p.1.1.val.2.property.2⟩)
    exact hρ'.mul (hK'.mul (hφ.comp continuous_snd).continuousOn)
  have hcInt : ContinuousOn (fun w : X => ∫ y, F w y ∂μ) U :=
    continuousOn_integral_of_compact_support isCompact_univ hcF (fun _ _ _ hn => (hn trivial).elim)
  have hpos : ContinuousOn (fun w : X => kernelEvolution g K (S w) φ (T w) w.2) U := by
    apply hcInt.congr
    intro w hw
    change kernelEvolution g K (S w) φ (T w) w.2 = ∫ y, F w y ∂μ
    rw [kernelEvolution, ite_eq_right (ne_of_gt hw), sliceVolume,
      integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul (g a) (g (S w))]
    rfl
  by_cases hab : a < b
  · have hQ : PotentialLocallySmoothOn (I := I) (fun (_ : ℝ) (_ : M) => (0 : ℝ)) a b := by
      intro p hp
      exact ⟨univ, Filter.univ_mem, fun _ => 0, contMDiffOn_const, fun _ _ _ => rfl⟩
    have hKP := (potentialKernelCore_zero_iff g a b K).mpr hK
    apply continuous_iff_continuousAt.mpr
    intro w₀
    by_cases hst : S w₀ < T w₀
    · exact (hpos w₀ hst).continuousAt (hU.mem_nhds hst)
    · have he₀ : T w₀ = S w₀ := le_antisymm (le_of_not_gt hst) w₀.1.property
      have heval : kernelEvolution g K (S w₀) φ (T w₀) w₀.2 = φ w₀.2 := by
        rw [he₀, kernelEvolution_self]
      change Tendsto (fun w : X => kernelEvolution g K (S w) φ (T w) w.2)
        (𝓝 w₀) (𝓝 (kernelEvolution g K (S w₀) φ (T w₀) w₀.2))
      rw [heval]
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨δ, hδ, hshort⟩ := hKP.uniform_short_time hab hg hQ φ hφ (ε / 2) (by positivity)
      have hgap : Tendsto (fun w : X => T w - S w) (𝓝 w₀) (𝓝 0) := by
        have hh := (hT.sub hS).continuousAt (x := w₀)
        change Tendsto (fun w : X => T w - S w) (𝓝 w₀) (𝓝 (T w₀ - S w₀)) at hh
        simpa only [he₀, sub_self] using hh
      have hspace : ∀ᶠ w : X in 𝓝 w₀, dist (φ w.2) (φ w₀.2) < ε / 2 :=
        ((hφ.comp continuous_snd).continuousAt (x := w₀)).eventually
          (Metric.ball_mem_nhds _ (by positivity))
      filter_upwards [hgap.eventually (gt_mem_nhds hδ), hspace] with w hw hx
      have hsmall : dist (kernelEvolution g K (S w) φ (T w) w.2) (φ w.2) < ε / 2 := by
        rcases lt_or_eq_of_le w.1.property with hlt | heq
        · exact hshort (S w) ⟨w.1.val.1.property.1, hlt.trans_le w.1.val.2.property.2⟩
            (T w) ⟨hlt.le, w.1.val.2.property.2⟩ hw w.2
        · change S w = T w at heq
          rw [← heq, kernelEvolution_self, dist_self]
          positivity
      exact (dist_triangle _ (φ w.2) _).trans_lt (by linarith)
  · have he (w : X) : T w = S w := by
      have hs := w.1.val.1.property.1
      have ht := w.1.val.2.property.2
      dsimp only [S, T]
      linarith [w.1.property]
    apply (hφ.comp continuous_snd).congr
    intro w
    rw [show w.1.val.2.val = w.1.val.1.val from he w, kernelEvolution_self]
    rfl

/-- Every full original heat kernel has the same jointly continuous closed
triangle evolution, with no condition excluding equal times or outer endpoints. -/
theorem IsEvolvingHeatKernel.continuous_evolution_closed
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (φ : M → ℝ) (hφ : Continuous φ) :
    Continuous (fun w : ClosedTimeTriangle a b × M =>
      kernelEvolution g K w.1.val.1.val φ w.1.val.2.val w.2) :=
  hK.classicalCore.continuous_evolution_closed hK.smooth.contMDiffOn.continuousOn hg φ hφ

end RicciFlow.Analysis.Heat.Evolving
