/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.FisherJointRegularity
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion
import RicciFlow.Topology.FiberBundle.Hausdorff

/-! # Fisher regularity through the outer time endpoints

An actual kernel on a larger coefficient collar agrees with the original
kernel. Its interior regularity gives the relative endpoint statement.
-/

noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
open scoped ContDiff Manifold

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M] in
private theorem coefficient_eq_of_eq
    (g G : ℝ → SmoothRiemannianMetric I M) (K L : KernelFunction M)
    {s t : ℝ} (hst : s < t) (hg : G s = g s)
    (hK : ∀ x y, L x t y s = K x t y s) (p : M) (v w z : E) :
    kernelFisherChartCoefficient G L p v w ((s,t),z) =
      kernelFisherChartCoefficient g K p v w ((s,t),z) := by
  have hscore (x : M) (u : TangentSpace I x) (y : M) :
      kernelScore (I := I) L t s x u y = kernelScore (I := I) K t s x u y := by
    unfold kernelScore manifoldDensityScore
    congr 2
    funext q
    exact congrArg Real.log (hK q y)
  unfold kernelFisherChartCoefficient
  simp only [hscore]
  rw [conjugateKernelMeasure_of_lt G L hst, conjugateKernelMeasure_of_lt g K hst]
  simp only [sliceVolume, hg, hK]

/-- Joint smoothness of the original normalized Fisher coefficients on the
entire positive-gap domain, including the initial and terminal outer endpoints.
Smoothness at those endpoints is relative to the original time slab. -/
theorem kernelFisherChartCoefficient_contDiffOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (p : M) (v w : E) :
    ContDiffOn ℝ ∞ (kernelFisherChartCoefficient g K p v w)
      ({st : ℝ × ℝ | a ≤ st.1 ∧ st.1 < st.2 ∧ st.2 ≤ b} ×ˢ
        (extChartAt I p).target) := by
  by_cases hab : a ≤ b
  · let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
    obtain ⟨ε, hε, G, L, heG, hG, hL, heL⟩ := hK.classicalCore.exists_collar hab hg
    have hf := kernelFisherChartCoefficient_contDiffOn_interior (hL.isEvolvingHeatKernel hG)
      hG p v w
    have hsub : ({st : ℝ × ℝ | a ≤ st.1 ∧ st.1 < st.2 ∧ st.2 ≤ b} ×ˢ
        (extChartAt I p).target) ⊆
        ({st : ℝ × ℝ | a-ε < st.1 ∧ st.1 < st.2 ∧ st.2 < b+ε} ×ˢ
          (extChartAt I p).target) := by
      intro q hq
      exact ⟨⟨by linarith [hq.1.1], hq.1.2.1, by linarith [hq.1.2.2]⟩, hq.2⟩
    apply (hf.mono hsub).congr
    intro q hq
    apply (coefficient_eq_of_eq g G K L hq.1.2.1
      (heG ⟨hq.1.1, hq.1.2.1.le.trans hq.1.2.2⟩) _ p v w q.2).symm
    intro x y
    exact heL (x := ((q.1.2,x),(q.1.1,y))) ⟨hq.1.1, hq.1.2.1, hq.1.2.2⟩
  · intro q hq
    exact (hab (hq.1.1.trans (hq.1.2.1.le.trans hq.1.2.2))).elim

/-- The unscaled Fisher pairing is jointly smooth on the same full positive-gap
parameter domain. The factor removed here is strictly positive everywhere. -/
theorem kernelScorePairing_contDiffOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (p : M) (v w : E) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × E => ∫ y,
      kernelScore (I := I) K q.1.2 q.1.1 ((extChartAt I p).symm q.2)
        (TensorLieDeriv.tangentConstInChart (I := I) p v ((extChartAt I p).symm q.2)) y *
      kernelScore (I := I) K q.1.2 q.1.1 ((extChartAt I p).symm q.2)
        (TensorLieDeriv.tangentConstInChart (I := I) p w ((extChartAt I p).symm q.2)) y
      ∂conjugateKernelMeasure g K q.1.2 ((extChartAt I p).symm q.2) q.1.1)
      ({st : ℝ × ℝ | a ≤ st.1 ∧ st.1 < st.2 ∧ st.2 ≤ b} ×ˢ
        (extChartAt I p).target) := by
  have hf := kernelFisherChartCoefficient_contDiffOn hK hg p v w
  have hc : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × E => 2 * (q.1.2 - q.1.1)) :=
    contDiff_const.mul ((contDiff_snd.comp contDiff_fst).sub
      (contDiff_fst.comp contDiff_fst))
  have hn (q : (ℝ × ℝ) × E)
      (hq : q ∈ {st : ℝ × ℝ | a ≤ st.1 ∧ st.1 < st.2 ∧ st.2 ≤ b} ×ˢ
        (extChartAt I p).target) : 2 * (q.1.2 - q.1.1) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr hq.1.2.1.ne')
  apply (hf.div hc.contDiffOn hn).congr
  intro q hq
  unfold kernelFisherChartCoefficient
  exact (mul_div_cancel_left₀ _ (hn q hq)).symm

end RicciFlow.HeatTensors
