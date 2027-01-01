/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.KernelTimeFields
import RicciFlow.Analysis.Elliptic.WeightedSmoothPoisson
import RicciFlow.Analysis.Sobolev.SpectralCoefficientMultiplier
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetime
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion
import RicciFlow.Topology.FiberBundle.Hausdorff

/-! The actual heat score density expressed relative to a fixed reference
volume, with joint time and source regularity in that reference Sobolev scale. -/

noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open RicciFlow.Bamler.Score
open scoped Manifold ContDiff

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}

/-- The score times the heat density and actual volume ratio. This expresses
the signed source variation against a fixed reference Riemannian volume. -/
def kernelScoreVolumeTimeChart (qref : SmoothRiemannianMetric I M)
    (hK : IsEvolvingHeatKernel g a b K) (p : M) (v : E) (q : (ℝ × ℝ) × E) :
    C^∞⟮I, M; ℝ⟯ :=
  riemannianVolumeDensitySmoothMap qref (g q.1.1) *
    expNegDensity (kernelLogWeightTimeChart hK p q) * kernelScoreTimeChart hK p v q

omit [I.Boundaryless] in
/-- The density is the original heat-kernel score density on valid times. -/
theorem kernelScoreVolumeTimeChart_apply (qref : SmoothRiemannianMetric I M)
    (hK : IsEvolvingHeatKernel g a b K) (p : M) (v : E) (q : (ℝ × ℝ) × E)
    (hq : a ≤ q.1.1 ∧ q.1.1 < q.1.2 ∧ q.1.2 ≤ b) (y : M) :
    kernelScoreVolumeTimeChart qref hK p v q y =
      riemannianVolumeDensity qref (g q.1.1) y *
        K ((extChartAt I p).symm q.2) q.1.2 y q.1.1 *
        kernelScore (I := I) K q.1.2 q.1.1 ((extChartAt I p).symm q.2)
          (TensorLieDeriv.tangentConstInChart p v ((extChartAt I p).symm q.2)) y := by
  change riemannianVolumeDensity qref (g q.1.1) y *
    Real.exp (-kernelLogWeightTimeChart hK p q y) * kernelScoreTimeChart hK p v q y = _
  rw [kernelLogWeightTimeChart_eq hK p q hq, kernelScoreTimeChart_apply hK p v q hq]
  change _ * Real.exp (- -Real.log (K _ q.1.2 y q.1.1)) * _ = _
  rw [neg_neg, Real.exp_log (hK.positive _ _ hq.1 hq.2.1 hq.2.2 _ y)]

/-- The reference-volume score density is jointly smooth on the interior
positive-gap domain, retaining the actual varying earlier metric. -/
theorem kernelScoreVolumeTimeChart_contMDiffOn_interior (qref : SmoothRiemannianMetric I M)
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (p : M) (v : E) :
    ContMDiffOn (𝓘(ℝ, (ℝ × ℝ) × E).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ((ℝ × ℝ) × E) × M => kernelScoreVolumeTimeChart qref hK p v z.1 z.2)
      (({st : ℝ × ℝ | a < st.1 ∧ st.1 < st.2 ∧ st.2 < b} ×ˢ
        (extChartAt I p).target) ×ˢ univ) := by
  let U : Set ((ℝ × ℝ) × E) :=
    {st : ℝ × ℝ | a < st.1 ∧ st.1 < st.2 ∧ st.2 < b} ×ˢ (extChartAt I p).target
  have hσ : ContMDiff (𝓘(ℝ, (ℝ × ℝ) × E).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun z : ((ℝ × ℝ) × E) × M => (z.1.1.1, z.2)) :=
    ((contDiff_fst.comp contDiff_fst).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hρ := (contMDiffOn_riemannianVolumeDensity_fixed qref g isOpen_Ioo
    (hg.contMDiffOn.mono (by intro z hz; exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2⟩))).comp
    (s := U ×ˢ univ) hσ.contMDiffOn
    (fun z hz => ⟨⟨hz.1.1.1, hz.1.1.2.1.trans hz.1.1.2.2⟩, mem_univ _⟩)
  exact (hρ.mul (Real.contDiff_exp.contMDiff.comp_contMDiffOn
    (kernelLogWeightTimeChart_contMDiffOn hK p).neg)).mul
      (kernelScoreTimeChart_contMDiffOn hK p v)

/-- In any fixed reference Sobolev norm, the actual score density is jointly
smooth in both times and source coordinates throughout the original positive-
gap domain, including relative outer-endpoint regularity. -/
theorem kernelScoreVolumeTimeChart_contDiffOn_Hs [NeZero (Module.finrank ℝ E)]
    [ConnectedSpace M] (qref : SmoothRiemannianMetric I M)
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (p : M) (v : E) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun q => smoothScalarToHs qref (k : ℝ)
      (kernelScoreVolumeTimeChart qref hK p v q))
      ({st : ℝ × ℝ | a ≤ st.1 ∧ st.1 < st.2 ∧ st.2 ≤ b} ×ˢ
        (extChartAt I p).target) := by
  by_cases hab : a ≤ b
  · let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
    obtain ⟨ε, hε, G, L, heG, hG, hL, heL⟩ := hK.classicalCore.exists_collar hab hg
    let hLK := hL.isEvolvingHeatKernel hG
    let U : Set ((ℝ × ℝ) × E) :=
      {st : ℝ × ℝ | a-ε < st.1 ∧ st.1 < st.2 ∧ st.2 < b+ε} ×ˢ
        (extChartAt I p).target
    have hU : IsOpen U := ((isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))).prod (isOpen_extChartAt_target p)
    have hsub : ({st : ℝ × ℝ | a ≤ st.1 ∧ st.1 < st.2 ∧ st.2 ≤ b} ×ˢ
        (extChartAt I p).target) ⊆ U := by
      intro q hq
      exact ⟨⟨by linarith [hq.1.1], hq.1.2.1, by linarith [hq.1.2.2]⟩, hq.2⟩
    have hf := contDiffOn_smoothScalarToHs qref hU (kernelScoreVolumeTimeChart qref hLK p v)
      (kernelScoreVolumeTimeChart_contMDiffOn_interior qref hLK hG p v) k
    apply (hf.mono hsub).congr
    intro q hq
    congr 1
    ext y
    rw [kernelScoreVolumeTimeChart_apply qref hK p v q hq.1,
      kernelScoreVolumeTimeChart_apply qref hLK p v q
        ⟨(hsub hq).1.1.le, (hsub hq).1.2.1, (hsub hq).1.2.2.le⟩]
    have hvalues (x y : M) : L x q.1.2 y q.1.1 = K x q.1.2 y q.1.1 :=
      heL (x := ((q.1.2,x),(q.1.1,y))) hq.1
    rw [heG ⟨hq.1.1, hq.1.2.1.le.trans hq.1.2.2⟩, hvalues]
    congr 1
    unfold kernelScore manifoldDensityScore
    congr 2
    funext x
    exact congrArg Real.log (hvalues x y).symm
  · intro q hq
    exact (hab (hq.1.1.trans (hq.1.2.1.le.trans hq.1.2.2))).elim

end RicciFlow.HeatTensors
