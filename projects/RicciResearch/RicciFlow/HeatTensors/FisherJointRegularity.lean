/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.FisherRegularity
import RicciFlow.HeatTensors.KernelTimeFields
import RicciFlow.Analysis.Heat.Evolving.KernelRegularity
import RicciFlow.Analysis.Integration.Measure.VolumeDensityFamily

/-! # Joint time and source regularity of Fisher coefficients -/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
open scoped ContDiff Manifold Topology

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual normalized Fisher coefficient, with earlier time, later time
and source coordinates as independent variables. -/
def kernelFisherChartCoefficient (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (p : M) (v w : E) (q : (ℝ × ℝ) × E) : ℝ :=
  2 * (q.1.2 - q.1.1) * ∫ y,
    kernelScore (I := I) K q.1.2 q.1.1 ((extChartAt I p).symm q.2)
      (TensorLieDeriv.tangentConstInChart (I := I) p v ((extChartAt I p).symm q.2)) y *
    kernelScore (I := I) K q.1.2 q.1.1 ((extChartAt I p).symm q.2)
      (TensorLieDeriv.tangentConstInChart (I := I) p w ((extChartAt I p).symm q.2)) y
    ∂conjugateKernelMeasure g K q.1.2 ((extChartAt I p).symm q.2) q.1.1

omit [I.Boundaryless] in
/-- On the heat domain these coefficients are those of the original tensor. -/
theorem kernelFisherChartCoefficient_eq
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (p : M) (v w z : E) :
    kernelFisherChartCoefficient g K p v w ((s,t),z) =
      kernelFisherForm hK has hst htb ((extChartAt I p).symm z)
        (TensorLieDeriv.tangentConstInChart (I := I) p v ((extChartAt I p).symm z))
        (TensorLieDeriv.tangentConstInChart (I := I) p w ((extChartAt I p).symm z)) :=
  (kernelFisherForm_apply hK has hst htb _ _ _).symm

/-- Both times and the source vary jointly in the interior positive-gap domain.
The proof retains the varying earlier Riemannian volume via its actual density. -/
theorem kernelFisherChartCoefficient_contDiffOn_interior
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (p : M) (v w : E) :
    ContDiffOn ℝ ∞ (kernelFisherChartCoefficient g K p v w)
      ({st : ℝ × ℝ | a < st.1 ∧ st.1 < st.2 ∧ st.2 < b} ×ˢ
        (extChartAt I p).target) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : IsFiniteMeasure (riemannianVolumeMeasure I M (g a)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g a)
  let U : Set ((ℝ × ℝ) × E) :=
    {st : ℝ × ℝ | a < st.1 ∧ st.1 < st.2 ∧ st.2 < b} ×ˢ (extChartAt I p).target
  have hU : IsOpen U := ((isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const))).prod (isOpen_extChartAt_target p)
  let k : ((ℝ × ℝ) × E) × M → ℝ :=
    fun q => K ((extChartAt I p).symm q.1.2) q.1.1.2 q.2 q.1.1.1
  have hs : ContMDiff (𝓘(ℝ, (ℝ × ℝ) × E).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ((ℝ × ℝ) × E) × M => q.1.1.1) :=
    (contDiff_fst.comp contDiff_fst).contMDiff.comp contMDiff_fst
  have ht : ContMDiff (𝓘(ℝ, (ℝ × ℝ) × E).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ((ℝ × ℝ) × E) × M => q.1.1.2) :=
    (contDiff_snd.comp contDiff_fst).contMDiff.comp contMDiff_fst
  have hz : ContMDiffOn (𝓘(ℝ, (ℝ × ℝ) × E).prod I) I ∞
      (fun q : ((ℝ × ℝ) × E) × M => (extChartAt I p).symm q.1.2) (U ×ˢ univ) :=
    (contMDiffOn_extChartAt_symm p).comp
      (contDiff_snd.contMDiff.comp contMDiff_fst).contMDiffOn
      (fun _ hq => hq.1.2)
  have hk : ContMDiffOn (𝓘(ℝ, (ℝ × ℝ) × E).prod I) 𝓘(ℝ, ℝ) ∞ k (U ×ˢ univ) :=
    hK.smooth.contMDiffOn.comp ((ht.contMDiffOn.prodMk hz).prodMk
      (hs.contMDiffOn.prodMk contMDiffOn_snd))
      (fun _ hq => ⟨hq.1.1.1.le, hq.1.1.2.1, hq.1.1.2.2.le⟩)
  let d (u : E) (q : ((ℝ × ℝ) × E) × M) : ℝ :=
    kernelScoreTimeChart hK p u q.1 q.2
  have hdv (u : E) : ContMDiffOn (𝓘(ℝ, (ℝ × ℝ) × E).prod I) 𝓘(ℝ, ℝ) ∞
      (d u) (U ×ˢ univ) := kernelScoreTimeChart_contMDiffOn hK p u
  have hρ : ContMDiffOn (𝓘(ℝ, (ℝ × ℝ) × E).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ((ℝ × ℝ) × E) × M =>
        riemannianVolumeDensity (g a) (g q.1.1.1) q.2) (U ×ˢ univ) := by
    have hgm := hg.contMDiffOn.comp (s := U ×ˢ univ)
      (hs.contMDiffOn.prodMk contMDiffOn_snd)
      (fun _ hq => ⟨⟨hq.1.1.1.le, hq.1.1.2.1.le.trans hq.1.1.2.2.le⟩, mem_univ _⟩)
    intro q hq
    exact (contMDiffAt_riemannianVolumeDensity_family
      (fun _ : ((ℝ × ℝ) × E) × M => g a) (fun z => g z.1.1.1) Prod.snd q
      ((g a).contMDiff.comp contMDiff_snd).contMDiffAt
      (hgm.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hq))).contMDiffWithinAt
  have hI := (hρ.mul (hk.mul ((hdv v).mul (hdv w)))).integral_smul_continuous
    hU (riemannianVolumeMeasure I M (g a)) _ (fun _ => (1 : ℝ)) continuous_const
  have hfactor : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × E => 2 * (q.1.2 - q.1.1)) :=
    contDiff_const.mul ((contDiff_snd.comp contDiff_fst).sub
      (contDiff_fst.comp contDiff_fst))
  apply (hfactor.contDiffOn.mul hI.contDiffOn).congr
  intro q hq
  have hd_eq (u : E) (y : M) : d u (q,y) =
      kernelScore (I := I) K q.1.2 q.1.1 ((extChartAt I p).symm q.2)
        (TensorLieDeriv.tangentConstInChart (I := I) p u ((extChartAt I p).symm q.2)) y :=
    kernelScoreTimeChart_apply hK p u q ⟨hq.1.1.le, hq.1.2.1, hq.1.2.2.le⟩ y
  unfold kernelFisherChartCoefficient
  congr 1
  rw [conjugateKernelMeasure_of_lt g K hq.1.2.1]
  have hkc : Continuous (fun y => K ((extChartAt I p).symm q.2) q.1.2 y q.1.1) :=
    ((hK.smooth.contMDiff_spatial hq.1.1.le hq.1.2.1 hq.1.2.2.le).comp
      (contMDiff_const.prodMk contMDiff_id (I := I))).continuous
  rw [integral_withDensity_eq_integral_toReal_smul hkc.measurable.ennreal_ofReal (by simp)]
  change (∫ y, _ ∂riemannianVolumeMeasure I M (g q.1.1)) = _
  rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul (g a)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [ENNReal.toReal_ofReal
    (hK.positive _ _ hq.1.1.le hq.1.2.1 hq.1.2.2.le _ y).le,
    smul_eq_mul, one_mul, Pi.mul_apply, hd_eq]
  rfl

end RicciFlow.HeatTensors
