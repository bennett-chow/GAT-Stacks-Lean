/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.KernelWeight
import RicciFlow.Analysis.Heat.Evolving.KernelRegularity

/-! Actual logarithmic weights and source scores with both heat times
and source coordinates varying. Values outside the heat domain are extended
by zero solely to give globally defined families of smooth target functions. -/

noncomputable section
open Set Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
open scoped Manifold ContDiff

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}

/-- The original log weight as a family of actual smooth target functions. -/
def kernelLogWeightTimeChart (hK : IsEvolvingHeatKernel g a b K)
    (p : M) (q : (ℝ × ℝ) × E) : C^∞⟮I, M; ℝ⟯ :=
  if h : a ≤ q.1.1 ∧ q.1.1 < q.1.2 ∧ q.1.2 ≤ b then
    kernelLogWeight hK h.1 h.2.1 h.2.2 ((extChartAt I p).symm q.2) else 0

omit [I.Boundaryless] in
/-- On the actual time domain the family is exactly the prescribed log weight. -/
theorem kernelLogWeightTimeChart_eq (hK : IsEvolvingHeatKernel g a b K)
    (p : M) (q : (ℝ × ℝ) × E) (hq : a ≤ q.1.1 ∧ q.1.1 < q.1.2 ∧ q.1.2 ≤ b) :
    kernelLogWeightTimeChart hK p q =
      kernelLogWeight hK hq.1 hq.2.1 hq.2.2 ((extChartAt I p).symm q.2) := by
  simp only [kernelLogWeightTimeChart, dite_eq_left hq]

/-- The actual score in a fixed source coordinate direction, as a family
of smooth target functions. -/
def kernelScoreTimeChart (hK : IsEvolvingHeatKernel g a b K)
    (p : M) (v : E) (q : (ℝ × ℝ) × E) : C^∞⟮I, M; ℝ⟯ :=
  if h : a ≤ q.1.1 ∧ q.1.1 < q.1.2 ∧ q.1.2 ≤ b then
    ⟨kernelScore (I := I) K q.1.2 q.1.1 ((extChartAt I p).symm q.2)
      (TensorLieDeriv.tangentConstInChart p v ((extChartAt I p).symm q.2)),
      kernelScore_contMDiff hK h.1 h.2.1 h.2.2 _ _⟩ else 0

omit [I.Boundaryless] in
/-- The family evaluates to the original logarithmic source score. -/
theorem kernelScoreTimeChart_apply (hK : IsEvolvingHeatKernel g a b K)
    (p : M) (v : E) (q : (ℝ × ℝ) × E) (hq : a ≤ q.1.1 ∧ q.1.1 < q.1.2 ∧ q.1.2 ≤ b)
    (y : M) : kernelScoreTimeChart hK p v q y =
      kernelScore (I := I) K q.1.2 q.1.1 ((extChartAt I p).symm q.2)
        (TensorLieDeriv.tangentConstInChart p v ((extChartAt I p).symm q.2)) y := by
  have he : kernelScoreTimeChart hK p v q =
      (⟨kernelScore (I := I) K q.1.2 q.1.1 ((extChartAt I p).symm q.2)
        (TensorLieDeriv.tangentConstInChart p v ((extChartAt I p).symm q.2)),
        kernelScore_contMDiff hK hq.1 hq.2.1 hq.2.2 _ _⟩ : C^∞⟮I, M; ℝ⟯) :=
    dite_eq_left hq
  exact congrArg (fun f : C^∞⟮I, M; ℝ⟯ => f y) he

omit [I.Boundaryless] in
private theorem chartLog_contMDiffOn (hK : IsEvolvingHeatKernel g a b K)
    (p : M) :
    ContMDiffOn (𝓘(ℝ, (ℝ × ℝ) × E).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ((ℝ × ℝ) × E) × M =>
        Real.log (K ((extChartAt I p).symm z.1.2) z.1.1.2 z.2 z.1.1.1))
      (({st : ℝ × ℝ | a < st.1 ∧ st.1 < st.2 ∧ st.2 < b} ×ˢ
        (extChartAt I p).target) ×ˢ univ) := by
  let U : Set ((ℝ × ℝ) × E) :=
    {st : ℝ × ℝ | a < st.1 ∧ st.1 < st.2 ∧ st.2 < b} ×ˢ (extChartAt I p).target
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
  have hl : ContMDiffOn (𝓘(ℝ, (ℝ × ℝ) × E).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q => Real.log (k q)) (U ×ˢ univ) := by
    intro q hq
    have hp : 0 < k q := hK.positive _ _ hq.1.1.1.le hq.1.1.2.1 hq.1.1.2.2.le _ _
    exact (Real.contDiffAt_log.mpr hp.ne').comp_contMDiffWithinAt
      (f := k) (x := q) (hk q hq)
  exact hl

omit [I.Boundaryless] in
/-- Joint time-source-target smoothness of the original logarithmic weight
on the interior positive-gap domain. -/
theorem kernelLogWeightTimeChart_contMDiffOn (hK : IsEvolvingHeatKernel g a b K)
    (p : M) :
    ContMDiffOn (𝓘(ℝ, (ℝ × ℝ) × E).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ((ℝ × ℝ) × E) × M => kernelLogWeightTimeChart hK p z.1 z.2)
      (({st : ℝ × ℝ | a < st.1 ∧ st.1 < st.2 ∧ st.2 < b} ×ˢ
        (extChartAt I p).target) ×ˢ univ) := by
  apply (chartLog_contMDiffOn hK p).neg.congr
  intro z hz
  rw [kernelLogWeightTimeChart_eq hK p z.1 ⟨hz.1.1.1.le, hz.1.1.2.1, hz.1.1.2.2.le⟩]
  rfl

/-- Joint time-source-target smoothness of the original source score,
including all mixed derivatives in these variables. -/
theorem kernelScoreTimeChart_contMDiffOn (hK : IsEvolvingHeatKernel g a b K)
    (p : M) (v : E) :
    ContMDiffOn (𝓘(ℝ, (ℝ × ℝ) × E).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ((ℝ × ℝ) × E) × M => kernelScoreTimeChart hK p v z.1 z.2)
      (({st : ℝ × ℝ | a < st.1 ∧ st.1 < st.2 ∧ st.2 < b} ×ˢ
        (extChartAt I p).target) ×ˢ univ) := by
  let U : Set ((ℝ × ℝ) × E) :=
    {st : ℝ × ℝ | a < st.1 ∧ st.1 < st.2 ∧ st.2 < b} ×ˢ (extChartAt I p).target
  have hU : IsOpen U := ((isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const))).prod (isOpen_extChartAt_target p)
  let k : ((ℝ × ℝ) × E) × M → ℝ :=
    fun q => K ((extChartAt I p).symm q.1.2) q.1.1.2 q.2 q.1.1.1
  have hl : ContMDiffOn (𝓘(ℝ, (ℝ × ℝ) × E).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q => Real.log (k q)) (U ×ˢ univ) := chartLog_contMDiffOn hK p
  have hd : ContMDiffOn (𝓘(ℝ, (ℝ × ℝ) × E).prod I)
      𝓘(ℝ, ((ℝ × ℝ) × E) →L[ℝ] ℝ) ∞
      (fun q => fderiv ℝ (fun z => Real.log (k (z, q.2))) q.1) (U ×ˢ univ) := by
    intro q hq
    exact ((hl.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hq)).fderiv_fst
      (m := ∞) (by simp)).contMDiffWithinAt
  let d (u : E) (q : ((ℝ × ℝ) × E) × M) : ℝ :=
    fderiv ℝ (fun z => Real.log (k (z, q.2))) q.1 ((0,0),u)
  have hdv (u : E) : ContMDiffOn (𝓘(ℝ, (ℝ × ℝ) × E).prod I) 𝓘(ℝ, ℝ) ∞
      (d u) (U ×ˢ univ) := hd.clm_apply contMDiffOn_const
  apply (hdv v).congr
  intro z hz
  let q := z.1
  have hq : q ∈ U := hz.1
  have hd_eq (u : E) (y : M) : d u (q,y) =
      kernelScore (I := I) K q.1.2 q.1.1 ((extChartAt I p).symm q.2)
        (TensorLieDeriv.tangentConstInChart (I := I) p u ((extChartAt I p).symm q.2)) y := by
    have hfull : ContDiffAt ℝ ∞ (fun z => Real.log (k (z,y))) q :=
      ((hl.comp (contMDiffOn_id.prodMk contMDiffOn_const)
        (fun _ hz => ⟨hz, mem_univ _⟩)).contDiffOn).contDiffAt (hU.mem_nhds hq)
    have hinc : HasFDerivAt (fun z : E => (q.1,z))
        ((0 : E →L[ℝ] ℝ × ℝ).prod (ContinuousLinearMap.id ℝ E)) q.2 :=
      (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
    have hcomp := (hfull.differentiableAt (by simp)).hasFDerivAt.comp q.2 hinc
    have hc := congrArg (fun L => L u) hcomp.fderiv
    change fderiv ℝ (fun z => Real.log (k ((q.1,z),y))) q.2 u = d u (q,y) at hc
    have hlog : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun x => Real.log (K x q.1.2 y q.1.1)) := by
      intro x
      exact (Real.contDiffAt_log.mpr
        (hK.positive _ _ hq.1.1.le hq.1.2.1 hq.1.2.2.le x y).ne').comp_contMDiffAt
        (f := fun z => K z q.1.2 y q.1.1) (x := x)
        (((hK.smooth.contMDiff_spatial hq.1.1.le hq.1.2.1 hq.1.2.2.le).comp
          (contMDiff_id.prodMk contMDiff_const (I := I))).contMDiffAt)
    have hsource : (extChartAt I p).symm q.2 ∈ (chartAt H p).source := by
      simpa only [extChartAt_source] using (extChartAt I p).map_target hq.2
    have he := mvfderiv_tangentConstInChart_eq_fderiv hsource
      (hlog.mdifferentiableAt (by simp)) u
    rw [(extChartAt I p).right_inv hq.2] at he
    have hrep : writtenInExtChartAt I 𝓘(ℝ, ℝ) p
        (fun x => Real.log (K x q.1.2 y q.1.1)) =
        (fun z => Real.log (k ((q.1,z),y))) := by
      funext z
      rw [writtenInExtChartAt, extChartAt_model_space_eq_id]
      rfl
    rw [hrep] at he
    exact hc.symm.trans he.symm
  rw [kernelScoreTimeChart_apply hK p v z.1 ⟨hq.1.1.le, hq.1.2.1, hq.1.2.2.le⟩]
  exact (hd_eq v z.2).symm

end RicciFlow.HeatTensors
