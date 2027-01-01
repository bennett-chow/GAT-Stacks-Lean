/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.FisherTensor
import RicciFlow.Analysis.Integration.SmoothParameterDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MetricCompatibleTimeDerivative
/-! # Actual interior evolution of integrated information tensors -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.TensorLieDeriv
open DifferentialGeometry.Tensor.Multilinear
namespace RicciFlow.Bamler.Score
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
/-- The sample measurable space is the canonical Borel space. -/
private local instance : MeasurableSpace M := borel M
/-- The sample Borel structure is fixed throughout each integral. -/
private local instance : BorelSpace M := ⟨rfl⟩
/-- The canonical tensor fiber norm supplies its continuous extended norm. -/
private local instance tensorFiberENorm (q : ℕ) (x : M) : ContinuousENorm (Tensor0SSpace q I x) :=
  @SeminormedAddGroup.toContinuousENorm _
    (@SeminormedAddCommGroup.toSeminormedAddGroup _
      (@NormedAddCommGroup.toSeminormedAddCommGroup _ (tensor0SSpaceNormedAddCommGroup q x)))
/-- Compactness makes the fixed earlier Riemannian volume finite. -/
private local instance volumeFinite (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (sliceVolume g s) :=
  DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (g s)
include I in
omit [IsManifold I ∞ M] [T2Space M] in
private theorem compactSecondCountable : SecondCountableTopology M := by
  let : SecondCountableTopology H := I.secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact H M

/-- The actual later-pole differential is smooth in time and sample on the open time interval. -/
theorem contMDiffOn_kernel_differential_time_sample
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (x : M) (v : TangentSpace I x) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => mvfderiv (I := I) (fun z => K z q.1 q.2 s) x v)
      (Ioo s b ×ˢ univ) := by
  obtain ⟨V,hV⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x v
  have hf : ContMDiffOn ((𝓘(ℝ).prod I).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × M) × M => K q.2 q.1.1 q.1.2 s) ((Ioo s b ×ˢ univ) ×ˢ univ) :=
    hK.smooth.contMDiffOn.comp
      (((contMDiff_fst.fst.prodMk contMDiff_snd).prodMk
        (contMDiff_const.prodMk contMDiff_fst.snd)).contMDiffOn)
      (fun q hq => ⟨has, hq.1.1.1, hq.1.1.2.le⟩)
  intro q hq
  have hd := RicciFlow.Geometry.Metric.Parameter.contMDiffAt_partial_mvfderiv_apply
    (IP := 𝓘(ℝ).prod I) (f := fun p z => K z p.1 p.2 s) (p := (q,x))
    (hf.contMDiffAt (((isOpen_Ioo.prod isOpen_univ).prod isOpen_univ).mem_nhds
      ⟨hq, mem_univ x⟩)) V.contMDiff.contMDiffAt
  have he := hd.comp q (contMDiffAt_id.prodMk contMDiffAt_const)
  simpa only [Function.comp_def, id_eq, hV] using he.contMDiffWithinAt

/-- The actual information tensor is jointly smooth in interior time and sample. -/
theorem contMDiffOn_kernelInformationFiber_time_sample
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (x : M) :
    @ContMDiffOn ℝ _ (ℝ × E) _ _ (ModelProd ℝ H) _ (𝓘(ℝ).prod I) (ℝ × M) _ _
      (Tensor0SSpace 2 I x) (tensor0SSpaceNormedAddCommGroup 2 x)
      (tensor0SSpaceNormedSpace 2 x) (Tensor0SSpace 2 I x) _
      (𝓘(ℝ, Tensor0SSpace 2 I x)) (Tensor0SSpace 2 I x) _ (chartedSpaceSelf _) ∞
      (fun q : ℝ × M => kernelInformationFiber K s q.1 q.2 x) (Ioo s b ×ˢ univ) := by
  apply contMDiffOn_tensorFiber_of_eval
  intro slots
  have hk : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => K x q.1 q.2 s) (Ioo s b ×ˢ univ) :=
    hK.smooth.contMDiffOn.comp
      ((contMDiff_fst.prodMk contMDiff_const).prodMk
        (contMDiff_const.prodMk contMDiff_snd)).contMDiffOn
      (fun q hq => ⟨has, hq.1.1, hq.1.2.le⟩)
  have hd (i : Fin 2) := contMDiffOn_kernel_differential_time_sample hK has x (slots i)
  have hh := ((hd 0).mul (hd 1)).div₀ hk
    (fun q hq => (hK.positive s q.1 has hq.1.1 hq.1.2.le x q.2).ne')
  apply hh.congr
  intro q hq
  rw [← kernelInformationTensor_eq_fiber hK has hq.1.1 hq.1.2.le]
  have he : slots = vec2 (slots 0) (slots 1) := by
    ext i
    fin_cases i <;> rfl
  rw [he, kernelInformationTensor_apply]
  rfl

/-- The actual interior time derivative commutes with the fixed earlier-volume tensor integral. -/
theorem hasDerivAt_kernelInformationIntegral
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t < b)
    (x : M) :
    HasDerivAt (fun r => ∫ y, kernelInformationFiber (I := I) K s r y x ∂sliceVolume g s)
      (∫ y, deriv (fun r => kernelInformationFiber (I := I) K s r y x) t ∂sliceVolume g s) t := by
  exact DifferentialGeometry.Analysis.hasDerivAt_integral_of_contMDiffOn
    (J := I) (sliceVolume g s) isOpen_Ioo
    (fun q => kernelInformationFiber K s q.1 q.2 x)
    (contMDiffOn_kernelInformationFiber_time_sample hK has x) ⟨hst,htb⟩

/-- The genuine interior time derivative is integrable in the fixed earlier volume. -/
theorem integrable_kernelInformationFiber_time_derivative
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t < b)
    (x : M) :
    Integrable (fun y => deriv (fun r => kernelInformationFiber (I := I) K s r y x) t)
      (sliceVolume g s) := by
  have hk := contMDiffOn_kernelInformationFiber_time_sample hK has x
  have hd : Continuous (fun y => deriv (fun r => kernelInformationFiber (I := I) K s r y x) t) := by
    rw [continuous_iff_continuousAt]
    intro y
    have hs := ((hk.contMDiffAt (x := (t,y)) ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨⟨hst,htb⟩,mem_univ y⟩)).fderiv_fst (m := ∞) (by simp)).continuousAt.clm_apply
      (continuousAt_const (y := (1 : ℝ)))
    exact hs.comp (continuousAt_const.prodMk continuousAt_id)
  exact hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Evaluation of the actual tensor derivative agrees with differentiation of its quotient. -/
theorem kernelInformationFiber_deriv_apply
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t < b)
    (x y : M) (v w : TangentSpace I x) :
    deriv (fun r => kernelInformationFiber (I := I) K s r y x) t (vec2 v w) =
      deriv (fun r => mvfderiv (I := I) (fun z => K z r y s) x v *
        mvfderiv (I := I) (fun z => K z r y s) x w / K x r y s) t := by
  have hk := contMDiffOn_kernelInformationFiber_time_sample hK has x
  have hc := (hk.comp (contMDiffOn_id.prodMk contMDiffOn_const)
    (fun r hr => ⟨hr,mem_univ y⟩)).contDiffOn.contDiffAt (Ioo_mem_nhds hst htb)
  have hd := (tensor0SEvalCLM (I := I) (vec2 v w)).hasFDerivAt.comp_hasDerivAt t
    (hc.differentiableAt (by simp)).hasDerivAt
  change HasDerivAt (fun r => kernelInformationFiber (I := I) K s r y x (vec2 v w))
    (deriv (fun r => kernelInformationFiber (I := I) K s r y x) t (vec2 v w)) t at hd
  rw [← hd.deriv]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds hst htb] with r hr
  rw [← kernelInformationTensor_eq_fiber hK has hr.1 hr.2.le,
    kernelInformationTensor_apply]

/-- The canonical Ricci-corrected time derivative includes the Ricci action in both slots. -/
theorem kernelInformationIntegral_covariantTime_apply [I.Boundaryless]
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t < b)
    (x : M) (slots : Fin 2 → TangentSpace I x) :
    covariantTimeDerivWithin g (fun r => kernelInformationIntegral g K s r x) univ t slots =
      (∫ y, deriv (fun r => kernelInformationFiber (I := I) K s r y x) t slots ∂sliceVolume g s) +
      ∑ i : Fin 2, ∫ y, kernelInformationTensor hK has hst htb.le y x
        (Function.update slots i (ricciSharp (g t) x (slots i))) ∂sliceVolume g s := by
  have hd := hasDerivAt_kernelInformationIntegral hK has hst htb x
  let D := ∫ y, deriv (fun r => kernelInformationFiber (I := I) K s r y x) t ∂sliceVolume g s
  have hEval (V : Fin 2 → TangentSpace I x) :
      HasDerivWithinAt (fun r => kernelInformationIntegral g K s r x V) (D V) univ t := by
    exact ((tensor0SEvalCLM (I := I) V).hasFDerivAt.comp_hasDerivAt t hd).hasDerivWithinAt
  rw [covariantTimeDerivWithin_apply g _ D univ t uniqueDiffWithinAt_univ hEval]
  congr 1
  · exact (tensor0SEvalCLM (I := I) slots).integral_comp_comm
      (integrable_kernelInformationFiber_time_derivative hK has hst htb x) |>.symm
  · apply Finset.sum_congr rfl
    intro i _
    exact kernelInformationIntegral_apply hK has hst htb.le x _

/-- The actual integrated information heat equation, conditional on the same supplied kernel.
This is interior in later time; no terminal derivative or kernel existence is asserted. -/
theorem kernelInformationIntegral_heatOperator_apply [I.Boundaryless]
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t < b)
    (x : M) (v w : TangentSpace I x) :
    covariantTimeDerivWithin g (fun r => kernelInformationIntegral g K s r x) univ t (vec2 v w) -
      roughLap0SField (g t) (kernelInformationIntegralField hK has hst htb.le) x (vec2 v w) =
      -2 * ∫ y, K x t y s * RicciFlow.Geometry.Metric.tensorSquare (g t)
        (hessTensorAt (g t) (fun z => Real.log (K z t y s)) x) (vec2 v w) ∂sliceVolume g s := by
  let : SecondCountableTopology M := compactSecondCountable (I := I)
  let A := kernelInformationTensor hK has hst htb.le
  have hA := contMDiff_kernelInformationTensor hK has hst htb.le
  have hD := (tensor0SEvalCLM (I := I) (vec2 v w)).integrable_comp
    (integrable_kernelInformationFiber_time_derivative hK has hst htb x)
  change Integrable (fun y => deriv (fun r => kernelInformationFiber (I := I) K s r y x) t
    (vec2 v w)) (sliceVolume g s) at hD
  have hE (V : Fin 2 → TangentSpace I x) :=
    (tensor0SEvalCLM (I := I) V).integrable_comp
      (tensorFamily_integrable (J := I) A hA (sliceVolume g s) x)
  change ∀ V : Fin 2 → TangentSpace I x, Integrable (fun y => A y x V) (sliceVolume g s) at hE
  have hR := roughLap_tensorFamily_eval_integrable (J := I) A hA
    (sliceVolume g s) (g t) x (vec2 v w)
  have hL : roughLap0SField (g t) (kernelInformationIntegralField hK has hst htb.le) x (vec2 v w) =
      ∫ y, roughLap0SField (g t) (A y) x (vec2 v w) ∂sliceVolume g s :=
    roughLap_tensorFieldIntegral A hA (sliceVolume g s) (g t) x (vec2 v w)
  rw [kernelInformationIntegral_covariantTime_apply hK has hst htb, hL, Fin.sum_univ_two]
  have he0 : Function.update (vec2 v w) 0 (ricciSharp (g t) x (vec2 v w 0)) =
      vec2 (ricciSharp (g t) x v) w := by ext i; fin_cases i <;> simp [vec2]
  have he1 : Function.update (vec2 v w) 1 (ricciSharp (g t) x (vec2 v w 1)) =
      vec2 v (ricciSharp (g t) x w) := by ext i; fin_cases i <;> simp [vec2]
  rw [he0,he1]
  change (∫ y, deriv (fun r => kernelInformationFiber (I := I) K s r y x) t (vec2 v w)
      ∂sliceVolume g s) + ((∫ y, A y x (vec2 (ricciSharp (g t) x v) w) ∂sliceVolume g s) +
      (∫ y, A y x (vec2 v (ricciSharp (g t) x w)) ∂sliceVolume g s)) - _ = _
  have hS : Integrable (fun y => A y x (vec2 (ricciSharp (g t) x v) w) +
      A y x (vec2 v (ricciSharp (g t) x w))) (sliceVolume g s) := (hE _).add (hE _)
  have hT : Integrable (fun y => deriv (fun r => kernelInformationFiber (I := I) K s r y x) t
      (vec2 v w) + (A y x (vec2 (ricciSharp (g t) x v) w) +
      A y x (vec2 v (ricciSharp (g t) x w)))) (sliceVolume g s) := hD.add hS
  rw [← integral_add (hE _) (hE _), ← integral_add hD hS,
    ← integral_sub hT hR, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [kernelInformationFiber_deriv_apply hK has hst htb]
  have hp := kernelInformationTensor_heatOperator hK has hst htb x y v w
  dsimp only [A]
  linarith [hp]
end RicciFlow.Bamler.Score
