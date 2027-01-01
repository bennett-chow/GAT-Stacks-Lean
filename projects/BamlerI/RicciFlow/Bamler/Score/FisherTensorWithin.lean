/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.FisherTensorEvolution
import RicciFlow.Bundle.PartialMfderiv.Parameter
import RicciFlow.Analysis.Integration.SmoothParameterDerivativeWithin
import RicciFlow.Geometry.Operator.CovariantTensor.HeatInformationWithin

/-! # Actual terminal-inclusive Fisher tensor evolution -/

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
/-- The actual later-pole differential is smooth within positive later time, including the
  terminal time. -/
theorem contMDiffOn_kernel_differential_time_sample_Ioc
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (x : M) (v : TangentSpace I x) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => mvfderiv (I := I) (fun z => K z q.1 q.2 s) x v)
      (Ioc s b ×ˢ univ) := by
  obtain ⟨V,hV⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x v
  have hf : ContMDiffOn ((𝓘(ℝ).prod I).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × M) × M => K q.2 q.1.1 q.1.2 s) ((Ioc s b ×ˢ univ) ×ˢ univ) :=
    hK.smooth.contMDiffOn.comp
      (((contMDiff_fst.fst.prodMk contMDiff_snd).prodMk
        (contMDiff_const.prodMk contMDiff_fst.snd)).contMDiffOn)
      (fun q hq => ⟨has, hq.1.1.1, hq.1.1.2⟩)
  intro q hq
  have hd := RicciFlow.Bundle.Parameter.contMDiffWithinAt_partial_mvfderiv_apply
    (IP := 𝓘(ℝ).prod I) (F := fun q : (ℝ × M) × M => K q.2 q.1.1 q.1.2 s)
    isOpen_univ hq (mem_univ x) (hf (q,x) ⟨hq,mem_univ x⟩) V.contMDiff.contMDiffAt
  have hm : MapsTo (fun p : ℝ × M => (p,x)) (Ioc s b ×ˢ univ)
      ((Ioc s b ×ˢ univ) ×ˢ univ) := fun p hp => ⟨hp,mem_univ x⟩
  have he := hd.comp q (contMDiffWithinAt_id.prodMk contMDiffWithinAt_const) hm
  simpa only [Function.comp_def, id_eq, hV] using he


/-- The actual information tensor is jointly smooth within positive later time, including the
  endpoint. -/
theorem contMDiffOn_kernelInformationFiber_time_sample_Ioc
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (x : M) :
    @ContMDiffOn ℝ _ (ℝ × E) _ _ (ModelProd ℝ H) _ (𝓘(ℝ).prod I) (ℝ × M) _ _
      (Tensor0SSpace 2 I x) (tensor0SSpaceNormedAddCommGroup 2 x)
      (tensor0SSpaceNormedSpace 2 x) (Tensor0SSpace 2 I x) _
      (𝓘(ℝ, Tensor0SSpace 2 I x)) (Tensor0SSpace 2 I x) _ (chartedSpaceSelf _) ∞
      (fun q : ℝ × M => kernelInformationFiber K s q.1 q.2 x) (Ioc s b ×ˢ univ) := by
  apply contMDiffOn_tensorFiber_of_eval
  intro slots
  have hk : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => K x q.1 q.2 s) (Ioc s b ×ˢ univ) :=
    hK.smooth.contMDiffOn.comp
      ((contMDiff_fst.prodMk contMDiff_const).prodMk
        (contMDiff_const.prodMk contMDiff_snd)).contMDiffOn
      (fun q hq => ⟨has, hq.1.1, hq.1.2⟩)
  have hd (i : Fin 2) := contMDiffOn_kernel_differential_time_sample_Ioc hK has x (slots i)
  have hh := ((hd 0).mul (hd 1)).div₀ hk
    (fun q hq => (hK.positive s q.1 has hq.1.1 hq.1.2 x q.2).ne')
  apply hh.congr
  intro q hq
  rw [← kernelInformationTensor_eq_fiber hK has hq.1.1 hq.1.2]
  have he : slots = vec2 (slots 0) (slots 1) := by
    ext i
    fin_cases i <;> rfl
  rw [he, kernelInformationTensor_apply]
  rfl


/-- Conditional pointwise matrix heat equation supplied by the canonical kernel.
All smoothness, positivity and scalar evolution premises come from the same hK.
The Ricci action is in both slots; the square uses the actual later metric. The time derivative
is within the closed slab, including its terminal endpoint. -/
theorem kernelInformationTensor_heatOperatorWithin [I.Boundaryless]
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x y : M) (v w : TangentSpace I x) :
    derivWithin (fun r => mvfderiv (I := I) (fun z => K z r y s) x v *
        mvfderiv (I := I) (fun z => K z r y s) x w / K x r y s) (Icc s b) t +
      kernelInformationTensor hK has hst htb y x (vec2 (ricciSharp (g t) x v) w) +
      kernelInformationTensor hK has hst htb y x (vec2 v (ricciSharp (g t) x w)) -
      roughLap0SField (g t) (kernelInformationTensor hK has hst htb y) x (vec2 v w) =
      -2 * K x t y s * RicciFlow.Geometry.Metric.tensorSquare (g t)
        (hessTensorAt (g t) (fun z => Real.log (K z t y s)) x) (vec2 v w) := by
  have hF : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => K q.2 q.1 y s) (Ioc s b ×ˢ univ) :=
    hK.smooth.contMDiffOn.comp
      (contMDiffOn_id.prodMk (contMDiffOn_const.prodMk contMDiffOn_const))
      (fun q hq => ⟨has, hq.1.1, hq.1.2⟩)
  have hacc : Ioc s b ⊆ closure (interior (Ioc s b)) := by
    rw [interior_Ioc, closure_Ioo (hst.trans_le htb).ne]
    exact Ioc_subset_Icc_self
  have heq : Ioc s b =ᶠ[𝓝 t] Icc s b := by
    filter_upwards [Ioi_mem_nhds hst] with r hr
    exact propext ⟨fun h => ⟨h.1.le,h.2⟩,fun h => ⟨hr,h.2⟩⟩
  rw [← derivWithin_congr_set (f := fun r => mvfderiv (I := I) (fun z => K z r y s) x v *
    mvfderiv (I := I) (fun z => K z r y s) x w / K x r y s) heq]
  exact heat_information_tensor_ricci_corrected_within (uniqueDiffOn_Ioc s b) hacc
    ⟨hst,htb⟩ (g t) hF
    ((hK.smooth.contMDiff_spatial has hst htb).comp
      (contMDiff_id.prodMk (contMDiff_const (c := y))))
    (fun z => hK.positive s t has hst htb z y)
    (fun z => (hK.forward s t has hst htb z y).mono Ioc_subset_Icc_self) x v w

/-- The information tensor derivative commutes with its actual fixed earlier-volume integral,
with all derivatives taken within the closed kernel slab, including terminal time. -/
theorem hasDerivWithinAt_kernelInformationIntegral
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) :
    HasDerivWithinAt (fun r => ∫ y, kernelInformationFiber (I := I) K s r y x ∂sliceVolume g s)
      (∫ y, derivWithin (fun r => kernelInformationFiber (I := I) K s r y x) (Icc s b) t
        ∂sliceVolume g s) (Icc s b) t := by
  exact RicciFlow.Analysis.hasDerivWithinAt_integral_of_contMDiffOn_Ioc
    (I := I) (sliceVolume g s) _
    (contMDiffOn_kernelInformationFiber_time_sample_Ioc hK has x) hst htb

private theorem Ioc_eventuallyEq_Icc_at (hst : s < t) : Ioc s b =ᶠ[𝓝 t] Icc s b := by
  filter_upwards [Ioi_mem_nhds hst] with r hr
  exact propext ⟨fun h => ⟨h.1.le,h.2⟩,fun h => ⟨hr,h.2⟩⟩

/-- The actual within-time derivative of the information tensor is integrable, including b. -/
theorem integrable_kernelInformationFiber_time_derivativeWithin
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) :
    Integrable (fun y => derivWithin (fun r => kernelInformationFiber (I := I) K s r y x)
      (Icc s b) t) (sliceVolume g s) := by
  have hk := contMDiffOn_kernelInformationFiber_time_sample_Ioc hK has x
  have hd := RicciFlow.Analysis.contMDiffOn_derivWithin_time (uniqueDiffOn_Ioc s b) hk
  have hc : Continuous (fun y => derivWithin (fun r => kernelInformationFiber (I := I) K s r y x)
      (Ioc s b) t) := by
    apply continuousOn_univ.mp
    exact hd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun y hy => ⟨⟨hst,htb⟩,hy⟩)
  have he (y : M) := derivWithin_congr_set
    (f := fun r => kernelInformationFiber (I := I) K s r y x) (Ioc_eventuallyEq_Icc_at (b := b) hst)
  apply (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
  filter_upwards with y
  exact he y

/-- Actual tensor evaluation commutes with the within-time derivative of its scalar quotient. -/
theorem kernelInformationFiber_derivWithin_apply
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x y : M) (v w : TangentSpace I x) :
    derivWithin (fun r => kernelInformationFiber (I := I) K s r y x) (Icc s b) t (vec2 v w) =
      derivWithin (fun r => mvfderiv (I := I) (fun z => K z r y s) x v *
        mvfderiv (I := I) (fun z => K z r y s) x w / K x r y s) (Icc s b) t := by
  have hk := contMDiffOn_kernelInformationFiber_time_sample_Ioc hK has x
  have hc := (hk.comp (contMDiffOn_id.prodMk contMDiffOn_const)
    (fun r hr => ⟨hr,mem_univ y⟩)).contDiffOn
  have hn : Ioc s b ∈ 𝓝[Icc s b] t := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst),self_mem_nhdsWithin]
      with r hr hrab
    exact ⟨hr,hrab.2⟩
  have hf := (hc.differentiableOn (by simp) t ⟨hst,htb⟩).mono_of_mem_nhdsWithin hn
  have hd := (tensor0SEvalCLM (I := I) (vec2 v w)).hasFDerivAt.comp_hasDerivWithinAt t
    hf.hasDerivWithinAt
  change HasDerivWithinAt (fun r => kernelInformationFiber (I := I) K s r y x (vec2 v w))
    (derivWithin (fun r => kernelInformationFiber (I := I) K s r y x) (Icc s b) t (vec2 v w))
      (Icc s b) t at hd
  rw [← hd.derivWithin (uniqueDiffOn_Icc (hst.trans_le htb) t ⟨hst.le,htb⟩)]
  apply Filter.EventuallyEq.derivWithin_eq_of_mem (s := Icc s b) (x := t) _ ⟨hst.le,htb⟩
  filter_upwards [hn] with r hr
  rw [← kernelInformationTensor_eq_fiber hK has hr.1 hr.2,
    kernelInformationTensor_apply]
/-- The canonical Ricci-corrected time derivative includes the Ricci action in both slots. -/
theorem kernelInformationIntegral_covariantTimeWithin_apply [I.Boundaryless]
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) (slots : Fin 2 → TangentSpace I x) :
    covariantTimeDerivWithin g (fun r => kernelInformationIntegral g K s r x) (Icc s b) t slots =
      (∫ y, derivWithin (fun r => kernelInformationFiber (I := I) K s r y x) (Icc s b) t
        slots ∂sliceVolume g s) +
      ∑ i : Fin 2, ∫ y, kernelInformationTensor hK has hst htb y x
        (Function.update slots i (ricciSharp (g t) x (slots i))) ∂sliceVolume g s := by
  have hd := hasDerivWithinAt_kernelInformationIntegral hK has hst htb x
  let D := ∫ y, derivWithin (fun r => kernelInformationFiber (I := I) K s r y x) (Icc s b) t
    ∂sliceVolume g s
  have hEval (V : Fin 2 → TangentSpace I x) :
      HasDerivWithinAt (fun r => kernelInformationIntegral g K s r x V) (D V) (Icc s b) t := by
    exact ((tensor0SEvalCLM (I := I) V).hasFDerivAt.comp_hasDerivWithinAt t hd)
  rw [covariantTimeDerivWithin_apply g _ D (Icc s b) t (uniqueDiffOn_Icc (hst.trans_le htb) t
    ⟨hst.le,htb⟩) hEval]
  congr 1
  · exact (tensor0SEvalCLM (I := I) slots).integral_comp_comm
      (integrable_kernelInformationFiber_time_derivativeWithin hK has hst htb x) |>.symm
  · apply Finset.sum_congr rfl
    intro i _
    exact kernelInformationIntegral_apply hK has hst htb x _

/-- The actual integrated information heat equation, conditional on the same supplied kernel.
The time derivative is within the closed kernel slab and includes its terminal endpoint. -/
theorem kernelInformationIntegral_heatOperatorWithin_apply [I.Boundaryless]
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) (v w : TangentSpace I x) :
    covariantTimeDerivWithin g (fun r => kernelInformationIntegral g K s r x) (Icc s b) t
      (vec2 v w) -
      roughLap0SField (g t) (kernelInformationIntegralField hK has hst htb) x (vec2 v w) =
      -2 * ∫ y, K x t y s * RicciFlow.Geometry.Metric.tensorSquare (g t)
        (hessTensorAt (g t) (fun z => Real.log (K z t y s)) x) (vec2 v w) ∂sliceVolume g s := by
  let : SecondCountableTopology M := by
    let : SecondCountableTopology H := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  let A := kernelInformationTensor hK has hst htb
  have hA := contMDiff_kernelInformationTensor hK has hst htb
  have hD := (tensor0SEvalCLM (I := I) (vec2 v w)).integrable_comp
    (integrable_kernelInformationFiber_time_derivativeWithin hK has hst htb x)
  change Integrable (fun y => derivWithin (fun r => kernelInformationFiber (I := I) K s r y
    x) (Icc s b) t
    (vec2 v w)) (sliceVolume g s) at hD
  have hE (V : Fin 2 → TangentSpace I x) :=
    (tensor0SEvalCLM (I := I) V).integrable_comp
      (tensorFamily_integrable (J := I) A hA (sliceVolume g s) x)
  change ∀ V : Fin 2 → TangentSpace I x, Integrable (fun y => A y x V) (sliceVolume g s) at hE
  have hR := roughLap_tensorFamily_eval_integrable (J := I) A hA
    (sliceVolume g s) (g t) x (vec2 v w)
  have hL : roughLap0SField (g t) (kernelInformationIntegralField hK has hst htb) x (vec2 v w) =
      ∫ y, roughLap0SField (g t) (A y) x (vec2 v w) ∂sliceVolume g s :=
    roughLap_tensorFieldIntegral A hA (sliceVolume g s) (g t) x (vec2 v w)
  rw [kernelInformationIntegral_covariantTimeWithin_apply hK has hst htb, hL, Fin.sum_univ_two]
  have he0 : Function.update (vec2 v w) 0 (ricciSharp (g t) x (vec2 v w 0)) =
      vec2 (ricciSharp (g t) x v) w := by ext i; fin_cases i <;> simp [vec2]
  have he1 : Function.update (vec2 v w) 1 (ricciSharp (g t) x (vec2 v w 1)) =
      vec2 v (ricciSharp (g t) x w) := by ext i; fin_cases i <;> simp [vec2]
  rw [he0,he1]
  change (∫ y, derivWithin (fun r => kernelInformationFiber (I := I) K s r y x) (Icc s b) t
    (vec2 v w)
      ∂sliceVolume g s) + ((∫ y, A y x (vec2 (ricciSharp (g t) x v) w) ∂sliceVolume g s) +
      (∫ y, A y x (vec2 v (ricciSharp (g t) x w)) ∂sliceVolume g s)) - _ = _
  have hS : Integrable (fun y => A y x (vec2 (ricciSharp (g t) x v) w) +
      A y x (vec2 v (ricciSharp (g t) x w))) (sliceVolume g s) := (hE _).add (hE _)
  have hT : Integrable (fun y => derivWithin (fun r => kernelInformationFiber (I := I) K s r
    y x) (Icc s b) t
      (vec2 v w) + (A y x (vec2 (ricciSharp (g t) x v) w) +
      A y x (vec2 v (ricciSharp (g t) x w)))) (sliceVolume g s) := hD.add hS
  rw [← integral_add (hE _) (hE _), ← integral_add hD hS,
    ← integral_sub hT hR, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [kernelInformationFiber_derivWithin_apply hK has hst htb]
  have hp := kernelInformationTensor_heatOperatorWithin hK has hst htb x y v w
  dsimp only [A]
  linarith [hp]
end RicciFlow.Bamler.Score
