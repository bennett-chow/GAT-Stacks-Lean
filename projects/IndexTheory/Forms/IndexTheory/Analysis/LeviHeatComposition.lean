import IndexTheory.Analysis.LeviHeatIndexScale

/-!
# Two-time composition of the heat operators

`P_{t+s} = P_s ∘ P_t` on `L²` for `s, t > 0`, `t + s < T/2`: the kernel identity `levi_comp`, carried to
the Euclidean fibre and to `L²` (two-kernel versions of `kApplyCLM_comp` and `tk_comp`).
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace

namespace IndexTheory

namespace KernelOp

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {k₁ k₂ k₃ : X → X → (F →L[ℝ] F)}

/-- Two-kernel composition at the level of bounded continuous representatives. -/
theorem kApplyCLM_comp₂ (hk₁ : Continuous fun p : X × X => k₁ p.1 p.2)
    (hk₂ : Continuous fun p : X × X => k₂ p.1 p.2) (hk₃ : Continuous fun p : X × X => k₃ p.1 p.2)
    (hcomp : ∀ x z, k₃ x z = ∫ y, (k₁ x y).comp (k₂ y z) ∂μ) (f : Lp F 2 μ) :
    kApplyCLM μ hk₁ (kernelOp μ hk₂ f) = kApplyCLM μ hk₃ f := by
  ext x
  rw [kApplyCLM_apply, kApplyCLM_apply]
  have h1 : ∫ y, k₁ x y (kernelOp μ hk₂ f y) ∂μ = ∫ y, k₁ x y (∫ z, k₂ y z (f z) ∂μ) ∂μ :=
    integral_congr_ae ((kernelOp_ae μ hk₂ f).mono fun y hy => by beta_reduce at hy ⊢; rw [hy])
  have hf1 : Integrable (fun z => ‖f z‖) μ := ((Lp.memLp f).integrable (by norm_num)).norm
  have hint : Integrable (fun p : X × X => k₁ x p.1 (k₂ p.1 p.2 (f p.2))) (μ.prod μ) := by
    have hprod : Integrable (fun p : X × X => (1 : ℝ) * ‖f p.2‖) (μ.prod μ) :=
      (integrable_const (1 : ℝ)).mul_prod hf1
    have hev : Continuous fun q : ((F →L[ℝ] F) × (F →L[ℝ] F)) × F => q.1.1 (q.1.2 q.2) :=
      continuous_fst.fst.clm_apply (continuous_fst.snd.clm_apply continuous_snd)
    have hmeas : AEStronglyMeasurable (fun p : X × X => k₁ x p.1 (k₂ p.1 p.2 (f p.2)))
        (μ.prod μ) :=
      hev.comp_aestronglyMeasurable
        ((((hk₁.comp (continuous_const.prodMk continuous_fst :
          Continuous fun p : X × X => (x, p.1))).aestronglyMeasurable).prodMk
          hk₂.aestronglyMeasurable).prodMk (Lp.aestronglyMeasurable f).comp_snd)
    refine Integrable.mono' (hprod.const_mul (kBound hk₁ * kBound hk₂)) hmeas
      (Eventually.of_forall fun p => ?_)
    calc ‖k₁ x p.1 (k₂ p.1 p.2 (f p.2))‖ ≤ kBound hk₁ * (kBound hk₂ * ‖f p.2‖) :=
          ((k₁ x p.1).le_opNorm _).trans (mul_le_mul (norm_le_kBound hk₁ _ _)
            (((k₂ p.1 p.2).le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_le_kBound hk₂ _ _)
              (norm_nonneg _))) (norm_nonneg _) (kBound_nonneg hk₁))
      _ = kBound hk₁ * kBound hk₂ * (1 * ‖f p.2‖) := by ring
  rw [h1]
  have h2 : ∀ y, k₁ x y (∫ z, k₂ y z (f z) ∂μ) = ∫ z, k₁ x y (k₂ y z (f z)) ∂μ := fun y =>
    ((k₁ x y).integral_comp_comm (integrable_kernel_apply μ hk₂ f y)).symm
  simp only [h2]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  beta_reduce
  have hφ : Continuous fun y => (k₁ x y).comp (k₂ y z) :=
    (hk₁.comp (continuous_const.prodMk continuous_id : Continuous fun y : X => (x, y))).clm_comp
      (hk₂.comp (continuous_id.prodMk continuous_const : Continuous fun y : X => (y, z)))
  rw [hcomp x z, ContinuousLinearMap.integral_apply (integrable_of_continuous_clm μ hφ)]
  rfl

/-- `T₃ = T₁ ∘ T₂` when `k₃ = k₁ ∘ k₂` as kernels. -/
theorem kernelOp_comp₂ (hk₁ : Continuous fun p : X × X => k₁ p.1 p.2)
    (hk₂ : Continuous fun p : X × X => k₂ p.1 p.2) (hk₃ : Continuous fun p : X × X => k₃ p.1 p.2)
    (hcomp : ∀ x z, k₃ x z = ∫ y, (k₁ x y).comp (k₂ y z) ∂μ) :
    kernelOp μ hk₃ = (kernelOp μ hk₁).comp (kernelOp μ hk₂) := by
  ext1 f
  change BoundedContinuousFunction.toLp (E := F) 2 μ ℝ (kApplyCLM μ hk₃ f) =
    BoundedContinuousFunction.toLp (E := F) 2 μ ℝ (kApplyCLM μ hk₁ (kernelOp μ hk₂ f))
  rw [kApplyCLM_comp₂ μ hk₁ hk₂ hk₃ hcomp]

end KernelOp

namespace FibreTransport

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : PosPairing P)
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Two-kernel composition is preserved by the transport. -/
theorem tk_comp₂ {E₁ E₂ E₃ : X → X → (V →L[ℝ] V)} (hE₁ : Continuous fun p : X × X => E₁ p.1 p.2)
    (hE₂ : Continuous fun p : X × X => E₂ p.1 p.2)
    (hcomp : ∀ x z, E₃ x z = ∫ y, (E₁ x y).comp (E₂ y z) ∂μ) (x z : X) :
    tk hP E₃ x z = ∫ y, (tk hP E₁ x y).comp (tk hP E₂ y z) ∂μ := by
  have hc1 : Continuous fun y => (E₁ x y).comp (E₂ y z) :=
    (hE₁.comp (continuous_const.prodMk continuous_id : Continuous fun y : X => (x, y))).clm_comp
      (hE₂.comp (continuous_id.prodMk continuous_const : Continuous fun y : X => (y, z)))
  have hc2 : Continuous fun y => (tk hP E₁ x y).comp (tk hP E₂ y z) :=
    ((continuous_tk hP hE₁).comp (continuous_const.prodMk continuous_id :
      Continuous fun y : X => (x, y))).clm_comp
      ((continuous_tk hP hE₂).comp (continuous_id.prodMk continuous_const :
        Continuous fun y : X => (y, z)))
  ext1 u
  rw [ContinuousLinearMap.integral_apply (integrable_of_continuous'' μ hc2) u, tk_apply, hcomp,
    ContinuousLinearMap.integral_apply (integrable_of_continuous'' μ hc1),
    ← (B hP x).integral_comp_comm ((integrable_of_continuous'' μ hc1).apply_continuousLinearMap _)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ContinuousLinearMap.comp_apply, tk_apply, Binv_B]

end FibreTransport

namespace LeviL2

open FibreTransport

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : PosPairing P) {Q R QL R' RL : ℝ → X → X → (V →L[ℝ] V)}
  {T A a β A' : ℝ} {S : Set ((X →ᵇ V) × (X →ᵇ V))}

/-- **Two-time composition**: `P_{t+s} = P_s ∘ P_t` for `s, t > 0`, `t + s < T/2`. -/
theorem heatOp_add (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hts : t + s < T / 2) (h1 : t ∈ Ioo 0 T) (h2 : s ∈ Ioo 0 T) (h3 : t + s ∈ Ioo 0 T) :
    heatOp μ hP H h3 = (heatOp μ hP H h2).comp (heatOp μ hP H h1) :=
  KernelOp.kernelOp_comp₂ μ _ _ _ (tk_comp₂ hP μ (continuous_levi μ H h2) (continuous_levi μ H h1)
    (fun x z => levi_comp μ H D hP ht hs hts x z))

end LeviL2

end IndexTheory
