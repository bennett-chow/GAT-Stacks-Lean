/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimit
import RicciFlow.Bamler.MetricFlow.KernelFlowCompactnessExamples
import RicciFlow.Bamler.MetricFlow.RicciFlowConcentration
import RicciFlow.Bamler.MetricFlow.FutureTimeContinuity
import RicciFlow.Bamler.MetricFlow.ClosedSliceContinuity
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Analysis.Heat.Evolving.StationaryKernel
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat

/-! # The noncollapsed `𝔽`-limit setting is not empty

`NoncollapsedRFLimitNonemptyStatement` (some `NoncollapsedRFLimit 1 Y₀ τ₀ 1` exists), proved on
the constant sequence of the static round unit circle `S¹ ⊂ ℝ²` over `(-1, 0)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure.NonemptyWitness

instance factFinrankTwo : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨by simp⟩

/-- The unit circle `S¹ ⊂ ℝ²`, as a type without the subtype measurable structure. -/
def Circ : Type := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

instance : TopologicalSpace Circ := inferInstanceAs (TopologicalSpace (sphere _ _))
instance : ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circ :=
  inferInstanceAs
    (ChartedSpace (EuclideanSpace ℝ (Fin 1)) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
instance : IsManifold (𝓡 1) ∞ Circ :=
  inferInstanceAs (IsManifold (𝓡 1) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
instance : T2Space Circ := inferInstanceAs (T2Space (sphere _ _))
instance : CompactSpace Circ := inferInstanceAs (CompactSpace (sphere _ _))
instance : ConnectedSpace Circ :=
  isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      (0 : EuclideanSpace ℝ (Fin 2)) zero_le_one)

/-- The round metric of the circle. -/
def g₀ : SmoothRiemannianMetric (𝓡 1) Circ := DifferentialGeometry.Geometry.roundMetric (n := 1)

/-- The static flow. -/
def g : ℝ → SmoothRiemannianMetric (𝓡 1) Circ := fun _ => g₀

theorem ricciTensor_g₀ (x : Circ) (v w : TangentSpace (𝓡 1) x) :
    ricciTensor (I := 𝓡 1) g₀ x v w = 0 := by
  rw [ricciTensor_apply]
  have hz : ricciEndo (I := 𝓡 1) g₀ x v w = 0 := by
    apply LinearMap.ext
    intro z
    exact riemannOp_eq_zero_of_finrank_le_one
      (Geometry.Connection.LeviCivita g₀) (by simp) x z v w
  rw [hz, map_zero]

theorem locallySmoothOn_g (J : Set ℝ) : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J := by
  intro z _
  exact ⟨univ, univ_mem, fun p => g₀.inner p.2,
    (g₀.contMDiff.comp contMDiff_snd).contMDiffOn, fun _ _ _ => rfl⟩

theorem isRicciFlowOn_g (J : Set ℝ) : RicciFlow.Geometry.Flow.IsRicciFlowOn g J where
  metric_local_extension := locallySmoothOn_g J
  equation t _ x v w := by
    change HasDerivWithinAt (fun _ => g₀.inner x v w) (-2 * ricciTensor (I := 𝓡 1) g₀ x v w) J t
    rw [ricciTensor_g₀, mul_zero]
    exact hasDerivWithinAt_const _ _ _

/-- The closed-at-`0` window. -/
abbrev Jc : Set ℝ := Ioc (-1) 0

theorem limitTimes_one_subset : limitTimes 1 ⊆ Jc := fun t ht => by
  have h := ht.2
  rw [ENNReal.ofReal_lt_one] at h
  exact ⟨by linarith, ht.1.le⟩

/-- The kernel. -/
def K : KernelFunction Circ := intervalHeatKernel g ordConnected_Ioc (locallySmoothOn_g Jc)

theorem isKernelOn_Jc : IsEvolvingHeatKernelOn g Jc K :=
  isEvolvingHeatKernelOn_intervalHeatKernel g ordConnected_Ioc (locallySmoothOn_g Jc)

theorem isKernelOn : IsEvolvingHeatKernelOn g (limitTimes 1) K :=
  isKernelOn_Jc.mono limitTimes_one_subset

/-- The flow over the closed-at-`0` window. -/
abbrev Fc : MetricFlow.{0} Jc :=
  metricFlowOfRicciFlowOn ordConnected_Ioc (isRicciFlowOn_g Jc) isKernelOn_Jc

/-- The row flow. -/
abbrev F : MetricFlow.{0} (limitTimes 1) :=
  metricFlowOfRicciFlowOn (limitTimes_ordConnected 1) (isRicciFlowOn_g _) isKernelOn

/-- The base point. -/
def x₀ : Circ := Classical.choice inferInstance

private local instance : MeasurableSpace Circ := borel Circ
private local instance : BorelSpace Circ := ⟨rfl⟩

theorem zero_mem_Jc : (0 : ℝ) ∈ Jc := ⟨by norm_num, le_rfl⟩

/-- The conjugate heat kernel from `(x₀, 0)`. -/
def μ : F.ConjugateHeatFlow :=
  kernelFlowFrom Fc ⟨0, zero_mem_Jc⟩ x₀ limitTimes_one_subset fun _ hs => hs.1.le

/-! ## Vanishing variance of the row -/

/-- On a separable metric space, the real variance of a probability measure is the real part of
the extended variance, when the latter is finite. -/
theorem structureVariance_eq {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ProbabilityMeasure X)
    (h : MeasureTheory.metricVariance (ν : Measure X) ν ≠ ⊤) :
    RicciFlow.Bamler.Structure.metricVariance ν =
      (MeasureTheory.metricVariance (ν : Measure X) ν).toReal := by
  unfold RicciFlow.Bamler.Structure.metricVariance MeasureTheory.metricVariance
  have hm : Measurable fun p : X × X => edist p.1 p.2 ^ 2 := measurable_edist.pow_const 2
  have hG : Measurable fun x => ∫⁻ y, edist x y ^ 2 ∂(ν : Measure X) :=
    hm.lintegral_prod_right'
  have hin (x : X) : ∫ y, dist x y ^ 2 ∂(ν : Measure X) =
      (∫⁻ y, edist x y ^ 2 ∂(ν : Measure X)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun y => dist x y ^ 2)
      (Eventually.of_forall fun y => sq_nonneg (dist x y))
      (by fun_prop : Continuous fun y => dist x y ^ 2).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun y => ?_
    rw [edist_dist, ENNReal.ofReal_pow dist_nonneg]
  simp_rw [hin]
  exact integral_toReal hG.aemeasurable (ae_lt_top' hG.aemeasurable h)

/-- The concentration constant of the circle. -/
abbrev Hc : ℝ≥0 := bamlerHn (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))

theorem Fc_isHConcentrated : Fc.IsHConcentrated Hc :=
  isHConcentrated_metricFlowOfRicciFlowOn ordConnected_Ioc (isRicciFlowOn_g Jc) isKernelOn_Jc

theorem F_isHConcentrated : F.IsHConcentrated Hc :=
  isHConcentrated_metricFlowOfRicciFlowOn _ _ _

/-- `Var(ν_{x₀,0;t}) ≤ H |t|`. -/
theorem variance_le (t : limitTimes 1) :
    RicciFlow.Bamler.Structure.metricVariance (μ.probability t) ≤ (Hc : ℝ) * (0 - t) := by
  have hH := Fc_isHConcentrated ⟨t, limitTimes_one_subset t.2⟩ ⟨0, zero_mem_Jc⟩
    (show (t : ℝ) ≤ 0 from t.2.1.le) x₀ x₀
  have hH' : MeasureTheory.metricVariance (μ.probability t : Measure (F.Slice t))
      (μ.probability t) ≤ ENNReal.ofReal ((Hc : ℝ) * (0 - t)) := by
    calc _ ≤ _ := hH
      _ = _ := by
        have he : edist (show Fc.Slice ⟨0, zero_mem_Jc⟩ from x₀) x₀ = 0 := edist_self _
        rw [he]
        simp
  rw [structureVariance_eq _ (hH'.trans_lt ENNReal.ofReal_lt_top).ne]
  have hnn : 0 ≤ (Hc : ℝ) * (0 - t) := mul_nonneg Hc.2 (by linarith [t.2.1])
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hH'
  rwa [ENNReal.toReal_ofReal hnn] at h2

theorem variance_tendsto : Tendsto
    (fun t => RicciFlow.Bamler.Structure.metricVariance (μ.probability t))
    (comap Subtype.val (𝓝[<] (0 : ℝ))) (𝓝 0) := by
  have htime : Tendsto (fun t : limitTimes 1 => (t : ℝ)) (comap Subtype.val (𝓝[<] (0 : ℝ)))
      (𝓝 0) := tendsto_comap.mono_right nhdsWithin_le_nhds
  have hb : Tendsto (fun t : limitTimes 1 => (Hc : ℝ) * (0 - t))
      (comap Subtype.val (𝓝[<] (0 : ℝ))) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (0 : ℝ))).sub htime).const_mul (Hc : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun t => ?_)
    variance_le
  unfold RicciFlow.Bamler.Structure.metricVariance
  exact integral_nonneg fun _ => integral_nonneg fun _ => by positivity

/-! ## The uniform conjugate heat flow and future continuity -/

open DifferentialGeometry.Analysis.HeatEquation in
theorem K_symm {s t : ℝ} (hs : s ∈ Jc) (ht : t ∈ Jc) (hst : s < t) (x y : Circ) :
    K x t y s = K y t x s := by
  have hK : IsEvolvingHeatKernel (fun _ => g₀) s t K :=
    isKernelOn_Jc s t hst (ordConnected_Ioc.out hs ht)
  rw [hK.eq_heatKernel_of_stationary g₀ le_rfl hst le_rfl x y,
    hK.eq_heatKernel_of_stationary g₀ le_rfl hst le_rfl y x, heatKernel_symm]

theorem F_kernel_apply {s t : limitTimes 1} (hst : s < t) (x : Circ) {A : Set Circ}
    (hA : MeasurableSet[borel Circ] A) :
    F.kernel s t hst.le x A = ∫⁻ y in A, ENNReal.ofReal (K x t y s) ∂sliceVolume g s := by
  rw [metricFlowOfRicciFlowOn_kernel]
  change conjugateKernelMeasure g K t x s A = _
  rw [conjugateKernelMeasure_of_lt _ _ hst]
  exact withDensity_apply _ hA

theorem lintegral_K_row {s t : limitTimes 1} (hst : s < t) (y : Circ) :
    ∫⁻ x, ENNReal.ofReal (K y t x s) ∂sliceVolume g s = 1 := by
  have hp := (F.markov s t hst.le).isProbabilityMeasure y
  calc _ = ∫⁻ x in univ, ENNReal.ofReal (K y t x s) ∂sliceVolume g s := by
        rw [Measure.restrict_univ]
    _ = F.kernel s t hst.le y univ := (F_kernel_apply hst y MeasurableSet.univ).symm
    _ = 1 := hp.measure_univ

/-- The volume of the circle. -/
abbrev vol : Measure (RiemannianSlice g₀) := (sliceVolume g 0 : Measure Circ)

instance : IsFiniteMeasure vol :=
  Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₀

instance : NeZero vol :=
  ⟨Measure.measure_univ_ne_zero.mp
    ((Integral.Measure.riemannianVolumeMeasure_isOpenPosMeasure g₀).open_pos
      univ isOpen_univ univ_nonempty)⟩

/-- The normalized volume of the circle. -/
def unif : ProbabilityMeasure (RiemannianSlice g₀) := ⟨(vol univ)⁻¹ • vol, inferInstance⟩

theorem unif_variance_ne_top :
    MeasureTheory.metricVariance (unif : Measure (RiemannianSlice g₀)) unif ≠ ⊤ := by
  have hd : Metric.ediam (univ : Set (RiemannianSlice g₀)) ≠ ⊤ :=
    isCompact_univ.isBounded.ediam_ne_top
  refine ne_top_of_le_ne_top (ENNReal.pow_ne_top (n := 2) hd) ?_
  unfold MeasureTheory.metricVariance
  calc _ ≤ ∫⁻ _, ∫⁻ _, Metric.ediam (univ : Set (RiemannianSlice g₀)) ^ 2
          ∂(unif : Measure (RiemannianSlice g₀)) ∂(unif : Measure (RiemannianSlice g₀)) :=
        lintegral_mono fun x => lintegral_mono fun y => by
          gcongr
          exact Metric.edist_le_ediam_of_mem (mem_univ _) (mem_univ _)
    _ = _ := by simp

/-- The mixture of the kernel rows against the normalized volume is the normalized volume. -/
theorem unif_bind_apply {s t : limitTimes 1} (hlt : s < t)
    (hmeas : Measurable (Function.uncurry fun x y => K x t y s))
    (A : Set (RiemannianSlice g₀)) (hA : MeasurableSet A) :
    ((vol univ)⁻¹ • vol) A =
      ∫⁻ x, ∫⁻ y in A, ENNReal.ofReal (K x t y s) ∂vol ∂((vol univ)⁻¹ • vol) := by
  rw [lintegral_smul_measure, Measure.smul_apply, smul_eq_mul]
  congr 1
  have hm : Measurable (Function.uncurry fun (x : RiemannianSlice g₀) (y : RiemannianSlice g₀) =>
      ENNReal.ofReal (K x t y s)) := ENNReal.measurable_ofReal.comp hmeas
  rw [lintegral_lintegral_swap hm.aemeasurable, ← setLIntegral_one]
  refine setLIntegral_congr_fun hA fun y _ => ?_
  refine ((lintegral_congr fun x => ?_).trans (lintegral_K_row hlt y)).symm
  rw [K_symm (limitTimes_one_subset s.2) (limitTimes_one_subset t.2) hlt x y]

/-- **The normalized volume is a conjugate heat flow** of the static circle: the kernel is
symmetric and each row has unit mass. -/
def unifFlow : F.ConjugateHeatFlow where
  probability _ := unif
  reproduction s t hst := by
    rcases hst.lt_or_eq with hlt | heq
    · have hR := isReproducingDensity_of_forall_isEvolvingHeatKernel
        (g := g) (K := K) (J := limitTimes 1)
        (forall_isEvolvingHeatKernel_of_lt fun c hc d hd hcd =>
          isKernelOn c d hcd ((limitTimes_ordConnected 1).out hc hd))
      have hmeas := hR.measurable s s.2 t t.2 hlt
      ext A hA
      rw [Measure.bind_apply hA (F.kernel s t hst).measurable.aemeasurable]
      have hrow (x : F.Slice t) :
          F.kernel s t hst x A = ∫⁻ y in A, ENNReal.ofReal (K x t y s) ∂sliceVolume g s :=
        F_kernel_apply hlt x hA
      simp_rw [hrow]
      exact unif_bind_apply hlt hmeas A hA
    · subst heq
      rw [F.kernel_refl, Measure.id_comp]

theorem F_isFutureContinuous : F.IsFutureContinuous := by
  intro t₀
  rw [isFutureContinuousAt_iff_exists_local_conjugateHeatFlow F F_isHConcentrated t₀ one_pos
    (fun _ _ _ => ⟨x₀⟩)]
  intro P G
  refine ⟨P, subset_rfl, ⟨t₀.2, mem_Ici.mpr le_rfl⟩, ⟨1, one_pos, inter_subset_left⟩,
    (unifFlow.restrict F inter_subset_left).restrict G subset_rfl,
    fun _ => unif_variance_ne_top, ?_⟩
  exact continuousAt_const
    (y := (metricMeanDistance (unif : Measure (RiemannianSlice g₀)) unif).toReal)

/-! ## Constant-sequence convergence -/

/-- A family whose time sets and entries are all those of its limit converges to it, in the
trivial correspondence, on compact time-intervals. -/
theorem exists_convergesWithinOnCompacts_of_const {I : Option ℕ → Set ℝ} {L : Set ℝ}
    (hI : I = fun _ => L) (P : ∀ o, MetricFlowPair.{0} (I o))
    (hP : ∀ n, HEq (P (some n)) (P none)) :
    ∃ (C : MetricFlow.Correspondence.{0, 0} (fun o => (P o).flow) (P none).times) (J : Set ℝ),
      ConvergesWithinOnCompacts P C J := by
  subst hI
  obtain ⟨Q, rfl⟩ : ∃ Q, P = fun _ => Q :=
    ⟨P none, funext fun o => by
      cases o with
      | none => rfl
      | some n => exact eq_of_heq (hP n)⟩
  exact ⟨_, _, convergesWithinOnCompacts_const Q⟩

/-! ## The witness -/

/-- The constant sequence of the static circle with the conjugate heat kernel from `(x₀, 0)`. -/
def S : SmoothSeq 1 where
  M _ := Circ
  topology _ := inferInstance
  charted _ := inferInstance
  smooth _ := inferInstance
  t2 _ := inferInstance
  compact _ := inferInstance
  connected _ := inferInstance
  T _ := 1
  T_pos _ := one_pos
  g _ := g
  isRicciFlowOn _ := isRicciFlowOn_g _
  K _ := K
  isKernel _ := isKernelOn
  μ _ := μ
  variance_tendsto _ := variance_tendsto

end RicciFlow.Bamler.Structure.NonemptyWitness

namespace RicciFlow.Bamler.Structure

open NonemptyWitness in
/-- **The noncollapsed `𝔽`-limit setting is not empty**: the constant sequence of the static
round circle over `(-1, 0)`, with the conjugate heat kernel from a point at time `0`, converges
to its own support pair, with `τ₀ = 1/2` and `Y₀ = -𝒩(1/2)`. -/
theorem noncollapsedRFLimitNonempty : NoncollapsedRFLimitNonemptyStatement := by
  obtain ⟨C, J, hconv⟩ := exists_convergesWithinOnCompacts_of_const
    (I := fun o => o.elim (limitTimes 1) fun i => limitTimes (S.T i)) (L := limitTimes 1)
    (funext fun o => by cases o <;> rfl) (pairFamily S 1 (S.pair 0)) (fun _ => HEq.rfl)
  have hH := MetricFlow.IsHConcentrated.restrictSupport μ F_isHConcentrated
  rw [show Hc = bamlerHn 1 by simp [Hc]] at hH
  refine ⟨-(S.rowNash 0 (1 / 2)), 1 / 2, ⟨
    { toSmoothSeq := S
      Tinf_pos := one_pos
      T_tendsto := tendsto_const_nhds
      limit := S.pair 0
      fullyDefined := fun _ h => h
      futureContinuous := fun t => IsFutureContinuousAt.restrictCarriedSlices F
        (fun t => (μ.probability t : Measure (F.Slice t)).support)
        (fun _ => Measure.isClosed_support)
        (fun s t hst x => μ.ae_mem_support_of_lt s t hst x.val) t (F_isFutureContinuous t)
      hConcentrated := hH
      C := C
      J := J
      converges := hconv
      τ₀_pos := by norm_num
      τ₀_lt := fun _ => by
        change ENNReal.ofReal (1 / 2) < 1
        rw [ENNReal.ofReal_lt_one]
        norm_num
      noncollapsed := fun _ => by
        rw [neg_neg]
        exact le_rfl }⟩⟩

end RicciFlow.Bamler.Structure
