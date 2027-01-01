/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitNonempty
import DifferentialGeometry.Geometry.Metric.Quotient
import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! # The noncollapsed `𝔽`-limit setting with `T_∞ = ∞` is not empty in every dimension

`noncollapsedRFLimitNonempty_top n`: for every `n ≠ 0` some `NoncollapsedRFLimit n Y₀ τ₀ ⊤`
exists. The witness is the constant sequence of the static flat torus `Tⁿ = ℝⁿ / ℤⁿ` over
`(-∞, 0)`, with the conjugate heat kernel based at a point at time `0`.

* `FlatTorus`: `ℤⁿ` acts on `ℝⁿ` by translations, freely, properly discontinuously and smoothly;
  the orbit space `Torus n` is a compact connected smooth `n`-manifold, the Euclidean metric
  descends to `torusMetric` (`descendedMetric`), and `torusMetric` is Ricci flat
  (`ricciTensor_localPull` along the covering and `euclideanMetric_ricciTensor`).
* `NonemptyTopWitness`: the pattern of `noncollapsedRFLimitNonempty` (the static round circle
  over `(-1, 0)`), for any compact connected Ricci-flat `n`-manifold, over `(-∞, 0)`, with the
  kernel built on `(-∞, 0]`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure.FlatTorus

/-- The lattice `ℤⁿ`, as a multiplicative group. -/
abbrev Lat (n : ℕ) : Type := Multiplicative (Fin n → ℤ)

variable {n : ℕ}

/-- The lattice vector of `γ ∈ ℤⁿ` in `ℝⁿ`. -/
def latVec (γ : Lat n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => ((Multiplicative.toAdd γ i : ℤ) : ℝ)

theorem latVec_apply (γ : Lat n) (i : Fin n) :
    latVec γ i = ((Multiplicative.toAdd γ i : ℤ) : ℝ) := rfl

theorem latVec_mul (γ δ : Lat n) : latVec (γ * δ) = latVec γ + latVec δ := by
  ext i
  simp [latVec_apply]

theorem latVec_one : latVec (1 : Lat n) = 0 := by
  ext i
  simp [latVec_apply]

/-- `ℤⁿ` acts on `ℝⁿ` by translations. -/
instance : MulAction (Lat n) (EuclideanSpace ℝ (Fin n)) where
  smul γ x := latVec γ + x
  one_smul x := by
    change latVec 1 + x = x
    rw [latVec_one, zero_add]
  mul_smul γ δ x := by
    change latVec (γ * δ) + x = latVec γ + (latVec δ + x)
    rw [latVec_mul, add_assoc]

theorem smul_def (γ : Lat n) (x : EuclideanSpace ℝ (Fin n)) : γ • x = latVec γ + x := rfl

theorem finite_norm_latVec_le (R : ℝ) : {γ : Lat n | ‖latVec γ‖ ≤ R}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge R
  have hfin : (Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ)) : Set (Fin n → ℤ)).Finite :=
    finite_Icc _ _
  refine (hfin.preimage Multiplicative.toAdd.injective.injOn).subset ?_
  intro γ hγ
  have hi (i : Fin n) : |((Multiplicative.toAdd γ i : ℤ) : ℝ)| ≤ N := by
    have h := PiLp.norm_apply_le (latVec γ) i
    rw [latVec_apply, Real.norm_eq_abs] at h
    exact h.trans (hγ.trans hN)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := (abs_le.mp (hi i)).1
    exact_mod_cast this
  · have := (abs_le.mp (hi i)).2
    exact_mod_cast this

instance : ProperlyDiscontinuousSMul (Lat n) (EuclideanSpace ℝ (Fin n)) := by
  refine ⟨fun {K L} hK hL => ?_⟩
  obtain ⟨R, hR⟩ :=
    (hK.isBounded.union hL.isBounded).subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  refine (finite_norm_latVec_le (R + R)).subset ?_
  rintro γ ⟨_, ⟨k, hk, rfl⟩, hl⟩
  have hk' : ‖k‖ ≤ R := mem_closedBall_zero_iff.mp (hR (Or.inl hk))
  have hl' : ‖latVec γ + k‖ ≤ R := mem_closedBall_zero_iff.mp (hR (Or.inr hl))
  change ‖latVec γ‖ ≤ R + R
  calc ‖latVec γ‖ = ‖(latVec γ + k) - k‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖latVec γ + k‖ + ‖k‖ := norm_sub_le _ _
    _ ≤ R + R := by linarith

instance : ContinuousConstSMul (Lat n) (EuclideanSpace ℝ (Fin n)) :=
  ⟨fun _ => continuous_const.add continuous_id⟩

theorem latVec_eq_zero {γ : Lat n} (h : latVec γ = 0) : γ = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  have := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h
  simp only [latVec_apply, PiLp.zero_apply, Int.cast_eq_zero] at this
  simpa using this

instance : IsCancelSMul (Lat n) (EuclideanSpace ℝ (Fin n)) where
  right_cancel' a b x h := by
    rw [smul_def, smul_def] at h
    have h1 : latVec (b⁻¹ * a) = 0 := by
      have h2 : latVec (b⁻¹ * b) = 0 := by rw [inv_mul_cancel, latVec_one]
      rw [latVec_mul] at h2 ⊢
      rw [add_right_cancel h]
      exact h2
    rw [← mul_inv_cancel_left b a, latVec_eq_zero h1, mul_one]

instance : ContMDiffConstSMul (𝓡 n) ∞ (Lat n) (EuclideanSpace ℝ (Fin n)) :=
  ⟨fun _ => contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)⟩

/-- **The flat torus `Tⁿ = ℝⁿ / ℤⁿ`.** -/
abbrev Torus (n : ℕ) : Type := MulAction.orbitRel.Quotient (Lat n) (EuclideanSpace ℝ (Fin n))

instance : CompactSpace (Torus n) := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := WithLp.toLp 2 '' Icc 0 1
  have hK : IsCompact K := isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  refine ⟨?_⟩
  have himage : (Quotient.mk _ '' K : Set (Torus n)) = univ := by
    refine eq_univ_of_forall fun q => ?_
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    let γ : Lat n := Multiplicative.ofAdd fun i => -⌊x i⌋
    refine ⟨γ • x, ⟨fun i => x i - ⌊x i⌋, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩, ?_⟩
    · exact sub_nonneg.mpr (Int.floor_le _)
    · exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le
    · ext i
      simp only [smul_def, latVec_apply, γ, PiLp.add_apply, toAdd_ofAdd, Int.cast_neg]
      ring
    · exact Quotient.sound ⟨γ, rfl⟩
  rw [← himage]
  exact hK.image continuous_quotient_mk'

/-- The Euclidean metric of `ℝⁿ`. -/
abbrev euc (n : ℕ) : SmoothRiemannianMetric (𝓡 n) (EuclideanSpace ℝ (Fin n)) :=
  DifferentialGeometry.euclideanMetric

theorem euc_invariant (γ : Lat n) :
    Diffeomorph.pullbackMetric (euc n) (MulAction.smulDiffeomorph (n := ∞) (𝓡 n) γ) =
      euc n := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hfun : ((MulAction.smulDiffeomorph (n := ∞) (𝓡 n) γ) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = fun y => latVec γ + y := rfl
  have hder : mfderiv (𝓡 n) (𝓡 n) (MulAction.smulDiffeomorph (n := ∞) (𝓡 n) γ) x =
      ContinuousLinearMap.id ℝ _ := by
    rw [mfderiv_eq_fderiv, hfun]
    exact ((hasFDerivAt_id x).const_add _).fderiv
  rw [Diffeomorph.pullbackMetric_inner, hder]
  rfl

/-- **The flat metric of the torus**, descended from the Euclidean metric. -/
def torusMetric (n : ℕ) : SmoothRiemannianMetric (𝓡 n) (Torus n) :=
  descendedMetric (euc n) Quotient.mk''
    (MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul (n := ∞) (𝓡 n))
    Quotient.mk''_surjective (metricFiberCompatible_quotientMk_of_invariant (euc n) euc_invariant)

/-- **The flat torus is Ricci flat.** -/
theorem ricciTensor_torusMetric (q : Torus n) (v w : TangentSpace (𝓡 n) q) :
    ricciTensor (I := 𝓡 n) (torusMetric n) q v w = 0 := by
  have hπ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞
      (Quotient.mk'' : EuclideanSpace ℝ (Fin n) → Torus n) :=
    MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul (n := ∞) (𝓡 n)
  obtain ⟨p, rfl⟩ := Quotient.mk''_surjective q
  let e := hπ.mfderivToContinuousLinearEquiv (by simp) p
  obtain ⟨V, rfl⟩ := e.surjective v
  obtain ⟨W, rfl⟩ := e.surjective w
  have hV : e V = mfderiv (𝓡 n) (𝓡 n) Quotient.mk'' p V :=
    congrArg (fun L => L V) (hπ.mfderivToContinuousLinearEquiv_coe (by simp) p)
  have hW : e W = mfderiv (𝓡 n) (𝓡 n) Quotient.mk'' p W :=
    congrArg (fun L => L W) (hπ.mfderivToContinuousLinearEquiv_coe (by simp) p)
  rw [hV, hW, ← ricciTensor_localPull (torusMetric n) Quotient.mk'' hπ p V W]
  unfold torusMetric
  rw [localPullMetric_descendedMetric]
  exact DifferentialGeometry.Geometry.euclideanMetric_ricciTensor p V W

end RicciFlow.Bamler.Structure.FlatTorus

namespace RicciFlow.Bamler.Structure.NonemptyTopWitness

open NonemptyWitness (structureVariance_eq exists_convergesWithinOnCompacts_of_const)

/-- **A compact connected Ricci-flat `n`-manifold**, the input of the static witness. -/
structure RicciFlatModel (n : ℕ) [NeZero n] where
  /-- The manifold. -/
  M : Type
  /-- Its topology. -/
  [topology : TopologicalSpace M]
  /-- Its charts, modelled on `ℝⁿ`. -/
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  /-- It is smooth. -/
  [smooth : IsManifold (𝓡 n) ∞ M]
  /-- It is Hausdorff. -/
  [t2 : T2Space M]
  /-- It is compact. -/
  [compact : CompactSpace M]
  /-- It is connected. -/
  [connected : ConnectedSpace M]
  /-- The metric. -/
  g₀ : SmoothRiemannianMetric (𝓡 n) M
  /-- It is Ricci flat. -/
  ricci : ∀ (x : M) (v w : TangentSpace (𝓡 n) x), ricciTensor (I := 𝓡 n) g₀ x v w = 0

attribute [instance] RicciFlatModel.topology RicciFlatModel.charted RicciFlatModel.smooth
  RicciFlatModel.t2 RicciFlatModel.compact RicciFlatModel.connected

variable {n : ℕ} [NeZero n] (W : RicciFlatModel n)

/-- The static flow. -/
def g : ℝ → SmoothRiemannianMetric (𝓡 n) W.M := fun _ => W.g₀

theorem locallySmoothOn_g (J : Set ℝ) :
    RicciFlow.Geometry.Metric.Family.LocallySmoothOn (g W) J := by
  intro z _
  exact ⟨univ, univ_mem, fun p => W.g₀.inner p.2,
    (W.g₀.contMDiff.comp contMDiff_snd).contMDiffOn, fun _ _ _ => rfl⟩

theorem isRicciFlowOn_g (J : Set ℝ) : RicciFlow.Geometry.Flow.IsRicciFlowOn (g W) J where
  metric_local_extension := locallySmoothOn_g W J
  equation t _ x v w := by
    change HasDerivWithinAt (fun _ => W.g₀.inner x v w)
      (-2 * ricciTensor (I := 𝓡 n) W.g₀ x v w) J t
    rw [W.ricci, mul_zero]
    exact hasDerivWithinAt_const _ _ _

/-- The closed-at-`0` window `(-∞, 0]`. -/
abbrev Jc : Set ℝ := Iic 0

theorem limitTimes_top_subset : limitTimes ⊤ ⊆ Jc := fun _ ht => ht.1.le

/-- The kernel. -/
def K : KernelFunction W.M := intervalHeatKernel (g W) ordConnected_Iic (locallySmoothOn_g W Jc)

theorem isKernelOn_Jc : IsEvolvingHeatKernelOn (g W) Jc (K W) :=
  isEvolvingHeatKernelOn_intervalHeatKernel (g W) ordConnected_Iic (locallySmoothOn_g W Jc)

theorem isKernelOn : IsEvolvingHeatKernelOn (g W) (limitTimes ⊤) (K W) :=
  (isKernelOn_Jc W).mono limitTimes_top_subset

/-- The flow over the closed-at-`0` window. -/
abbrev Fc : MetricFlow.{0} Jc :=
  metricFlowOfRicciFlowOn ordConnected_Iic (isRicciFlowOn_g W Jc) (isKernelOn_Jc W)

/-- The row flow over `(-∞, 0)`. -/
abbrev F : MetricFlow.{0} (limitTimes ⊤) :=
  metricFlowOfRicciFlowOn (limitTimes_ordConnected ⊤) (isRicciFlowOn_g W _) (isKernelOn W)

/-- The base point. -/
def x₀ : W.M := Classical.choice inferInstance

/-- The Borel σ-algebra of the model. -/
local instance measurableSpaceM : MeasurableSpace W.M := borel W.M
local instance borelSpaceM : BorelSpace W.M := ⟨rfl⟩

theorem zero_mem_Jc : (0 : ℝ) ∈ Jc := mem_Iic.mpr le_rfl

/-- The conjugate heat kernel from `(x₀, 0)`. -/
def μ : (F W).ConjugateHeatFlow :=
  kernelFlowFrom (Fc W) ⟨0, zero_mem_Jc⟩ (x₀ W) limitTimes_top_subset fun _ hs => hs.1.le

/-! ## Vanishing variance of the row -/

/-- The concentration constant. -/
abbrev Hc : ℝ≥0 := bamlerHn (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))

theorem Fc_isHConcentrated : (Fc W).IsHConcentrated (Hc (n := n)) :=
  isHConcentrated_metricFlowOfRicciFlowOn ordConnected_Iic (isRicciFlowOn_g W Jc)
    (isKernelOn_Jc W)

theorem F_isHConcentrated : (F W).IsHConcentrated (Hc (n := n)) :=
  isHConcentrated_metricFlowOfRicciFlowOn _ _ _

/-- `Var(ν_{x₀,0;t}) ≤ H |t|`. -/
theorem variance_le (t : limitTimes ⊤) :
    RicciFlow.Bamler.Structure.metricVariance ((μ W).probability t) ≤
      (Hc (n := n) : ℝ) * (0 - t) := by
  have hH := Fc_isHConcentrated W ⟨t, limitTimes_top_subset t.2⟩ ⟨0, zero_mem_Jc⟩
    (show (t : ℝ) ≤ 0 from t.2.1.le) (x₀ W) (x₀ W)
  have hH' : MeasureTheory.metricVariance ((μ W).probability t : Measure ((F W).Slice t))
      ((μ W).probability t) ≤ ENNReal.ofReal ((Hc (n := n) : ℝ) * (0 - t)) := by
    calc _ ≤ _ := hH
      _ = _ := by
        have he : edist (show (Fc W).Slice ⟨0, zero_mem_Jc⟩ from x₀ W) (x₀ W) = 0 :=
          edist_self _
        rw [he]
        simp
  rw [structureVariance_eq _ (hH'.trans_lt ENNReal.ofReal_lt_top).ne]
  have hnn : 0 ≤ (Hc (n := n) : ℝ) * (0 - t) := mul_nonneg (Hc (n := n)).2 (by linarith [t.2.1])
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hH'
  rwa [ENNReal.toReal_ofReal hnn] at h2

theorem variance_tendsto : Tendsto
    (fun t => RicciFlow.Bamler.Structure.metricVariance ((μ W).probability t))
    (comap Subtype.val (𝓝[<] (0 : ℝ))) (𝓝 0) := by
  have htime : Tendsto (fun t : limitTimes ⊤ => (t : ℝ)) (comap Subtype.val (𝓝[<] (0 : ℝ)))
      (𝓝 0) := tendsto_comap.mono_right nhdsWithin_le_nhds
  have hb : Tendsto (fun t : limitTimes ⊤ => (Hc (n := n) : ℝ) * (0 - t))
      (comap Subtype.val (𝓝[<] (0 : ℝ))) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (0 : ℝ))).sub htime).const_mul (Hc (n := n) : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun t => ?_)
    (variance_le W)
  unfold RicciFlow.Bamler.Structure.metricVariance
  exact integral_nonneg fun _ => integral_nonneg fun _ => by positivity

/-! ## The uniform conjugate heat flow and future continuity -/

open DifferentialGeometry.Analysis.HeatEquation in
theorem K_symm {s t : ℝ} (hs : s ∈ Jc) (ht : t ∈ Jc) (hst : s < t) (x y : W.M) :
    K W x t y s = K W y t x s := by
  have hK : IsEvolvingHeatKernel (fun _ => W.g₀) s t (K W) :=
    isKernelOn_Jc W s t hst (ordConnected_Iic.out hs ht)
  rw [hK.eq_heatKernel_of_stationary W.g₀ le_rfl hst le_rfl x y,
    hK.eq_heatKernel_of_stationary W.g₀ le_rfl hst le_rfl y x, heatKernel_symm]

theorem F_kernel_apply {s t : limitTimes ⊤} (hst : s < t) (x : W.M) {A : Set W.M}
    (hA : MeasurableSet[borel W.M] A) :
    (F W).kernel s t hst.le x A =
      ∫⁻ y in A, ENNReal.ofReal (K W x t y s) ∂sliceVolume (g W) s := by
  rw [metricFlowOfRicciFlowOn_kernel]
  change conjugateKernelMeasure (g W) (K W) t x s A = _
  rw [conjugateKernelMeasure_of_lt _ _ hst]
  exact withDensity_apply _ hA

theorem lintegral_K_row {s t : limitTimes ⊤} (hst : s < t) (y : W.M) :
    ∫⁻ x, ENNReal.ofReal (K W y t x s) ∂sliceVolume (g W) s = 1 := by
  have hp := ((F W).markov s t hst.le).isProbabilityMeasure y
  calc _ = ∫⁻ x in univ, ENNReal.ofReal (K W y t x s) ∂sliceVolume (g W) s := by
        rw [Measure.restrict_univ]
    _ = (F W).kernel s t hst.le y univ := (F_kernel_apply W hst y MeasurableSet.univ).symm
    _ = 1 := hp.measure_univ

/-- The volume of the model. -/
abbrev vol : Measure (RiemannianSlice W.g₀) := (sliceVolume (g W) 0 : Measure W.M)

instance : IsFiniteMeasure (vol W) :=
  Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace W.g₀

instance : NeZero (vol W) :=
  ⟨Measure.measure_univ_ne_zero.mp
    ((Integral.Measure.riemannianVolumeMeasure_isOpenPosMeasure W.g₀).open_pos
      univ isOpen_univ univ_nonempty)⟩

/-- The normalized volume. -/
def unif : ProbabilityMeasure (RiemannianSlice W.g₀) :=
  ⟨((vol W) univ)⁻¹ • vol W, inferInstance⟩

theorem unif_variance_ne_top :
    MeasureTheory.metricVariance (unif W : Measure (RiemannianSlice W.g₀)) (unif W) ≠ ⊤ := by
  have hd : Metric.ediam (univ : Set (RiemannianSlice W.g₀)) ≠ ⊤ :=
    isCompact_univ.isBounded.ediam_ne_top
  refine ne_top_of_le_ne_top (ENNReal.pow_ne_top (n := 2) hd) ?_
  unfold MeasureTheory.metricVariance
  calc _ ≤ ∫⁻ _, ∫⁻ _, Metric.ediam (univ : Set (RiemannianSlice W.g₀)) ^ 2
          ∂(unif W : Measure (RiemannianSlice W.g₀))
          ∂(unif W : Measure (RiemannianSlice W.g₀)) :=
        lintegral_mono fun x => lintegral_mono fun y => by
          gcongr
          exact Metric.edist_le_ediam_of_mem (mem_univ _) (mem_univ _)
    _ = _ := by simp

/-- The mixture of the kernel rows against the normalized volume is the normalized volume. -/
theorem unif_bind_apply {s t : limitTimes ⊤} (hlt : s < t)
    (hmeas : Measurable (Function.uncurry fun x y => K W x t y s))
    (A : Set (RiemannianSlice W.g₀)) (hA : MeasurableSet A) :
    (((vol W) univ)⁻¹ • vol W) A =
      ∫⁻ x, ∫⁻ y in A, ENNReal.ofReal (K W x t y s) ∂(vol W) ∂(((vol W) univ)⁻¹ • vol W) := by
  rw [lintegral_smul_measure, Measure.smul_apply, smul_eq_mul]
  congr 1
  have hm : Measurable (Function.uncurry fun (x : RiemannianSlice W.g₀)
      (y : RiemannianSlice W.g₀) => ENNReal.ofReal (K W x t y s)) :=
    ENNReal.measurable_ofReal.comp hmeas
  rw [lintegral_lintegral_swap hm.aemeasurable, ← setLIntegral_one]
  refine setLIntegral_congr_fun hA fun y _ => ?_
  refine ((lintegral_congr fun x => ?_).trans (lintegral_K_row W hlt y)).symm
  rw [K_symm W (limitTimes_top_subset s.2) (limitTimes_top_subset t.2) hlt x y]

/-- **The normalized volume is a conjugate heat flow** of the static flow: the kernel is
symmetric and each row has unit mass. -/
def unifFlow : (F W).ConjugateHeatFlow where
  probability _ := unif W
  reproduction s t hst := by
    rcases hst.lt_or_eq with hlt | heq
    · have hR := isReproducingDensity_of_forall_isEvolvingHeatKernel
        (g := g W) (K := K W) (J := limitTimes ⊤)
        (forall_isEvolvingHeatKernel_of_lt fun c hc d hd hcd =>
          isKernelOn W c d hcd ((limitTimes_ordConnected ⊤).out hc hd))
      have hmeas := hR.measurable s s.2 t t.2 hlt
      ext A hA
      rw [Measure.bind_apply hA ((F W).kernel s t hst).measurable.aemeasurable]
      have hrow (x : (F W).Slice t) : (F W).kernel s t hst x A =
          ∫⁻ y in A, ENNReal.ofReal (K W x t y s) ∂sliceVolume (g W) s :=
        F_kernel_apply W hlt x hA
      simp_rw [hrow]
      exact unif_bind_apply W hlt hmeas A hA
    · subst heq
      rw [(F W).kernel_refl, Measure.id_comp]

theorem F_isFutureContinuous : (F W).IsFutureContinuous := by
  intro t₀
  rw [isFutureContinuousAt_iff_exists_local_conjugateHeatFlow (F W) (F_isHConcentrated W) t₀
    one_pos (fun _ _ _ => ⟨x₀ W⟩)]
  intro P G
  refine ⟨P, subset_rfl, ⟨t₀.2, mem_Ici.mpr le_rfl⟩, ⟨1, one_pos, inter_subset_left⟩,
    ((unifFlow W).restrict (F W) inter_subset_left).restrict G subset_rfl,
    fun _ => unif_variance_ne_top W, ?_⟩
  exact continuousAt_const
    (y := (metricMeanDistance (unif W : Measure (RiemannianSlice W.g₀)) (unif W)).toReal)

/-! ## The witness -/

/-- The constant sequence of the static model over `(-∞, 0)`, with the conjugate heat kernel
from `(x₀, 0)`. -/
def S : SmoothSeq n where
  M _ := W.M
  topology _ := inferInstance
  charted _ := inferInstance
  smooth _ := inferInstance
  t2 _ := inferInstance
  compact _ := inferInstance
  connected _ := inferInstance
  T _ := ⊤
  T_pos _ := (by simp)
  g _ := g W
  isRicciFlowOn _ := isRicciFlowOn_g W _
  K _ := K W
  isKernel _ := isKernelOn W
  μ _ := μ W
  variance_tendsto _ := variance_tendsto W

/-- **The static witness**: the constant sequence of a compact connected Ricci-flat manifold
over `(-∞, 0)` converges to its own support pair, with `τ₀ = 1/2` and `Y₀ = -𝒩(1/2)`. -/
theorem nonempty_of_model (W : RicciFlatModel n) :
    ∃ Y₀ τ₀ : ℝ, Nonempty (NoncollapsedRFLimit n Y₀ τ₀ ⊤) := by
  obtain ⟨C, J, hconv⟩ := exists_convergesWithinOnCompacts_of_const
    (I := fun o => o.elim (limitTimes ⊤) fun i => limitTimes ((S W).T i)) (L := limitTimes ⊤)
    (funext fun o => by cases o <;> rfl) (pairFamily (S W) ⊤ ((S W).pair 0))
    (fun _ => HEq.rfl)
  have hH := MetricFlow.IsHConcentrated.restrictSupport (μ W) (F_isHConcentrated W)
  rw [show Hc (n := n) = bamlerHn n by simp [Hc]] at hH
  refine ⟨-((S W).rowNash 0 (1 / 2)), 1 / 2, ⟨
    { toSmoothSeq := S W
      Tinf_pos := (by simp)
      T_tendsto := tendsto_const_nhds
      limit := (S W).pair 0
      fullyDefined := fun _ h => h
      futureContinuous := fun t => IsFutureContinuousAt.restrictCarriedSlices (F W)
        (fun t => ((μ W).probability t : Measure ((F W).Slice t)).support)
        (fun _ => Measure.isClosed_support)
        (fun s t hst x => (μ W).ae_mem_support_of_lt s t hst x.val) t
        (F_isFutureContinuous W t)
      hConcentrated := hH
      C := C
      J := J
      converges := hconv
      τ₀_pos := by norm_num
      τ₀_lt := fun _ => ENNReal.ofReal_lt_top
      noncollapsed := fun _ => (neg_neg _).le }⟩⟩

end RicciFlow.Bamler.Structure.NonemptyTopWitness

namespace RicciFlow.Bamler.Structure

/-- The flat torus `Tⁿ` as a compact connected Ricci-flat model. -/
def FlatTorus.model (n : ℕ) [NeZero n] : NonemptyTopWitness.RicciFlatModel n where
  M := FlatTorus.Torus n
  g₀ := FlatTorus.torusMetric n
  ricci := FlatTorus.ricciTensor_torusMetric

/-- **The noncollapsed `𝔽`-limit setting with `T_∞ = ∞` is not empty in every dimension**: the
constant sequence of the static flat torus `Tⁿ = ℝⁿ / ℤⁿ` over `(-∞, 0)`, with the conjugate
heat kernel from a point at time `0`, converges to its own support pair over `(-∞, 0)`. -/
theorem noncollapsedRFLimitNonempty_top (n : ℕ) [NeZero n] :
    ∃ Y₀ τ₀ : ℝ, Nonempty (NoncollapsedRFLimit n Y₀ τ₀ ⊤) :=
  NonemptyTopWitness.nonempty_of_model (FlatTorus.model n)

/-- **The case `n = 4`** of `noncollapsedRFLimitNonempty_top`. -/
theorem noncollapsedRFLimitNonempty_top_four :
    ∃ Y₀ τ₀ : ℝ, Nonempty (NoncollapsedRFLimit 4 Y₀ τ₀ ⊤) :=
  noncollapsedRFLimitNonempty_top 4

end RicciFlow.Bamler.Structure
