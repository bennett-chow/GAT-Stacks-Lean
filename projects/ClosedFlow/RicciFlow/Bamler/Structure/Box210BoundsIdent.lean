/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210Bounds
import RicciFlow.Bamler.Structure.NashSupportRowIdentityBox210
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSetting

/-! # The rows' entropy integrand is the smooth Nash potential (`Box210BoundsRowIdentStatement`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Subsection 15.1 (l.4531–4539), as in
`box210RowNash` (`NashSupportRowIdentityBox210.lean`), at the level of the integrand.

* `nashBaseBounds_of_regularChart`: in one admissible chart at `s = 𝔱(z) - τ` whose slice map
  is onto, on a compact chart manifold, with `φ_s^* ν_{z;s} = k dg'_s`, `k > 0` continuous,
  bounds `-log k - (n/2) log 4πτ ≥ -B` and `∫ e^{(-log k - (n/2) log 4πτ)/2} k dg' ≤ B` give
  `NashBaseBounds`: the regular slice is everything, the intrinsic kernel is `k`
  (`eq_regularPartHeatKernel_of_comap_eq_withDensity_of_leftAccumulation`), and `ν_{z;s}` is
  the image of `k dg'` under the slice map.
* `nashBaseBounds_restrictSupport_of_regularChart`: the same on a restricted support pair,
  through an ambient chart.
* `box210BoundsRowIdent`: **`Box210BoundsRowIdentStatement`**, with the identity chart of the
  row.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open _root_.Bamler _root_.Bamler.SmoothFlow _root_.Bamler.MetricFlow _root_.Bamler.MetricFlowPair
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal
universe u

namespace RicciFlow.Bamler.Structure

variable {I : Set ℝ} {F : _root_.Bamler.MetricFlow.{u} I}

attribute [local instance] borelOf

/-- **`NashBaseBounds` read in one admissible chart.** -/
theorem nashBaseBounds_of_regularChart (hI : I.OrdConnected) (n : ℕ) (z : F.SpaceTime)
    {τ : ℝ} (hτ : 0 < τ) (hs : (z.time : ℝ) - τ ∈ I)
    (hacc : IsLeftAccumulationTime I ((z.time : ℝ) - τ)) (φ : F.RegularChart)
    (hsφ : (z.time : ℝ) - τ ∈ φ.openTimes)
    (hsurj : Function.Surjective (φ.slice ⟨_, hsφ.1⟩)) (hcpt : CompactSpace φ.Carrier)
    {k : φ.Carrier → ℝ} (hk : Continuous k) (hpos : ∀ p, 0 < k p)
    (hdens : Measure.comap (φ.slice ⟨_, hsφ.1⟩)
        (F.kernel ⟨_, hs⟩ z.time (sub_le_self _ hτ.le) z.point) =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric ((z.time : ℝ) - τ))).withDensity
        fun p => ENNReal.ofReal (k p)) (B : ℝ)
    (hlow : ∀ p, -B ≤ -Real.log (k p) - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ))
    (hint : ∫ p, Real.exp ((-Real.log (k p) - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)) / 2)
        ∂(riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier
          (φ.metric ((z.time : ℝ) - τ))).withDensity (fun p => ENNReal.ofReal (k p)) ≤ B) :
    NashBaseBounds F n z τ ⟨hτ, hs⟩ B := by
  have := hcpt
  have hlt : (z.time : ℝ) - τ < z.time := sub_lt_self _ hτ
  have hR : regularSlice F ⟨_, hs⟩ = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨p, rfl⟩ := hsurj y
    exact φ.isRegularPoint (p, ⟨_, hsφ.1⟩) hsφ.2
  set ν := F.kernel ⟨_, hs⟩ z.time (sub_le_self _ hτ.le) z.point with hνdef
  have hbase : nashBaseMeasure F z τ ⟨hτ, hs⟩ = ν := by
    unfold nashBaseMeasure
    rw [hR, Measure.restrict_univ]
  have hE : MeasurableEmbedding (φ.slice ⟨_, hsφ.1⟩) :=
    φ.measurableEmbedding_slice_of_leftAccumulation ⟨_, hsφ.1⟩ hacc
  have hmap : ν = (Measure.comap (φ.slice ⟨_, hsφ.1⟩) ν).map (φ.slice ⟨_, hsφ.1⟩) := by
    rw [hE.map_comap, hsurj.range_eq, Measure.restrict_univ]
  have hprob : IsProbabilityMeasure (Measure.comap (φ.slice ⟨_, hsφ.1⟩) ν) := by
    constructor
    have h1 : ν univ = 1 := measure_univ
    rw [hmap, Measure.map_apply hE.measurable MeasurableSet.univ, preimage_univ] at h1
    exact h1
  have hker : ∀ p, F.regularPartHeatKernel z (φ.toSpaceTime (p, ⟨_, hsφ.1⟩)) = k p := fun p =>
    (eq_regularPartHeatKernel_of_comap_eq_withDensity_of_leftAccumulation hI φ z hsφ hlt hacc
      hk (fun p => (hpos p).le) hdens p).symm
  have hcomp : ∀ p, nashIntegrand F n z τ ⟨hτ, hs⟩ (φ.slice ⟨_, hsφ.1⟩ p) =
      -Real.log (k p) - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) := by
    intro p
    rw [← hker p]
    rfl
  have hcont : Continuous fun p =>
      Real.exp ((-Real.log (k p) - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)) / 2) := by
    have hlog : Continuous fun p => Real.log (k p) := hk.log fun p => (hpos p).ne'
    fun_prop
  have hintc : Integrable (fun p =>
      Real.exp ((-Real.log (k p) - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)) / 2))
      (Measure.comap (φ.slice ⟨_, hsφ.1⟩) ν) :=
    have := (borelSpace_borelOf φ.Carrier).opensMeasurable
    hcont.integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have hfun : (fun p => Real.exp (nashIntegrand F n z τ ⟨hτ, hs⟩ (φ.slice ⟨_, hsφ.1⟩ p) / 2)) =
      fun p => Real.exp ((-Real.log (k p) - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)) / 2) := by
    funext p
    rw [hcomp p]
  unfold NashBaseBounds
  rw [hbase]
  refine ⟨Eventually.of_forall fun y => ?_, ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := hsurj y
    rw [hcomp p]
    exact hlow p
  · rw [hmap, hE.integrable_map_iff]
    change Integrable (fun p => Real.exp (nashIntegrand F n z τ ⟨hτ, hs⟩
      (φ.slice ⟨_, hsφ.1⟩ p) / 2)) _
    rw [hfun]
    exact hintc
  · rw [hmap, hE.integral_map]
    change ∫ p, Real.exp (nashIntegrand F n z τ ⟨hτ, hs⟩ (φ.slice ⟨_, hsφ.1⟩ p) / 2)
      ∂(Measure.comap (φ.slice ⟨_, hsφ.1⟩) ν) ≤ B
    rw [hfun, hdens]
    exact hint

section Support

variable {D X J : Set ℝ} {F₀ : _root_.Bamler.MetricFlow.{u} D}

/-- **`NashBaseBounds` on a support pair through an ambient chart**, under the hypotheses of
`limitPointedNash_restrictSupport_eq_of_regularChart`. -/
theorem nashBaseBounds_restrictSupport_of_regularChart (μ : F₀.ConjugateHeatFlow)
    (hX : X ⊆ D) (hXo : X.OrdConnected) (hJX : J ⊆ X)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set X))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t)
    (hfull : ∀ t : J, (μ.probability ⟨t, hX (hJX t.2)⟩ :
      Measure (F₀.Slice ⟨t, hX (hJX t.2)⟩)).support = univ)
    (c : (F₀.restrict (hJX.trans hX)).RegularChart) (n : ℕ)
    (z : ((ofConjugateHeatFlowSupport μ).flow.restrict hX).SpaceTime) {τ : ℝ} (hτ : 0 < τ)
    (hs : (z.time : ℝ) - τ ∈ X) (hacc : IsLeftAccumulationTime X ((z.time : ℝ) - τ))
    (hsc : (z.time : ℝ) - τ ∈ c.times) (hcn : c.times ∈ 𝓝[X] ((z.time : ℝ) - τ))
    (hsurj : Function.Surjective (c.slice ⟨_, hsc⟩)) (hcpt : CompactSpace c.Carrier)
    {k : c.Carrier → ℝ} (hk : Continuous k) (hpos : ∀ p, 0 < k p)
    (hdens : Measure.comap (c.slice ⟨_, hsc⟩)
        (F₀.kernel ⟨_, hX hs⟩ ⟨z.time, hX z.time.2⟩ (sub_le_self _ hτ.le) z.point.val) =
      (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric ((z.time : ℝ) - τ))).withDensity
        fun p => ENNReal.ofReal (k p)) (B : ℝ)
    (hlow : ∀ p, -B ≤ -Real.log (k p) - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ))
    (hint : ∫ p, Real.exp ((-Real.log (k p) - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)) / 2)
        ∂(riemannianVolumeMeasure (𝓡 c.dim) c.Carrier
          (c.metric ((z.time : ℝ) - τ))).withDensity (fun p => ENNReal.ofReal (k p)) ≤ B) :
    NashBaseBounds ((ofConjugateHeatFlowSupport μ).flow.restrict hX) n z τ ⟨hτ, hs⟩ B := by
  let iso := ofConjugateHeatFlowSupportFlowIsometry μ (hJX.trans hX) hfull
  let c' : (((ofConjugateHeatFlowSupport μ).flow.restrict hX).restrict hJX).RegularChart :=
    c.mapFlowIsometry iso.symm
  let ψ : ((ofConjugateHeatFlowSupport μ).flow.restrict hX).RegularChart :=
    c'.liftTimeRestrictionOfLeftAccumulation hopen hleft
  have hsψ : (z.time : ℝ) - τ ∈ ψ.openTimes := ⟨hsc, hcn⟩
  let e := (iso.symm.slice ⟨_, c.times_subset hsc⟩).toHomeomorph.toMeasurableEquiv
  have hsurjψ : Function.Surjective (ψ.slice ⟨_, hsψ.1⟩) :=
    (iso.symm.slice ⟨_, c.times_subset hsc⟩).surjective.comp hsurj
  refine nashBaseBounds_of_regularChart hXo n z hτ hs hacc ψ hsψ hsurjψ hcpt hk hpos ?_ B
    hlow hint
  have hmapk := μ.restrictSupport_map_kernel ⟨_, hX hs⟩ ⟨z.time, hX z.time.2⟩
    (sub_le_self _ hτ.le) z.point
  have hcomp := Measure.comap_comap
    (fun A hA => (c.measurableEmbedding_slice_of_sigmaCompact hsc).measurableSet_image.mpr hA)
    e.injective (fun A hA => e.measurableSet_image.mpr hA)
    (((ofConjugateHeatFlowSupport μ).flow.restrict hX).kernel ⟨_, hs⟩ z.time
      (sub_le_self _ hτ.le) z.point)
  refine hcomp.symm.trans ?_
  refine (congrArg (Measure.comap (c.slice ⟨_, hsc⟩)) (MeasurableEquiv.map_symm e).symm).trans ?_
  exact (congrArg (Measure.comap (c.slice ⟨_, hsc⟩)) hmapk).trans hdens

end Support

section Euclidean

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {K : KernelFunction M} {D X : Set ℝ}

private theorem neZero_finrank_euclideanSpace_bnd :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

attribute [local instance] neZero_finrank_euclideanSpace_bnd

/-- **`NashBaseBounds` on `ℝⁿ`-modelled support rows from the smooth bounds**, under the
hypotheses of `limitPointedNash_restrictSupport_eq_pointedNashEntropy`. -/
theorem nashBaseBounds_restrictSupport_of_kernelPotential (hD : D.OrdConnected)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g D) (hK : IsEvolvingHeatKernelOn g D K)
    (μ : (metricFlowOfRicciFlowOn hD hflow hK).ConjugateHeatFlow) (hX : X ⊆ D)
    (hXo : X.OrdConnected) {T : ℝ}
    (hfull : ∀ t : D, (t : ℝ) < T → (μ.probability t :
      Measure ((metricFlowOfRicciFlowOn hD hflow hK).Slice t)).support = univ)
    (z : ((ofConjugateHeatFlowSupport μ).flow.restrict hX).SpaceTime) (hzT : (z.time : ℝ) ≤ T)
    {τ : ℝ} (hτ : 0 < τ) (hs : (z.time : ℝ) - τ ∈ X)
    (hbelow : ∃ s₀ ∈ X, s₀ < (z.time : ℝ) - τ) (B : ℝ)
    (hlow : ∀ y, -B ≤ kernelPotential g K ((z.time : ℝ) - τ) z.time z.point.val y)
    (hint : ∫ y, Real.exp (kernelPotential g K ((z.time : ℝ) - τ) z.time z.point.val y / 2)
        ∂conjugateKernelMeasure g K z.time z.point.val ((z.time : ℝ) - τ) ≤ B) :
    NashBaseBounds ((ofConjugateHeatFlowSupport μ).flow.restrict hX) n z τ ⟨hτ, hs⟩ B := by
  obtain ⟨s₀, hs₀, hs₀s⟩ := hbelow
  have hlt : (z.time : ℝ) - τ < z.time := sub_lt_self _ hτ
  obtain ⟨hJc, hJl, hopen, hleft⟩ := window_properties hXo (T := T) hs₀
  have hJX : X ∩ Ioo s₀ T ⊆ X := inter_subset_left
  have hJD : X ∩ Ioo s₀ T ⊆ D := hJX.trans hX
  have hsJ : (z.time : ℝ) - τ ∈ X ∩ Ioo s₀ T := ⟨hs, hs₀s, hlt.trans_le hzT⟩
  let c : ((metricFlowOfRicciFlowOn hD hflow hK).restrict hJD).RegularChart :=
    regularChartOfRicciFlowOn hJc hJl (hflow.mono hJD) (hK.mono hJD)
  have hcn : c.times ∈ 𝓝[X] ((z.time : ℝ) - τ) :=
    inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hsJ.2.1 hsJ.2.2))
  have hacc : IsLeftAccumulationTime X ((z.time : ℝ) - τ) :=
    MetricFlow.isLeftAccumulationTime_of_ordConnected hXo ⟨_, hs⟩ ⟨⟨s₀, hs₀⟩, hs₀s⟩
  have hKxy := hK _ _ hlt (hD.out (hX hs) (hX z.time.2))
  have hcont : Continuous fun p : M => K z.point.val z.time p ((z.time : ℝ) - τ) :=
    (continuous_of_kernelSmoothOn hKxy.smooth le_rfl hlt le_rfl).comp
      (continuous_const.prodMk continuous_id)
  have hpos : ∀ p : M, 0 < K z.point.val z.time p ((z.time : ℝ) - τ) := fun p =>
    hKxy.positive _ _ le_rfl hlt le_rfl z.point.val p
  have hdens : Measure.comap (c.slice ⟨_, hsJ⟩)
      ((metricFlowOfRicciFlowOn hD hflow hK).kernel ⟨_, hX hs⟩ ⟨z.time, hX z.time.2⟩
        (sub_le_self _ hτ.le) z.point.val) =
      (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric ((z.time : ℝ) - τ))).withDensity
        fun p => ENNReal.ofReal (K z.point.val z.time p ((z.time : ℝ) - τ)) := by
    refine (Measure.comap_id _).trans ?_
    refine (metricFlowOfRicciFlowOn_kernel hD hflow hK
      (show (⟨(z.time : ℝ) - τ, hX hs⟩ : D) ≤ ⟨z.time, hX z.time.2⟩ from hlt.le)
      z.point.val).trans ?_
    exact ite_eq_right_iff.2 fun h => absurd h hlt.ne
  have hcm : conjugateKernelMeasure g K z.time z.point.val ((z.time : ℝ) - τ) =
      (sliceVolume g ((z.time : ℝ) - τ)).withDensity
        (fun y => ENNReal.ofReal (K z.point.val z.time y ((z.time : ℝ) - τ))) :=
    conjugateKernelMeasure_of_lt g K hlt _
  rw [hcm] at hint
  simp only [kernelPotential, finrank_euclideanSpace_fin, sub_sub_cancel] at hlow hint
  exact nashBaseBounds_restrictSupport_of_regularChart μ hX hXo hJX hopen hleft
    (fun t => hfull ⟨t, hJD t.2⟩ t.2.2.2) c n z hτ hs hacc hsJ hcn (fun y => ⟨y, rfl⟩)
    (inferInstanceAs (CompactSpace M)) hcont hpos hdens B hlow hint

end Euclidean

/-- **`Box210BoundsRowIdentStatement`, proved.** As in `box210RowNash`: `supp μ_{k,t} = M_k`
before `𝔱(z)/2`, and a time of `(-T_k, 0)` lies below `𝔱(z) - τ`. -/
theorem box210BoundsRowIdent : Box210BoundsRowIdentStatement := by
  intro n _ Y₀ τ₀ Tinf L i z τ hk B hlow hint
  let S := L.toSmoothSeq
  have hz : (z.time : ℝ) ∈ limitTimes (S.T i) := z.time.2
  have hT : (z.time : ℝ) / 2 ∈ limitTimes (S.T i) := by
    refine ⟨by linarith [hz.1], lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hz.2⟩
    linarith [hz.1]
  have hfull : ∀ t : limitTimes (S.T i), (t : ℝ) < (z.time : ℝ) / 2 →
      ((S.μ i).probability t : Measure ((S.rowFlow i).Slice t)).support = univ := by
    intro t ht
    have htT : t < (⟨_, hT⟩ : limitTimes (S.T i)) := ht
    rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _ t ⟨_, hT⟩ htT]
    unfold metricFlowOfRicciFlowOn
    exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ _ _ _ _ htT
  exact nashBaseBounds_restrictSupport_of_kernelPotential (limitTimes_ordConnected (S.T i))
    (S.isRicciFlowOn i) (S.isKernel i) (S.μ i) subset_rfl (limitTimes_ordConnected (S.T i))
    hfull z (by linarith [hz.1]) hk.1 hk.2
    (limitTimes_leftOpen _ _ ((pairFamily L.toSmoothSeq Tinf L.limit (some i)).subset hk.2))
    B hlow hint

/-- **The uniform bounds of Theorem 15.45 (a) over the floor and the passage to the limit.** -/
theorem box210IntrinsicBounds_of_floor_limit (hfloor : Box210BoundsRowFloorStatement)
    (hlim : Box210BoundsLimitStatement) : Box210IntrinsicBoundsStatement :=
  box210IntrinsicBounds_of_children hfloor box210BoundsRowIdent hlim

end RicciFlow.Bamler.Structure
