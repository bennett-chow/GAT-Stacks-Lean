/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.LocalChartTransport
import Mathlib.Topology.Compactness.Lindelof

/-!
# Local uniqueness of an intrinsic weak gradient

Native weak Riemannian gradients agree almost everywhere on open sets where the
scalar representatives agree almost everywhere. In particular they vanish almost
everywhere off the topological support of the supplied scalar representative.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma ae_map_chartInverse_iff (α : M) (μ : Measure E)
    (hμ : ∀ᵐ y ∂μ, y ∈ (extChartAt I α).target) {P : M → Prop} :
    (∀ᵐ x ∂μ.map (extChartAt I α).symm, P x) ↔
      ∀ᵐ y ∂μ, P ((extChartAt I α).symm y) := by
  let T := (extChartAt I α).target
  have hT : MeasurableSet T := measurableSet_extChartAt_target (I := I) α
  let p : PartialHomeomorph M E :=
    { toPartialEquiv := extChartAt I α
      continuousOn_toFun := continuousOn_extChartAt α
      continuousOn_invFun := continuousOn_extChartAt_symm α }
  let s : T → M := fun y => (extChartAt I α).symm y
  have hs : MeasurableEmbedding s := by
    apply p.symm.isEmbedding_restrict.measurableEmbedding
    have hrange : Set.range s = (extChartAt I α).source := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact (extChartAt I α).map_target y.property
      · intro hx
        exact ⟨⟨extChartAt I α x, (extChartAt I α).map_source hx⟩,
          (extChartAt I α).left_inv hx⟩
    change MeasurableSet (Set.range s)
    rw [hrange, extChartAt_source]
    exact (chartAt H α).open_source.measurableSet
  let η : Measure T := Measure.comap Subtype.val μ
  have hmap : Measure.map (Subtype.val : T → E) η = μ := by
    rw [map_comap_subtype_coe hT]
    exact Measure.restrict_eq_self_of_ae_mem hμ
  have hinv : AEMeasurable (extChartAt I α).symm μ := by
    have ht : AEMeasurable (extChartAt I α).symm (μ.restrict T) :=
      (continuousOn_extChartAt_symm (I := I) α).aemeasurable hT
    rwa [Measure.restrict_eq_self_of_ae_mem hμ] at ht
  have hsmap : Measure.map s η = μ.map (extChartAt I α).symm := by
    calc
      _ = (Measure.map (Subtype.val : T → E) η).map (extChartAt I α).symm :=
        (AEMeasurable.map_map_of_aemeasurable
          (by simpa only [hmap] using hinv) measurable_subtype_coe.aemeasurable).symm
      _ = _ := by rw [hmap]
  calc
    (∀ᵐ x ∂μ.map (extChartAt I α).symm, P x) ↔ ∀ᵐ y ∂η, P (s y) := by
      rw [← hsmap]
      exact hs.ae_map_iff
    _ ↔ ∀ᵐ y ∂μ, P ((extChartAt I α).symm y) := by
      rw [← hmap]
      exact ((MeasurableEmbedding.subtype_coe hT).ae_map_iff
        (μ := η) (p := fun y => P ((extChartAt I α).symm y))).symm

private lemma ae_chartLocalMeasure_of_ae (g : SmoothRiemannianMetric I M) (α : M)
    {P : M → Prop}
    (hP : ∀ᵐ y ∂(modelHaar (E := E)).restrict (extChartAt I α).target,
      P ((extChartAt I α).symm y)) : ∀ᵐ x ∂chartLocalMeasure g α, P x := by
  let ν := (modelHaar (E := E)).restrict (extChartAt I α).target
  let d : E → ℝ≥0∞ := fun y => ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y))
  have htarget : ∀ᵐ y ∂ν.withDensity d, y ∈ (extChartAt I α).target :=
    (withDensity_absolutelyContinuous ν d).ae_le
      (ae_restrict_mem (measurableSet_extChartAt_target (I := I) α))
  exact (ae_map_chartInverse_iff α (ν.withDensity d) htarget).mpr
    ((withDensity_absolutelyContinuous ν d).ae_le hP)

variable [T2Space M] [SigmaCompactSpace M]

private lemma ae_on_chart_of_ae_inverse (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : MeasurableSet O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {W : Set M} (hW : MeasurableSet W) (hWs : W ⊆ (extChartAt I α).source)
    (hWO : ∀ x ∈ W, toEuclidean (extChartAt I α x) ∈ O) {P : M → Prop}
    (hP : ∀ᵐ z ∂volume.restrict O,
      P ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict W, P x := by
  have ht : (toEuclidean (E := E)).symm '' closure O ⊆ (extChartAt I α).target := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hOs hz
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hw
  let K := (extChartAt I α).symm '' ((toEuclidean (E := E)).symm '' closure O)
  have hK : IsCompact K :=
    (hOc.image (toEuclidean (E := E)).symm.continuous).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) α).mono ht)
  have hKs : K ⊆ (chartAt H α).source := by
    rintro x ⟨y, hy, rfl⟩
    simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target (ht hy)
  have hWK : W ⊆ K := by
    intro x hx
    refine ⟨extChartAt I α x, ?_, (extChartAt I α).left_inv (hWs hx)⟩
    exact ⟨toEuclidean (extChartAt I α x), subset_closure (hWO x hx),
      ContinuousLinearEquiv.symm_apply_apply _ _⟩
  have hEucl := (ae_restrict_iff' hO).mp hP
  have hemb : MeasurableEmbedding (toEuclidean (E := E)) :=
    (toEuclidean (E := E)).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← map_toEuclidean_modelHaar_eq_volume (E := E), hemb.ae_map_iff] at hEucl
  have hlocal : ∀ᵐ x ∂chartLocalMeasure g α, x ∈ W → P x := by
    apply ae_chartLocalMeasure_of_ae g α
    filter_upwards [ae_restrict_of_ae hEucl,
      ae_restrict_mem (measurableSet_extChartAt_target (I := I) α)] with y hy hyt hxW
    have hz := hWO _ hxW
    rw [(extChartAt I α).right_inv hyt] at hz
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy hz
  have hKae : ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict K, x ∈ W → P x := by
    rw [riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g α hK hKs]
    exact ae_restrict_of_ae hlocal
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hWK hKae, ae_restrict_mem hW]
    with x hx hxW
  exact hx hxW

omit [Module.Finite ℝ E] in
private lemma weakPartial_congr_scalar {O : Set Eucl} {f₁ f₂ a : Eucl → ℝ}
    {i : Fin (Module.finrank ℝ E)} (heq : f₁ =ᵐ[volume.restrict O] f₂)
    (ha : DeGiorgi.HasWeakPartialDeriv i a f₂ O) :
    DeGiorgi.HasWeakPartialDeriv i a f₁ O := by
  intro ψ hψ hψc hψs
  calc
    _ = ∫ z in O, f₂ z * fderiv ℝ ψ z (EuclideanSpace.single i 1) := by
      apply integral_congr_ae
      filter_upwards [heq] with z hz
      rw [hz]
    _ = _ := ha ψ hψ hψc hψs

omit [T2Space M] [SigmaCompactSpace M] in
private lemma eq_of_chart_pairings (g : SmoothRiemannianMetric I M) (α : M)
    {x : M} (hx : x ∈ (extChartAt I α).source) {v w : TangentSpace I x}
    (h : ∀ i, g.inner x v (chartBasisVecFiber (I := I) α i x) =
      g.inner x w (chartBasisVecFiber (I := I) α i x)) : v = w := by
  have hxB : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source_eq_chartAt_source]
      using hx
  have hlin : (g.inner x v).toLinearMap = (g.inner x w).toLinearMap := by
    apply (chartBasisFamily (I := I) α hxB).ext
    intro i
    simpa only [ContinuousLinearMap.coe_coe, chartBasisFamily_apply] using h i
  have heval := congrArg (fun L : TangentSpace I x →ₗ[ℝ] ℝ => L (v - w)) hlin
  have hzero : g.inner x (v - w) (v - w) = 0 := by
    rw [map_sub (g.inner x), sub_apply]
    exact sub_eq_zero.mpr heval
  by_contra hne
  have hpos := g.pos x (v - w) (sub_ne_zero.mpr hne)
  linarith

private lemma ae_eq_on_chart [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u₁ u₂ : M → ℝ}
    {G₁ G₂ : ∀ x : M, TangentSpace I x}
    (h₁ : HasWeakRiemannianGradLp g u₁ G₁) (h₂ : HasWeakRiemannianGradLp g u₂ G₂)
    (hu₁ : MemLp u₁ 2 (riemannianVolumeMeasure I M g))
    (hu₂ : MemLp u₂ 2 (riemannianVolumeMeasure I M g))
    (hG₁ : MemLp (fun x => Real.sqrt (g.inner x (G₁ x) (G₁ x))) 2
      (riemannianVolumeMeasure I M g))
    (hG₂ : MemLp (fun x => Real.sqrt (g.inner x (G₂ x) (G₂ x))) 2
      (riemannianVolumeMeasure I M g))
    {V : Set M} (hV : IsOpen V)
    (huv : u₁ =ᵐ[(riemannianVolumeMeasure I M g).restrict V] u₂)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hOV : ∀ z ∈ O, (extChartAt I α).symm ((toEuclidean (E := E)).symm z) ∈ V)
    {W : Set M} (hW : MeasurableSet W) (hWs : W ⊆ (extChartAt I α).source)
    (hWO : ∀ x ∈ W, toEuclidean (extChartAt I α x) ∈ O) :
    G₁ =ᵐ[(riemannianVolumeMeasure I M g).restrict W] G₂ := by
  have huChart : Chart.chartPushedRaw I α u₁ =ᵐ[volume.restrict O]
      Chart.chartPushedRaw I α u₂ := by
    have h := ae_chartInverse_of_ae g α hO.measurableSet hOc hOs
      ((ae_restrict_iff' hV.measurableSet).mp huv)
    filter_upwards [h, ae_restrict_mem hO.measurableSet] with z hz hzO
    rw [Chart.chartPushedRaw_apply_of_mem α u₁ (hOs (subset_closure hzO)),
      Chart.chartPushedRaw_apply_of_mem α u₂ (hOs (subset_closure hzO))]
    exact hz (hOV z hzO)
  have hparts₁ := (h₁.chart_weakPartials_on_precompact hu₁ hG₁ α hO hOc hOs).2
  have hparts₂ := (h₂.chart_weakPartials_on_precompact hu₂ hG₂ α hO hOc hOs).2
  have hcoeff (i : Fin (Module.finrank ℝ E)) :
      Chart.chartPushedRaw I α (fun x => g.inner x (G₁ x) (chartBasisVecFiber α i x))
        =ᵐ[volume.restrict O]
      Chart.chartPushedRaw I α (fun x => g.inner x (G₂ x) (chartBasisVecFiber α i x)) :=
    DeGiorgi.HasWeakPartialDeriv.ae_eq hO (hparts₁ i).2
      (weakPartial_congr_scalar huChart (hparts₂ i).2)
      ((hparts₁ i).1.locallyIntegrable (by norm_num))
      ((hparts₂ i).1.locallyIntegrable (by norm_num))
  apply ae_on_chart_of_ae_inverse g α hO.measurableSet hOc hOs hW hWs hWO
  filter_upwards [ae_all_iff.mpr hcoeff, ae_restrict_mem hO.measurableSet] with z hz hzO
  have hzt := hOs (subset_closure hzO)
  obtain ⟨y, hy, hyz⟩ := hzt
  have hy' : (toEuclidean (E := E)).symm z ∈ (extChartAt I α).target := by
    rw [← hyz, ContinuousLinearEquiv.symm_apply_apply]
    exact hy
  apply eq_of_chart_pairings g α ((extChartAt I α).map_target hy')
  intro i
  have hi := hz i
  rwa [Chart.chartPushedRaw_apply_of_mem α _ (hOs (subset_closure hzO)),
    Chart.chartPushedRaw_apply_of_mem α _ (hOs (subset_closure hzO))] at hi

omit [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma exists_chart_neighborhood [I.Boundaryless] {V : Set M} (hV : IsOpen V)
    {x : M} (hx : x ∈ V) :
    ∃ (O : Set Eucl) (W : Set M), IsOpen O ∧ IsCompact (closure O) ∧
      closure O ⊆ Chart.chartTargetEuclid (I := I) x ∧
      (∀ z ∈ O, (extChartAt I x).symm ((toEuclidean (E := E)).symm z) ∈ V) ∧
      IsOpen W ∧ x ∈ W ∧ W ⊆ (extChartAt I x).source ∧
      ∀ y ∈ W, toEuclidean (extChartAt I x y) ∈ O := by
  let Ω := Chart.chartTargetEuclid (I := I) x
  let κ := fun y : M => toEuclidean (extChartAt I x y)
  let κinv := fun z : Eucl => (extChartAt I x).symm ((toEuclidean (E := E)).symm z)
  have hΩ : IsOpen Ω := Chart.chartTargetEuclid_isOpen (I := I) x
  have hinv : ContinuousOn κinv Ω :=
    (continuousOn_extChartAt_symm (I := I) x).comp
      (toEuclidean (E := E)).symm.continuous.continuousOn (by
        rintro z ⟨y, hy, rfl⟩
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy)
  have hxs : x ∈ (extChartAt I x).source := by
    simpa only [extChartAt_source_eq_chartAt_source] using mem_chart_source H x
  have hxB : κ x ∈ Ω ∩ κinv ⁻¹' V := by
    refine ⟨⟨extChartAt I x x, (extChartAt I x).map_source hxs, rfl⟩, ?_⟩
    change (extChartAt I x).symm ((toEuclidean (E := E)).symm
      (toEuclidean (extChartAt I x x))) ∈ V
    rwa [ContinuousLinearEquiv.symm_apply_apply, (extChartAt I x).left_inv hxs]
  obtain ⟨K, hK, hxK, hKB⟩ := exists_compact_subset (hinv.isOpen_inter_preimage hΩ hV) hxB
  let O := interior K
  have hOc : IsCompact (closure O) := hK.closure_of_subset interior_subset
  have hOB : closure O ⊆ Ω ∩ κinv ⁻¹' V :=
    (closure_minimal interior_subset hK.isClosed).trans hKB
  let W := (extChartAt I x).source ∩ κ ⁻¹' O
  have hsopen : IsOpen (extChartAt I x).source := by
    simpa only [extChartAt_source_eq_chartAt_source] using (chartAt H x).open_source
  have hWopen : IsOpen W :=
    ((toEuclidean (E := E)).continuous.comp_continuousOn
      (continuousOn_extChartAt x)).isOpen_inter_preimage hsopen isOpen_interior
  refine ⟨O, W, isOpen_interior, hOc, fun z hz => (hOB hz).1,
    fun z hz => (hOB (subset_closure hz)).2, hWopen, ⟨hxs, hxK⟩, ?_, ?_⟩
  · exact fun _ hy => hy.1
  · exact fun _ hy => hy.2

/-- Two native weak Riemannian gradients agree almost everywhere on any open set
where their scalar representatives agree almost everywhere. -/
theorem HasWeakRiemannianGradLp.ae_eq_on_open [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u₁ u₂ : M → ℝ}
    {G₁ G₂ : ∀ x : M, TangentSpace I x} {V : Set M}
    (h₁ : HasWeakRiemannianGradLp g u₁ G₁) (h₂ : HasWeakRiemannianGradLp g u₂ G₂)
    (hu₁ : MemLp u₁ 2 (riemannianVolumeMeasure I M g))
    (hu₂ : MemLp u₂ 2 (riemannianVolumeMeasure I M g))
    (hG₁ : MemLp (fun x => Real.sqrt (g.inner x (G₁ x) (G₁ x))) 2
      (riemannianVolumeMeasure I M g))
    (hG₂ : MemLp (fun x => Real.sqrt (g.inner x (G₂ x) (G₂ x))) 2
      (riemannianVolumeMeasure I M g))
    (hV : IsOpen V) (huv : u₁ =ᵐ[(riemannianVolumeMeasure I M g).restrict V] u₂) :
    G₁ =ᵐ[(riemannianVolumeMeasure I M g).restrict V] G₂ := by
  classical
  have hlocal (x : V) : ∃ W : Set M, IsOpen W ∧ (x : M) ∈ W ∧
      G₁ =ᵐ[(riemannianVolumeMeasure I M g).restrict W] G₂ := by
    obtain ⟨O, W, hO, hOc, hOs, hOV, hW, hxW, hWs, hWO⟩ :=
      exists_chart_neighborhood (I := I) hV x.property
    exact ⟨W, hW, hxW,
      ae_eq_on_chart h₁ h₂ hu₁ hu₂ hG₁ hG₂ hV huv x hO hOc hOs hOV
        hW.measurableSet hWs hWO⟩
  choose W hW hxW hWeq using hlocal
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨s, hs, hcover⟩ := (HereditarilyLindelofSpace.isLindelof V).elim_countable_subcover
    W hW (by intro x hx; exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩)
  exact ae_restrict_of_ae_restrict_of_subset hcover
    ((ae_restrict_biUnion_iff W hs (fun x => G₁ x = G₂ x)).mpr (fun x _ => hWeq x))

/-- A native weak gradient vanishes almost everywhere off the topological support
of the supplied scalar representative. -/
theorem HasWeakRiemannianGradLp.ae_eq_zero_off_tsupport [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g)) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∉ tsupport u → G x = (0 : TangentSpace I x) := by
  have hzero : MemLp (fun x : M => Real.sqrt (g.inner x (0 : TangentSpace I x) 0)) 2
      (riemannianVolumeMeasure I M g) := by
    simpa only [map_zero, Real.sqrt_zero] using
      (MemLp.zero' (μ := riemannianVolumeMeasure I M g) (p := (2 : ℝ≥0∞)))
  have heq := hG.ae_eq_on_open (HasWeakRiemannianGradLp.zero g) hu MemLp.zero hGn hzero
    (isClosed_tsupport u).isOpen_compl (by
      filter_upwards [ae_restrict_mem (isClosed_tsupport u).measurableSet.compl] with x hx
      exact image_eq_zero_of_notMem_tsupport hx)
  exact (ae_restrict_iff' (isClosed_tsupport u).measurableSet.compl).mp heq

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
