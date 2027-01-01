/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitStaticPropagation
import RicciFlow.Bamler.Structure.ConeLimitConeOrientation
import RicciFlow.Geometry.Metric.JointJetConvergence
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.CoefficientChart
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients
import DifferentialGeometry.Geometry.Metric.Pullback.Local
import DifferentialGeometry.Geometry.Metric.Family.Continuity
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-! # Scalar convergence at the chart images of split static rows

Proof of `RowChartScalarConvergenceRowsStatement` (Bamler III, arXiv:2009.03243v2,
proof of `Thm_limit_from_almost_cone`, the Claim).
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure.ChartScalar

open DifferentialGeometry.CheegerGromovCompactness

section Slice

variable {P E' G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Joint `C^p` convergence on a set restricts to an affine slice through it. -/
theorem mapCPConvergenceOn_affine_slice {S O : Set P} (hO : IsOpen O) {D : Set E'} {p : ℕ}
    {F : ℕ → P → G} {F₀ : P → G} (hF : ∀ k, ContDiffOn ℝ p (F k) O)
    (hF₀ : ContDiffOn ℝ p F₀ O) (Λ : E' →L[ℝ] P) (hΛ : ‖Λ‖ ≤ 1) (a : P)
    (hD : ∀ y ∈ D, Λ y + a ∈ S ∩ O) (h : MapCPConvergenceOn S p F F₀) :
    MapCPConvergenceOn D p (fun k y => F k (Λ y + a)) (fun y => F₀ (Λ y + a)) := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := h ε hε
  refine ⟨k0, fun k hk r hr y hy => ?_⟩
  let f : P → G := fun q => F k q - F₀ q
  let s : Set P := (fun q => q + a) ⁻¹' O
  have hs : IsOpen s := hO.preimage (continuous_id.add continuous_const)
  have hf' : ContDiffOn ℝ p (fun q => f (q + a)) s :=
    ((hF k).sub hF₀).comp ((contDiff_id.add contDiff_const).contDiffOn) fun q hq => hq
  have hΛs : IsOpen (Λ ⁻¹' s) := hs.preimage Λ.continuous
  have hy' : Λ y ∈ s := (hD y hy).2
  have hcomp := Λ.iteratedFDerivWithin_comp_right hf' hs.uniqueDiffOn hΛs.uniqueDiffOn hy'
    (i := r) (by exact_mod_cast hr)
  rw [iteratedFDerivWithin_of_isOpen r hΛs hy', iteratedFDerivWithin_of_isOpen r hs hy']
    at hcomp
  have hfun : (fun y => F k (Λ y + a) - F₀ (Λ y + a)) = (fun q => f (q + a)) ∘ Λ := rfl
  simp only [mapDerivNorm]
  rw [hfun, hcomp, iteratedFDeriv_comp_add_right]
  have hb : ‖iteratedFDeriv ℝ r f (Λ y + a)‖ ≤ ε := hk0 k hk r hr _ (hD y hy).1
  calc ‖(iteratedFDeriv ℝ r f (Λ y + a)).compContinuousLinearMap fun _ => Λ‖
      ≤ ‖iteratedFDeriv ℝ r f (Λ y + a)‖ * ∏ _i : Fin r, ‖Λ‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ r f (Λ y + a)‖ * 1 := by
        gcongr
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) hΛ
    _ ≤ ε := by rw [mul_one]; exact hb

/-- `C^p` convergence passes through a fixed continuous linear map. -/
theorem mapCPConvergenceOn_comp_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U D : Set E} (hU : IsOpen U) (hDU : D ⊆ U) {p : ℕ}
    {f : ℕ → E → P} {f₀ : E → P} (hf : ∀ i, ContDiffOn ℝ p (f i) U)
    (hf₀ : ContDiffOn ℝ p f₀ U) (Λ : P →L[ℝ] G) (h : MapCPConvergenceOn D p f f₀) :
    MapCPConvergenceOn D p (fun i y => Λ (f i y)) (fun y => Λ (f₀ y)) := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := h (ε / (‖Λ‖ + 1)) (by positivity)
  refine ⟨k0, fun k hk r hr x hx => ?_⟩
  have hd : ContDiffAt ℝ r (fun y => f k y - f₀ y) x :=
    (((hf k).sub hf₀).contDiffAt (hU.mem_nhds (hDU hx))).of_le (by exact_mod_cast hr)
  have hb : ‖iteratedFDeriv ℝ r (fun y => f k y - f₀ y) x‖ ≤ ε / (‖Λ‖ + 1) :=
    hk0 k hk r hr x hx
  have heq : (fun y => Λ (f k y) - Λ (f₀ y)) = Λ ∘ (fun y => f k y - f₀ y) := by
    funext y
    simp only [Function.comp_apply, map_sub]
  simp only [mapDerivNorm]
  rw [heq, Λ.iteratedFDeriv_comp_left hd le_rfl]
  have hL := norm_nonneg Λ
  calc ‖Λ.compContinuousMultilinearMap (iteratedFDeriv ℝ r (fun y => f k y - f₀ y) x)‖
      ≤ ‖Λ‖ * ‖iteratedFDeriv ℝ r (fun y => f k y - f₀ y) x‖ :=
        Λ.norm_compContinuousMultilinearMap_le _
    _ ≤ (‖Λ‖ + 1) * (ε / (‖Λ‖ + 1)) :=
        mul_le_mul (by linarith) hb (norm_nonneg _) (by linarith)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Entrywise `C^p` convergence gives `C^p` convergence of a finite product. -/
theorem mapCPConvergenceOn_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {U D : Set E} (hU : IsOpen U) (hDU : D ⊆ U) {p : ℕ}
    {v : ι → ℕ → E → G} {v₀ : ι → E → G}
    (hv : ∀ i, MapCPConvergenceOn D p (v i) (v₀ i))
    (hvc : ∀ i k, ContDiffOn ℝ p (v i k) U) (hv₀ : ∀ i, ContDiffOn ℝ p (v₀ i) U) :
    MapCPConvergenceOn D p (fun k y i => v i k y) (fun y i => v₀ i y) := by
  intro ε hε
  choose k0 hk0 using fun i => hv i ε hε
  refine ⟨Finset.univ.sup k0, fun k hk r hr x hx => ?_⟩
  have hcd : ∀ i, ContDiffAt ℝ r (fun y => v i k y - v₀ i y) x := fun i =>
    (((hvc i k).sub (hv₀ i)).contDiffAt (hU.mem_nhds (hDU hx))).of_le (by exact_mod_cast hr)
  have heq : (fun y => (fun i => v i k y) - fun i => v₀ i y)
      = fun y (i : ι) => v i k y - v₀ i y := rfl
  have hkey : mapDerivNorm r (fun y i => v i k y) (fun y i => v₀ i y) x
      = ‖fun i => iteratedFDeriv ℝ r (fun y => v i k y - v₀ i y) x‖ := by
    simp only [mapDerivNorm]
    rw [heq, DifferentialGeometry.iteratedFDeriv_pi hcd le_rfl, ContinuousMultilinearMap.opNorm_pi]
  rw [hkey, pi_norm_le_iff_of_nonneg hε.le]
  intro i
  exact hk0 i k (le_trans (Finset.le_sup (Finset.mem_univ i)) hk) r hr x hx

end Slice

section Jet

open DifferentialGeometry DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection (chartLeviCivitaGoodSet
  chartLeviCivitaGoodSet_eq_extChartAt_source ricciTensor_chartBasisVec_alpha_eq)

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The scalar curvature as a function of a metric two-jet (chart trace of the Ricci
tensor). -/
def scalarJet (J : MatJet V (Module.finrank ℝ V)) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ V), ∑ j : Fin (Module.finrank ℝ V),
    (Matrix.of J.1)⁻¹ i j * jetRicci (chartModelBasis V) J i j

variable {V}

theorem contDiffAt_scalarJet {J : MatJet V (Module.finrank ℝ V)}
    (hJ : (Matrix.of J.1).det ≠ 0) : ContDiffAt ℝ ∞ (scalarJet V) J := by
  unfold scalarJet
  exact ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun j _ =>
    (contDiffAt_jetInvGram hJ i j).mul (contDiffAt_jetRicci (chartModelBasis V) hJ i j)))

/-- A positive definite coefficient field has nondegenerate Gram matrix. -/
theorem det_coefficientGram_ne_zero' {b : V → V →L[ℝ] V →L[ℝ] ℝ} {w : V}
    (hpos : ∀ v : V, v ≠ 0 → 0 < b w v v) :
    (Matrix.of (coefficientGram b w)).det ≠ 0 := by
  intro hdet0
  obtain ⟨c, hc0, hcv⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := Matrix.of (coefficientGram b w))).2 hdet0
  set v : V := ∑ i, c i • chartModelBasis V i with hv
  have hrow0 : ∀ i, (b w (chartModelBasis V i)) v = 0 := by
    intro i
    have h1 : (b w (chartModelBasis V i)) v =
        ∑ j, Matrix.of (coefficientGram b w) i j * c j := by
      rw [hv, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      simp only [coefficientGram_apply, Matrix.of_apply]
    have h2 : (∑ j, Matrix.of (coefficientGram b w) i j * c j) = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hcv i
    rw [h1, h2]
  have hinner : b w v v = 0 := by
    have hout : (b w) v = ∑ i, c i • ((b w) (chartModelBasis V i)) := by
      rw [hv, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
    calc b w v v = (∑ i, c i • ((b w) (chartModelBasis V i))) v := by rw [hout]
      _ = ∑ i, c i • ((b w (chartModelBasis V i)) v) := by
          rw [_root_.sum_apply]
          exact Finset.sum_congr rfl fun i _ => by rw [_root_.smul_apply]
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hrow0 i, smul_zero]
  have hvne : v ≠ 0 := by
    intro hv0
    apply hc0
    have hz : ∑ i, c i • chartModelBasis V i = 0 := hv.symm.trans hv0
    have hall := Fintype.linearIndependent_iff.1 (chartModelBasis V).linearIndependent c hz
    funext i
    exact hall i
  exact absurd hinner (ne_of_gt (hpos v hvne))

theorem chartBasisVecFiber_opens_model' (U : TopologicalSpace.Opens V) (p x : U)
    (i : Fin (Module.finrank ℝ V)) :
    chartBasisVecFiber (I := 𝓘(ℝ, V)) p i x = chartModelBasis V i := by
  let _ : Nonempty U := ⟨p⟩
  have hx : (x : V) ∈ (chartAt V (p : V)).source := by
    rw [chartAt_self_eq]
    exact Set.mem_univ _
  have hxU : x ∈ (chartAt V p).source := by
    rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
    exact hx
  change (trivializationAt V (TangentSpace 𝓘(ℝ, V) (M := U)) p).symmL ℝ x
    (chartModelBasis V i) = chartModelBasis V i
  rw [TangentBundle.symmL_trivializationAt_eq_core (I := 𝓘(ℝ, V)) hxU,
    DifferentialGeometry.tangentCoordChange_opens (I := 𝓘(ℝ, V)) p x x hx,
    TangentBundle.coordChange_model_space]
  rfl

omit [FiniteDimensional ℝ V] in
theorem extChartAt_opens_model_symm' (U : TopologicalSpace.Opens V) (α : U) {y : V}
    (hy : y ∈ (extChartAt 𝓘(ℝ, V) α).target) :
    (((extChartAt 𝓘(ℝ, V) α).symm y : U) : V) = y := by
  have h1 : extChartAt 𝓘(ℝ, V) α ((extChartAt 𝓘(ℝ, V) α).symm y) =
      (((extChartAt 𝓘(ℝ, V) α).symm y : U) : V) := rfl
  exact h1.symm.trans ((extChartAt 𝓘(ℝ, V) α).right_inv hy)

section Chart

variable {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem gramPi_smooth' (g : SmoothRiemannianMetric I M) (p : M) :
    ContDiffOn ℝ ∞ (chartGramPi g p) (extChartAt I p).target :=
  contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => chartGramOnE_contDiffOn g p i j

theorem ricci_eq_jet' [I.Boundaryless] (g : SmoothRiemannianMetric I M) (p : M)
    {y : V} (hy : y ∈ (extChartAt I p).target) (i j : Fin (Module.finrank ℝ V)) :
    chartRicciTensor g p i j y = jetRicci (chartModelBasis V)
      (jet2 (chartGramPi g p) y) i j := by
  have hc := gramPi_smooth' g p
  have ho := isOpen_extChartAt_target (I := I) p
  have hd := hc.fderiv_of_isOpen ho (m := ∞) (by simp)
  have hnear : ∀ᶠ z in 𝓝 y, z ∈ (extChartAt I p).target := ho.mem_nhds hy
  exact chartRicci_eq_jet g p (by simpa only [ho.interior_eq] using hy)
    ((hc.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
    (hnear.mono fun z hz =>
      (hc.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp))
    ((hd.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)) i j

/-- The chart trace formula for the scalar curvature at the centre of a chart. -/
theorem metricScalarAt_eq_scalarJet_chart [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) (p : M) :
    metricScalarAt g p = scalarJet V (jet2 (chartGramPi g p) (extChartAt I p p)) := by
  have hx : p ∈ chartLeviCivitaGoodSet (I := I) p := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := I) p]
    exact mem_extChartAt_source p
  rw [DifferentialGeometry.PDE.RicciFlow.metricScalar_chartTrace_eq g p hx]
  unfold scalarJet
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ricciTensor_chartBasisVec_alpha_eq g p i j hx, jet2_chartGram_invGram,
    ricci_eq_jet' g p (mem_extChartAt_target p) i j]

end Chart

section Naturality

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **Naturality of the scalar curvature in a local parametrization.** If `ψ : V → M`
is smooth with injective differential on an open set `U` and `dim V = dim M`, the scalar
curvature of `g` at `ψ y₀` is the scalar-jet expression of the pulled back coefficients. -/
theorem metricScalarAt_eq_scalarJet (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {ψ : V → M}
    {U : Set V} (hU : IsOpen U) (hψ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ ψ U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ y))
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E) {y₀ : V} (hy₀ : y₀ ∈ U) :
    metricScalarAt g (ψ y₀) = scalarJet V
      (jet2 (coefficientGram (DifferentialGeometry.Geometry.pullbackMetricCoefficients g ψ))
        y₀) := by
  let W : TopologicalSpace.Opens V := ⟨U, hU⟩
  let Ψ : W → M := fun x => ψ x
  have hΨ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ Ψ :=
    hψ.comp_contMDiff contMDiff_subtype_val (fun x => x.2)
  have hdΨ (x : W) (v : V) :
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) Ψ x v = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ x v := by
    have hψx : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) ψ (x : V) :=
      ((hψ x x.2).contMDiffAt (hU.mem_nhds x.2)).mdifferentiableAt (by simp)
    have hval : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : W → V) x :=
      (contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
    have h := mfderiv_comp x hψx hval
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ ∘ Subtype.val) x v = _
    rw [h]
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ x (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) Subtype.val x v) = _
    rw [DifferentialGeometry.mfderiv_subtype_val_apply (I := 𝓘(ℝ, V)) W x v]
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ Ψ :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv Ψ hΨ
      (fun x v w hvw => hinj x x.2 ((hdΨ x v).symm.trans (hvw.trans (hdΨ x w)))) hdim
  let h := DifferentialGeometry.localPullMetric g Ψ hloc
  let p : W := ⟨y₀, hy₀⟩
  have h1 : metricScalarAt h p = metricScalarAt g (ψ y₀) :=
    metricScalarAt_localPull g Ψ hloc p
  have hpe : extChartAt 𝓘(ℝ, V) p p = y₀ := rfl
  have hgram (z : W) (l m : Fin (Module.finrank ℝ V)) :
      chartGramMatrix h p z l m =
        DifferentialGeometry.Geometry.pullbackMetricCoefficients g ψ (z : V)
          (chartModelBasis V l) (chartModelBasis V m) := by
    rw [chartGramMatrix_apply, chartBasisVecFiber_opens_model' W p z l,
      chartBasisVecFiber_opens_model' W p z m]
    refine (DifferentialGeometry.localPullMetric_inner g Ψ hloc z _ _).trans ?_
    rw [hdΨ, hdΨ]
    rfl
  have hev : chartGramPi h p =ᶠ[𝓝 y₀]
      coefficientGram (DifferentialGeometry.Geometry.pullbackMetricCoefficients g ψ) := by
    have ht := extChartAt_target_mem_nhds (I := 𝓘(ℝ, V)) p
    rw [hpe] at ht
    filter_upwards [ht] with y hy
    funext l m
    rw [chartGramPi_apply, chartGramOnE_def, hgram, extChartAt_opens_model_symm' W p hy,
      coefficientGram_apply]
  have h2 := metricScalarAt_eq_scalarJet_chart h p
  rw [hpe, jet2_congr_of_eventuallyEq hev] at h2
  exact h1.symm.trans h2

end Naturality

end Jet

section Joint

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open Bundle

variable {V E M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem contMDiffAt_source_mfderiv' {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ f x) :
    ContMDiffAt 𝓘(ℝ, V) (𝓘(ℝ, E).prod 𝓘(ℝ, V →L[ℝ] E)) ∞
      (fun y => (⟨f y, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f y⟩ :
        TotalSpace (V →L[ℝ] E)
          (fun m => Bundle.Trivial M V m →L[ℝ] TangentSpace 𝓘(ℝ, E) m))) x := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨hf, ?_⟩
  have hd := hf.mfderiv_const (m := ∞) (by simp)
  apply hd.congr_of_eventuallyEq
  filter_upwards [] with y
  ext v
  simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_def]
  rfl

/-- **Joint smoothness of pulled back coefficients of a smooth metric family.** -/
theorem contDiffOn_joint_pullbackMetricCoefficients {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} (hG : MetricFamilySmoothOn D g)
    {T : Set ℝ} (hT : IsOpen T) (hTD : T ⊆ D.regular)
    {f : V → M} {U : Set V} (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ f U) :
    ContDiffOn ℝ ∞ (fun p : ℝ × V => pullbackMetricCoefficients (g p.1) f p.2) (T ×ˢ U) := by
  intro p hp
  have hfx := (hf p.2 hp.2).contMDiffAt (hU.mem_nhds hp.2)
  have hsnd : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ (Prod.snd : ℝ × V → V) p :=
    contMDiffAt_snd
  have hfst : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × V → ℝ) p :=
    contMDiffAt_fst
  have hD := (contMDiffAt_source_mfderiv' hfx).comp p hsnd
  have hsec := MetricFamilySmoothOn.metricCLMSection_contMDiffOn hG hTD
  have hsecAt := hsec.contMDiffAt ((hT.prod isOpen_univ).mem_nhds
    (⟨hp.1, mem_univ _⟩ : (p.1, f p.2) ∈ T ×ˢ (univ : Set M)))
  have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × V => (q.1, f q.2)) p :=
    hfst.prodMk (hfx.comp p hsnd)
  have hG' : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × V => (⟨f q.2, (g q.1).inner (f q.2)⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ))) p :=
    hsecAt.comp p hmap
  have hB := hG'.clm_bundle_bilinearComp
    (U₁ := TangentSpace 𝓘(ℝ, E)) (U₂ := TangentSpace 𝓘(ℝ, E)) (U₃ := Bundle.Trivial M ℝ)
    (U₄ := Bundle.Trivial M V) (U₅ := Bundle.Trivial M V) hD hD
  have h := (contMDiffAt_totalSpace.mp hB).2
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  refine (h.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [] with y
  ext v w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply]
  rfl

end Joint

/-- Rescaling both arguments of a bilinear form to unit length. -/
theorem bilin_rescale {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (β : W →L[ℝ] W →L[ℝ] ℝ) {v w : W} (hv : v ≠ 0) (hw : w ≠ 0) :
    β v w = (‖v‖ * ‖w‖) * β (‖v‖⁻¹ • v) (‖w‖⁻¹ • w) := by
  have h1 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have h2 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have h3 : β (‖v‖⁻¹ • v) (‖w‖⁻¹ • w) = ‖v‖⁻¹ * ‖w‖⁻¹ * β v w := by
    simp [map_smul]
    ring
  rw [h3]
  field_simp

end RicciFlow.Bamler.Structure.ChartScalar

namespace RicciFlow.Bamler.Structure

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Structure.ChartScalar

universe u uE

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On split static rows with age in `[1, 2]`, the band `(t n - 1, t n + 1)` is regular. -/
theorem SplitStaticRows.Ioo_subset_regular {k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (n : ℕ) :
    Ioo (t n - 1) (t n + 1) ⊆ (X n).domain.regular := by
  intro s hs
  apply hrows.regular n
  have hk := hrows.kernel_start n
  have h4 : 4 ≤ (δ n)⁻¹ := by
    have h := one_div_le_one_div_of_le (hrows.tolerance_pos n) (hrows.tolerance_le n)
    simpa using h
  simp only [splittingStart, one_pow, mul_one] at hk
  have ha := hage n
  constructor <;> linarith [hs.1, hs.2, ha.1, ha.2]

/-- **Scalar convergence at chart images along split static rows**, proved. -/
theorem rowChartScalarConvergenceRows {k : ℕ} :
    RowChartScalarConvergenceRowsStatement.{u} E k := by
  intro hdim A X δ y hrows t hage L z
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hdim]
  let c := chartAt (EuclideanSpace ℝ (Fin 4)) z
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin 4)) L.Limit := chart_mem_atlas _ z
  have hz : z ∈ c.source := mem_chart_source _ z
  have hy₀ : c z ∈ c.target := c.map_source hz
  have hmd : c.MDifferentiable (𝓡 4) (𝓡 4) := mdifferentiable_of_mem_atlas hc
  have hcs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c.open_target (c z) hy₀
  let K := Metric.closedBall (c z) (r / 2)
  let U := Metric.ball (c z) (r / 2)
  have hKt : K ⊆ c.target := (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hK : IsCompact K := isCompact_closedBall _ _
  have hUK : U ⊆ K := Metric.ball_subset_closedBall
  have hU : IsOpen U := Metric.isOpen_ball
  have hzU : c z ∈ U := Metric.mem_ball_self (by linarith)
  have hUt : U ⊆ c.target := hUK.trans hKt
  have hsub : ({c z} : Set (EuclideanSpace ℝ (Fin 4))) ⊆ U := singleton_subset_iff.mpr hzU
  obtain ⟨η, hη, hconv⟩ := L.metric_converges c hc K hKt hK
  have hKimg : IsCompact (c.symm '' K) :=
    hK.image_of_continuousOn (c.continuousOn_symm.mono hKt)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((L.exhausts _ hKimg).and (splitStaticChartImmersion X y t L _ hKimg))
  have hψ (i : ℕ) (hi : N ≤ i) : ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (L.chart i ∘ c.symm) U :=
    (L.chart_smooth i).comp (hcs.mono hUt) fun w hw => (hN i hi).1 ⟨w, hUK hw, rfl⟩
  have hψinj (i : ℕ) (hi : N ≤ i) : ∀ w ∈ U,
      Function.Injective (mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart i ∘ c.symm) w) := by
    intro w hw
    have hwt := hUt hw
    have hdi : c.symm w ∈ L.domain i := (hN i hi).1 ⟨w, hUK hw, rfl⟩
    have hcd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E) (L.chart i) (c.symm w) :=
      ((L.chart_smooth i).contMDiffAt ((L.domain_open i).mem_nhds hdi)).mdifferentiableAt
        (by simp)
    rw [mfderiv_comp w hcd (hmd.mdifferentiableAt_symm hwt), ContinuousLinearMap.coe_comp]
    exact ((hN i hi).2 (c.symm w) ⟨w, hUK hw, rfl⟩).comp (hmd.symm.mfderiv_injective hwt)
  let bas := chartModelBasis (EuclideanSpace ℝ (Fin 4))
  -- the pulled back coefficients along the shifted rows and of the limit
  let B : ℕ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun j =>
    pullbackMetricCoefficients ((X (L.subsequence (j + N))).data.S.base.metric
      (t (L.subsequence (j + N)))) (L.chart (j + N) ∘ c.symm)
  let B₀ := pullbackMetricCoefficients L.metric c.symm
  have hB (j : ℕ) : ContDiffOn ℝ ∞ (B j) U :=
    contDiffOn_pullback_metric_coefficients _ hU (hψ (j + N) (by omega))
  have hB₀ : ContDiffOn ℝ ∞ B₀ U :=
    contDiffOn_pullback_metric_coefficients _ hU (hcs.mono hUt)
  -- joint smoothness of the coordinate expressions on an open box
  let O : Set (ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
      EuclideanSpace ℝ (Fin 4)) := Ioo (-1) 1 ×ˢ (U ×ˢ univ)
  have hO : IsOpen O := isOpen_Ioo.prod (hU.prod isOpen_univ)
  let F : ℕ → ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
      EuclideanSpace ℝ (Fin 4) → ℝ := fun j =>
    rowMetricCoord (X (L.subsequence (j + N))).data.S.base.metric
      (t (L.subsequence (j + N))) (L.chart (j + N)) c
  have hF (j : ℕ) : ContDiffOn ℝ 2 (F j) O := by
    let n := L.subsequence (j + N)
    have hJ := contDiffOn_joint_pullbackMetricCoefficients
      (X n).data.isSolution.smoothMetric isOpen_Ioo
      (hrows.Ioo_subset_regular hage n) hU (hψ (j + N) (by omega))
    have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) => (t n + q.1, q.2.1)) O :=
      ((contDiff_const.add contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
    have hm2 : MapsTo (fun q : ℝ × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) => (t n + q.1, q.2.1)) O
        (Ioo (t n - 1) (t n + 1) ×ˢ U) := by
      intro q hq
      exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2.1⟩
    have h1 := (hJ.comp hmap hm2).clm_apply
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O))
    have h2 := h1.clm_apply
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O))
    exact (h2.of_le ENat.LEInfty.out).congr fun q _ => rfl
  have hF₀ : ContDiffOn ℝ 2 (limitMetricCoord L.metric c) O := by
    have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) => q.2.1) O :=
      (contDiff_fst.comp contDiff_snd).contDiffOn
    have h1 := (hB₀.comp hmap fun q hq => hq.2.1).clm_apply
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O))
    have h2 := h1.clm_apply
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O))
    exact (h2.of_le ENat.LEInfty.out).congr fun q _ => rfl
  have hconvN : MapCPConvergenceOn
      (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) 2 F
      (limitMetricCoord L.metric c) := by
    intro ε hε
    obtain ⟨k0, hk0⟩ := hconv 2 ε hε
    exact ⟨k0, fun j hj => hk0 (j + N) (by omega)⟩
  -- entrywise convergence of the Gram coefficients at `c z`
  let Λ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 4) ×
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))).prod 0)
  have hΛ : ‖Λ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp [Λ, Prod.norm_def]
  have hentry (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))) :
      MapCPConvergenceOn {c z} 2 (fun j w => B j w (bas l) (bas m))
        (fun w => B₀ w (bas l) (bas m)) := by
    have hl : bas l ≠ 0 := bas.ne_zero l
    have hm : bas m ≠ 0 := bas.ne_zero m
    let a : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) := (0, 0, ‖bas l‖⁻¹ • bas l, ‖bas m‖⁻¹ • bas m)
    have hΛa (w : EuclideanSpace ℝ (Fin 4)) :
        Λ w + a = (0, w, ‖bas l‖⁻¹ • bas l, ‖bas m‖⁻¹ • bas m) := by
      simp [Λ, a]
    have hunit (v : EuclideanSpace ℝ (Fin 4)) (hv : v ≠ 0) :
        ‖v‖⁻¹ • v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hD : ∀ w ∈ ({c z} : Set (EuclideanSpace ℝ (Fin 4))), Λ w + a ∈
        (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) ∩ O := by
      intro w hw
      rw [mem_singleton_iff.mp hw, hΛa]
      exact ⟨⟨⟨by linarith, hη.le⟩, hUK hzU, hunit _ hl, hunit _ hm⟩,
        ⟨by norm_num, by norm_num⟩, hzU, mem_univ _⟩
    have hsl := mapCPConvergenceOn_affine_slice hO hF hF₀ Λ hΛ a hD hconvN
    have hslc (j : ℕ) : ContDiffOn ℝ 2 (fun w => F j (Λ w + a)) U :=
      (hF j).comp (Λ.contDiff.add contDiff_const).contDiffOn fun w hw => by
        rw [hΛa]
        exact ⟨⟨by norm_num, by norm_num⟩, hw, mem_univ _⟩
    have hslc₀ : ContDiffOn ℝ 2 (fun w => limitMetricCoord L.metric c (Λ w + a)) U :=
      hF₀.comp (Λ.contDiff.add contDiff_const).contDiffOn fun w hw => by
        rw [hΛa]
        exact ⟨⟨by norm_num, by norm_num⟩, hw, mem_univ _⟩
    have hsc := mapCPConvergenceOn_comp_clm hU hsub hslc hslc₀
      ((‖bas l‖ * ‖bas m‖) • ContinuousLinearMap.id ℝ ℝ) hsl
    have e1 : (fun j w => B j w (bas l) (bas m)) = fun j w =>
        ((‖bas l‖ * ‖bas m‖) • ContinuousLinearMap.id ℝ ℝ) (F j (Λ w + a)) := by
      funext j w
      rw [bilin_rescale (B j w) hl hm, hΛa]
      have hFB : F j (0, w, ‖bas l‖⁻¹ • bas l, ‖bas m‖⁻¹ • bas m) =
          B j w (‖bas l‖⁻¹ • bas l) (‖bas m‖⁻¹ • bas m) := by
        simp only [F, rowMetricCoord, add_zero]
        rfl
      rw [hFB]
      rfl
    have e2 : (fun w => B₀ w (bas l) (bas m)) = fun w =>
        ((‖bas l‖ * ‖bas m‖) • ContinuousLinearMap.id ℝ ℝ)
          (limitMetricCoord L.metric c (Λ w + a)) := by
      funext w
      rw [bilin_rescale (B₀ w) hl hm, hΛa]
      rfl
    rw [e1, e2]
    exact hsc
  -- the Gram matrices converge in `C²` at `c z`, hence their two-jets converge
  have hent (j : ℕ) (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))) :
      ContDiffOn ℝ 2 (fun w => B j w (bas l) (bas m)) U :=
    (((hB j).clm_apply contDiffOn_const).clm_apply contDiffOn_const).of_le
      ENat.LEInfty.out
  have hent₀ (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))) :
      ContDiffOn ℝ 2 (fun w => B₀ w (bas l) (bas m)) U :=
    ((hB₀.clm_apply contDiffOn_const).clm_apply contDiffOn_const).of_le ENat.LEInfty.out
  have hgram : MapCPConvergenceOn {c z} 2 (fun j => coefficientGram (B j))
      (coefficientGram B₀) :=
    mapCPConvergenceOn_pi hU hsub
      (fun l => mapCPConvergenceOn_pi hU hsub (hentry l) (fun m j => hent j l m)
        (fun m => hent₀ l m))
      (fun l j => contDiffOn_pi.mpr fun m => hent j l m)
      (fun l => contDiffOn_pi.mpr fun m => hent₀ l m)
  have hjet := tendsto_jet2_of_mapCPConvergenceOn hU hsub
    (fun j => contDiffOn_coefficientGram ((hB j).of_le ENat.LEInfty.out))
    (contDiffOn_coefficientGram (hB₀.of_le ENat.LEInfty.out)) hgram (mem_singleton _)
  have hpos : ∀ v : EuclideanSpace ℝ (Fin 4), v ≠ 0 → 0 < B₀ (c z) v v := fun v hv =>
    pullbackMetricCoefficients_pos L.metric (hmd.symm.mfderiv_injective hy₀) hv
  have hdet : (Matrix.of (jet2 (coefficientGram B₀) (c z)).1).det ≠ 0 :=
    det_coefficientGram_ne_zero' hpos
  have hlim := ((contDiffAt_scalarJet hdet).continuousAt.tendsto).comp hjet
  -- naturality of the scalar curvature in the parametrizations
  have hrow (j : ℕ) : metricScalarAt ((X (L.subsequence (j + N))).data.S.base.metric
      (t (L.subsequence (j + N)))) (L.chart (j + N) z) =
      scalarJet (EuclideanSpace ℝ (Fin 4)) (jet2 (coefficientGram (B j)) (c z)) := by
    have h := metricScalarAt_eq_scalarJet ((X (L.subsequence (j + N))).data.S.base.metric
      (t (L.subsequence (j + N)))) hU (hψ (j + N) (by omega)) (hψinj (j + N) (by omega))
      hV hzU
    rw [Function.comp_apply, c.left_inv hz] at h
    exact h
  have hlimeq : metricScalarAt L.metric z =
      scalarJet (EuclideanSpace ℝ (Fin 4)) (jet2 (coefficientGram B₀) (c z)) := by
    have h := metricScalarAt_eq_scalarJet L.metric c.open_target hcs
      (fun w hw => hmd.symm.mfderiv_injective hw) rfl hy₀
    rw [c.left_inv hz] at h
    exact h
  refine (tendsto_add_atTop_iff_nat N).mp ?_
  rw [hlimeq]
  exact hlim.congr fun j => (hrow j).symm

end RicciFlow.Bamler.Structure
