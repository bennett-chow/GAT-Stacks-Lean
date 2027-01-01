module

public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Topology.ContinuousMap.Compact
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Family
public import DifferentialGeometry.Analysis.Integration.Measure.Family.Continuity
public import DifferentialGeometry.Analysis.Integration.Measure.Family.LocalVariation
public import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.HeatPotential.Strong
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Galerkin.Span
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Equations.VolumeDensity
public import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume
public import DifferentialGeometry.Geometry.Metric.Family.ChartGramContinuity
public import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
public import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
public import DifferentialGeometry.Geometry.Operator.Restriction
public import DifferentialGeometry.Topology.Manifold.ConnectedComponent
public import DifferentialGeometry.Topology.Manifold.Homeomorph.Transport
public import DifferentialGeometry.Topology.Manifold.InteriorAtlas
public import DGExt.Geometry.Flow.RicciFlow.HeatKernel.Defs

/-!
# Basic properties of conjugate heat kernels on closed Ricci flows

This file establishes the fundamental properties of smooth conjugate heat kernels on closed
Ricci flows over genuine time intervals:
1. Unit mass `∫_M K(x, t; y, s) dg_s(y) = 1`, semigroup / Chapman–Kolmogorov identity, and
   uniqueness of smooth heat kernels (`heatKernel_unitMass`, `heatKernel_semigroup`,
   `heatKernel_unique`).
2. Nonnegativity (`heatKernel_nonneg`).
3. Strict positivity on connected closed manifolds (`heatKernel_positive`), discharging
   `HeatKernelPositiveStatement`.
4. Connected-component reduction on arbitrary closed manifolds (`heatKernel_component`),
   discharging `HeatKernelComponentStatement`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Manifold
open DifferentialGeometry.RicciFlow.Entropy
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

section BoundarylessLift

universe u uE uH

/-- Wrapper type carrying the interior-chart boundaryless smooth structure induced from a
`BoundarylessManifold I M`. Parameterizing by `I` avoids `ChartedSpace` instance diamonds with
the ambient `[ChartedSpace H M]` instance on `M`. -/
structure BoundarylessLift {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
    {H : Type uH} [TopologicalSpace H]
    (I : ModelWithCorners Real E H) (M : Type u) where
  val : M

namespace BoundarylessLift

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M]

instance : TopologicalSpace (BoundarylessLift I M) :=
  TopologicalSpace.induced BoundarylessLift.val inferInstance

/-- Canonical homeomorphism between `BoundarylessLift I M` and `M`. -/
def homeomorph : BoundarylessLift I M ≃ₜ M where
  toFun := BoundarylessLift.val
  invFun := BoundarylessLift.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance [T2Space M] : T2Space (BoundarylessLift I M) :=
  (homeomorph (I := I) (M := M)).symm.t2Space

instance [CompactSpace M] : CompactSpace (BoundarylessLift I M) :=
  (homeomorph (I := I) (M := M)).symm.compactSpace

instance [CompactSpace M] : SigmaCompactSpace (BoundarylessLift I M) :=
  inferInstance

instance [ConnectedSpace M] : ConnectedSpace (BoundarylessLift I M) :=
  (homeomorph (I := I) (M := M)).connectedSpace_iff.mpr inferInstance

/-- Charted space instance on `BoundarylessLift I M` with model space `E`. -/
@[instance_reducible]
instance instChartedSpace [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] :
    ChartedSpace E (BoundarylessLift I M) := by
  letI := interiorChartedSpace I ∞ (M := M)
  exact Homeomorph.pullbackChartedSpace (homeomorph (I := I) (M := M))

/-- Smooth manifold instance on `BoundarylessLift I M` for `𝓘(Real, E)`. -/
instance instIsManifold [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] :
    IsManifold 𝓘(Real, E) ∞ (BoundarylessLift I M) := by
  let : ChartedSpace E M := interiorChartedSpace I ∞ (M := M)
  have : IsManifold 𝓘(Real, E) ∞ M := interiorIsManifold I ∞ (M := M)
  exact Homeomorph.instIsManifoldPullback (homeomorph (I := I) (M := M))

/-- Model diffeomorphism `BoundarylessLift I M ≃ₘ^∞⟮𝓘(Real, E), I⟯ M` induced by the interior
atlas of `M`. -/
def interiorDiffeomorph
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] :
    BoundarylessLift I M ≃ₘ^∞⟮𝓘(Real, E), I⟯ M := by
  letI : ChartedSpace E M := interiorChartedSpace I ∞ (M := M)
  haveI : IsManifold 𝓘(Real, E) ∞ M := interiorIsManifold I ∞ (M := M)
  let Φ₁ : BoundarylessLift I M ≃ₘ^∞⟮𝓘(Real, E), 𝓘(Real, E)⟯ M :=
    Homeomorph.pullbackDiffeomorph (I := 𝓘(Real, E)) (n := ∞) (homeomorph (I := I) (M := M))
  exact Φ₁.trans (interiorAtlasDiffeomorph I ∞ (M := M)).symm

end BoundarylessLift

section LiftTransfer

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Pull back a two-point kernel `K` along a diffeomorphism `Φ : L ≃ₘ⟮J, I⟯ M`. -/
def liftHeatKernel
    {L : Type*} [TopologicalSpace L] {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners Real F G}
    [ChartedSpace G L] [IsManifold J ∞ L]
    (Φ : L ≃ₘ⟮J, I⟯ M) (K : M → Real → M → Real → Real) :
    L → Real → L → Real → Real :=
  fun x t y s => K (Φ x) t (Φ y) s

theorem isHeatKernel_pullback
    {L : Type*} [TopologicalSpace L] [T2Space L] [SigmaCompactSpace L]
    [ChartedSpace E L] [IsManifold 𝓘(Real, E) ∞ L]
    (Φ : L ≃ₘ⟮𝓘(Real, E), I⟯ M)
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    {K : M → Real → M → Real → Real} (hK : IsHeatKernel (I := I) S K) :
    let _ : MeasurableSpace L := borel L
    let _ : BorelSpace L := ⟨rfl⟩
    IsHeatKernel (I := 𝓘(Real, E)) (SolutionOn.pullback S Φ) (liftHeatKernel Φ K) := by
  let _ : MeasurableSpace L := borel L
  let _ : BorelSpace L := ⟨rfl⟩
  let S' := SolutionOn.pullback S Φ
  have hΦsmooth : ContMDiff 𝓘(Real, E) I ∞ (Φ : L → M) := Φ.contMDiff
  have hlap_pull (t : Real) {f : M → Real} (hf : ContMDiff I 𝓘(Real, Real) ∞ f) (x : L) :
      laplacianAt (I := 𝓘(Real, E)) (flowG (I := 𝓘(Real, E)) S') t (fun x' => f (Φ x')) x =
        laplacianAt (I := I) (flowG (I := I) S) t f (Φ x) := by
    unfold laplacianAt
    change laplacian (leviCivitaConnection (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ))
        (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ) (f ∘ Φ) x =
      laplacian (leviCivitaConnection (S.base.metric t)) (S.base.metric t) f (Φ x)
    exact laplacian_pullbackCross (S.base.metric t) Φ
      (hf.contMDiffAt.of_le (by decide))
  refine
    { sliceSmooth_left := fun y s hs t ht hst => ?_
      sliceSmooth_right := fun x t ht s hs hst => ?_
      heat_eq := fun y s hs t ht hst x => ?_
      heat_initial := fun y s hs φ hφ => ?_
      conj_heat_eq := fun x t ht s hs hst y => ?_
      conj_heat_terminal := fun x t ht φ hφ => ?_ }
  · exact (hK.sliceSmooth_left (Φ y) s hs t ht hst).comp hΦsmooth
  · exact (hK.sliceSmooth_right (Φ x) t ht s hs hst).comp hΦsmooth
  · have heq := hK.heat_eq (Φ y) s hs t ht hst (Φ x)
    have hL := hlap_pull t (hK.sliceSmooth_left (Φ y) s hs t ht hst) x
    change HasDerivWithinAt (fun t' => K (Φ x) t' (Φ y) s)
      (laplacianAt (I := 𝓘(Real, E)) (flowG (I := 𝓘(Real, E)) S') t
        (fun x' => K (Φ x') t (Φ y) s) x) D.carrier t
    rw [hL]
    exact heq
  · have hmeas_eq (t : Real) :
        riemannianVolumeMeasure (I := 𝓘(Real, E)) (M := L) (S'.base.metric t) =
          Measure.map (Φ.symm : M → L)
            (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)) :=
      riemannianVolumeMeasure_pullback_cross (S.base.metric t) Φ
    have hlim := hK.heat_initial (Φ y) s hs (φ ∘ Φ.symm) (hφ.comp Φ.symm.continuous)
    simp only [Function.comp_apply, Diffeomorph.symm_apply_apply] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hKcont : Continuous (fun z : L => liftHeatKernel Φ K z t y s) :=
      ((hK.sliceSmooth_left (Φ y) s hs t ht.1 ht.2).continuous).comp Φ.continuous
    have hint_cont : Continuous (fun z : L => φ z * liftHeatKernel Φ K z t y s) :=
      hφ.mul hKcont
    rw [hmeas_eq t, integral_map Φ.symm.continuous.aemeasurable hint_cont.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [liftHeatKernel, Diffeomorph.apply_symm_apply]
  · have heq := hK.conj_heat_eq (Φ x) t ht s hs hst (Φ y)
    have hL := hlap_pull s (hK.sliceSmooth_right (Φ x) t ht s hs hst) y
    have hR := SolutionOn.pullback_scalar (S := S) Φ s y
    change HasDerivWithinAt (fun s' => K (Φ x) t (Φ y) s')
      (-laplacianAt (I := 𝓘(Real, E)) (flowG (I := 𝓘(Real, E)) S') s
          (fun y' => K (Φ x) t (Φ y') s) y +
        S'.scalar s y * K (Φ x) t (Φ y) s) D.carrier s
    rw [hL, hR]
    exact heq
  · have hmeas_eq (s : Real) :
        riemannianVolumeMeasure (I := 𝓘(Real, E)) (M := L) (S'.base.metric s) =
          Measure.map (Φ.symm : M → L)
            (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)) :=
      riemannianVolumeMeasure_pullback_cross (S.base.metric s) Φ
    have hlim := hK.conj_heat_terminal (Φ x) t ht (φ ∘ Φ.symm) (hφ.comp Φ.symm.continuous)
    simp only [Function.comp_apply, Diffeomorph.symm_apply_apply] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hKcont : Continuous (fun z : L => liftHeatKernel Φ K x t z s) :=
      ((hK.sliceSmooth_right (Φ x) t ht s hs.1 hs.2).continuous).comp Φ.continuous
    have hint_cont : Continuous (fun z : L => φ z * liftHeatKernel Φ K x t z s) :=
      hφ.mul hKcont
    rw [hmeas_eq s, integral_map Φ.symm.continuous.aemeasurable hint_cont.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [liftHeatKernel, Diffeomorph.apply_symm_apply]

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem isHeatKernelSmooth_pullback
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [IsManifold 𝓘(Real, E) ∞ L]
    (Φ : L ≃ₘ⟮𝓘(Real, E), I⟯ M)
    {D : RealTimeInterval} {K : M → Real → M → Real → Real}
    (hsm : IsHeatKernelSmooth (I := I) D K) :
    IsHeatKernelSmooth (I := 𝓘(Real, E)) D (liftHeatKernel Φ K) := by
  have hΦ : ContMDiff 𝓘(Real, E) I ∞ (Φ : L → M) := Φ.contMDiff
  have hprodSmooth : ContMDiff (𝓘(Real, Real).prod 𝓘(Real, E)) (𝓘(Real, Real).prod I) ∞
      (fun q : Real × L => (q.1, Φ q.2)) :=
    contMDiff_fst.prodMk (hΦ.comp contMDiff_snd)
  have hprodCont : Continuous (fun q : Real × L => (q.1, Φ q.2)) :=
    hprodSmooth.continuous
  have hquadSmooth :
      ContMDiff ((𝓘(Real, Real).prod 𝓘(Real, E)).prod (𝓘(Real, Real).prod 𝓘(Real, E)))
        ((𝓘(Real, Real).prod I).prod (𝓘(Real, Real).prod I)) ∞
        (fun p : (Real × L) × (Real × L) => ((p.1.1, Φ p.1.2), (p.2.1, Φ p.2.2))) :=
    (hprodSmooth.comp contMDiff_fst).prodMk (hprodSmooth.comp contMDiff_snd)
  refine
    { jointSmooth_left := fun y s hs => ?_
      jointCont_left := fun y s hs => ?_
      jointSmooth_right := fun x t ht => ?_
      jointCont_right := fun x t ht => ?_
      jointSmooth_all := ?_ }
  · exact (hsm.jointSmooth_left (Φ y) s hs).comp hprodSmooth.contMDiffOn
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  · exact (hsm.jointCont_left (Φ y) s hs).comp hprodCont.continuousOn
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  · exact (hsm.jointSmooth_right (Φ x) t ht).comp hprodSmooth.contMDiffOn
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  · exact (hsm.jointCont_right (Φ x) t ht).comp hprodCont.continuousOn
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  · exact hsm.jointSmooth_all.comp hquadSmooth.contMDiffOn (fun p hp => hp)

end LiftTransfer

end BoundarylessLift

section BoundarylessCore

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [I.Boundaryless]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma icc_subset_carrier_of_isGenuine {D : RealTimeInterval} (hD : D.IsGenuine)
    {a b : Real} (ha : a ∈ D.carrier) (hb : b ∈ D.carrier) :
    Set.Icc a b ⊆ D.carrier :=
  hD.ordConnected.out ha hb

private lemma ioo_subset_regular_of_isGenuine {D : RealTimeInterval} (hD : D.IsGenuine)
    {a b : Real} (ha : a ∈ D.carrier) (hb : b ∈ D.carrier) :
    Set.Ioo a b ⊆ D.regular := by
  have hIcc := icc_subset_carrier_of_isGenuine hD ha hb
  rw [hD.regular_eq]
  exact fun t ht => interior_mono hIcc (by rwa [interior_Icc])

omit [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless] in
private lemma gram_contMDiffOn_regular
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn (I := I) S) {U : Set Real} (hU : U ⊆ D.regular)
    (x₀ : M) (i j : Fin (Module.finrank Real E)) :
    ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
          (S.family.metric p.1) x₀ p.2 i j)
      (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  let e := trivializationAt E (TangentSpace I) x₀
  let bE := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E
  have hframe : IsLocalFrameOn I E ∞ (e.localFrame bE) e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet I ∞ bE
  have hraw := (hS.smoothMetric.frameCompSmooth (e.localFrame bE) hframe i j).mono
    (Set.prod_mono hU Set.Subset.rfl)
  refine hraw.congr fun p hp => ?_
  have hx : p.2 ∈ e.baseSet := hp.2
  simp only [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]
  rw [e.localFrame_apply_of_mem_baseSet bE hx, e.localFrame_apply_of_mem_baseSet bE hx]
  have hbasis (k : Fin (Module.finrank Real E)) :
      e.basisAt bE hx k =
        DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ k p.2 := by
    unfold Bundle.Trivialization.basisAt DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber
    rw [Module.Basis.map_apply]
    exact congrFun (e.symm_continuousLinearEquivAt_eq hx) (bE k)
  rw [hbasis i, hbasis j]

omit [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless] in
private lemma gram_continuousOn_carrier
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn (I := I) S) {K : Set Real} (hK : K ⊆ D.carrier)
    (x₀ : M) (i j : Fin (Module.finrank Real E)) :
    ContinuousOn
      (fun p : Real × M =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
          (S.family.metric p.1) x₀ p.2 i j)
      (K ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) :=
  (hS.smoothMetric.metricTensor_cont.mono hK).continuousOn_chartGram x₀ i j

omit [SigmaCompactSpace M] [CompactSpace M] in
private lemma traceTimeDerivMetric_flow
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn (I := I) S) {t : Real} (ht : t ∈ D.regular) (x : M) :
    traceTimeDerivMetric (I := I) S.family.metric t x = -2 * S.scalar t x := by
  have hpde (y : M) (v w : TangentSpace I y) :
      HasDerivAt (fun s => (S.family.metric s).inner y v w)
        (-2 * ricciTensor (I := I) (S.family.metric t) y v w) t := by
    have heq := (hS.equation ⟨t, ht⟩ y v w).hasDerivAt (D.regular_mem_nhds ht)
    refine heq.congr_deriv ?_
    simp only [RicciAtFamily.toTensorField_apply, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      SolutionOn.family_metric]
    rw [metricRicciAt_apply_eq_ricciTensor]
  have h := traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow S.family.metric hpde x
  simpa only [SolutionOn.scalar, SolutionFamily.scalar, SolutionOn.family_metric] using h

private lemma integral_mul_hasDerivAt_zero_of_heat_conjHeat
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn (I := I) S) {U : Set Real} (hUopen : IsOpen U) (hU : U ⊆ D.regular)
    {u v : Real → M → Real}
    (hu_smooth : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M => u p.1 p.2) (U ×ˢ Set.univ))
    (hv_smooth : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M => v p.1 p.2) (U ×ˢ Set.univ))
    (hu_eq : ∀ t ∈ U, ∀ x : M,
      HasDerivAt (fun s => u s x) (laplacianAt (I := I) (flowG (I := I) S) t (u t) x) t)
    (hv_eq : ∀ t ∈ U, ∀ x : M,
      HasDerivAt (fun s => v s x)
        (-laplacianAt (I := I) (flowG (I := I) S) t (v t) x + S.scalar t x * v t x) t)
    {t : Real} (ht : t ∈ U) :
    HasDerivAt
      (fun s : Real =>
        ∫ x, (u s x * v s x) ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s))
      0 t := by
  have hvar := DifferentialGeometry.Integral.Measure.first_var_joint
    (I := I) (M := M) (g_fam := S.family.metric) (f := fun s x => u s x * v s x)
    (U := U) (t := t) hUopen ht (gram_contMDiffOn_regular hS hU) (hu_smooth.mul hv_smooth)
  have hu_slice : ContMDiff I 𝓘(Real, Real) ∞ (u t) :=
    contMDiffOn_univ.mp ((hu_smooth.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨ht, mem_univ x⟩)).congr (fun _ _ => rfl))
  have hv_slice : ContMDiff I 𝓘(Real, Real) ∞ (v t) :=
    contMDiffOn_univ.mp ((hv_smooth.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨ht, mem_univ x⟩)).congr (fun _ _ => rfl))
  have hgreen := integral_smul_laplacian_sub_eq_zero_family
    (I := I) (M := M) S.family.metric hv_slice hu_slice t
  let uM : C^∞⟮I, M; 𝓘(Real, Real), Real⟯ := ⟨u t, hu_slice⟩
  let vM : C^∞⟮I, M; 𝓘(Real, Real), Real⟯ := ⟨v t, hv_slice⟩
  have hlap_u (x : M) :
      laplacianAt (I := I) (flowG (I := I) S) t (u t) x =
        ΔG (I := I) (S.family.metric t) uM x :=
    laplacianAt_eq_delta (flowG (I := I) S) t hu_slice (by rfl) x
  have hlap_v (x : M) :
      laplacianAt (I := I) (flowG (I := I) S) t (v t) x =
        ΔG (I := I) (S.family.metric t) vM x :=
    laplacianAt_eq_delta (flowG (I := I) S) t hv_slice (by rfl) x
  have hzero :
      (∫ x, (deriv (fun s : Real => u s x * v s x) t +
          (1 / 2 : Real) * traceTimeDerivMetric (I := I) S.family.metric t x * (u t x * v t x))
        ∂riemannianMeasureFamily (I := I) (M := M) S.family.metric t) = 0 := by
    calc
      (∫ x, (deriv (fun s : Real => u s x * v s x) t +
          (1 / 2 : Real) * traceTimeDerivMetric (I := I) S.family.metric t x * (u t x * v t x))
        ∂riemannianMeasureFamily (I := I) (M := M) S.family.metric t)
        = ∫ x, (v t x * ΔG (I := I) (S.family.metric t) uM x -
            u t x * ΔG (I := I) (S.family.metric t) vM x)
          ∂riemannianMeasureFamily (I := I) (M := M) S.family.metric t := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            dsimp only
            have hprod := (hu_eq t ht x).mul (hv_eq t ht x)
            have hmul_deriv :
                deriv (fun s : Real => u s x * v s x) t =
                  laplacianAt (I := I) (flowG (I := I) S) t (u t) x * v t x +
                  u t x * (-laplacianAt (I := I) (flowG (I := I) S) t (v t) x +
                    S.scalar t x * v t x) :=
              hprod.deriv
            rw [hmul_deriv, traceTimeDerivMetric_flow hS (hU ht) x, hlap_u x, hlap_v x]
            ring
      _ = 0 := hgreen
  have hres := hvar.congr_deriv hzero
  simpa only [riemannianMeasureFamily_def, SolutionOn.family_metric] using hres

omit [SigmaCompactSpace M] [T2Space M] in
/-- Uniform convergence in space on compact `M` from joint continuity on `K ×ˢ univ`. -/
private lemma eventually_dist_lt_of_continuousOn
    {K : Set Real} {f : Real → M → Real}
    (hf : ContinuousOn (fun p : Real × M => f p.1 p.2) (K ×ˢ Set.univ))
    {t₀ : Real} (ht₀ : t₀ ∈ K) {ε : Real} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[K] t₀, ∀ y : M, |f t y - f t₀ y| < ε := by
  have h_pt (y : M) : ∃ U ∈ 𝓝[K] t₀, ∃ V : Set M, IsOpen V ∧ y ∈ V ∧
      ∀ t ∈ U, ∀ z ∈ V, |f t z - f t₀ y| < ε / 2 := by
    have hcont : ContinuousWithinAt (fun p : Real × M => f p.1 p.2) (K ×ˢ Set.univ) (t₀, y) :=
      hf (t₀, y) ⟨ht₀, mem_univ y⟩
    have htend : Tendsto (fun p : Real × M => f p.1 p.2)
        ((𝓝[K] t₀) ×ˢ 𝓝 y) (𝓝 (f t₀ y)) := by
      rw [← nhdsWithin_univ (a := y), ← nhdsWithin_prod_eq]
      exact hcont
    have hmem : {p : Real × M | |f p.1 p.2 - f t₀ y| < ε / 2} ∈ (𝓝[K] t₀) ×ˢ 𝓝 y :=
      htend (Metric.ball_mem_nhds (f t₀ y) (half_pos hε))
    rcases Filter.mem_prod_iff.mp hmem with ⟨U, hU, B, hB, hUB⟩
    rcases mem_nhds_iff.mp hB with ⟨V, hVB, hVopen, hyV⟩
    refine ⟨U, hU, V, hVopen, hyV, fun t ht z hz => ?_⟩
    exact hUB (mk_mem_prod ht (hVB hz))
  choose U hU V hVopen hyV hbound using h_pt
  rcases isCompact_univ.elim_finite_subcover V hVopen (fun y _ => mem_iUnion.mpr ⟨y, hyV y⟩)
    with ⟨s, hs⟩
  have hU_inter : (⋂ y ∈ s, U y ∩ K) ∈ 𝓝[K] t₀ := by
    refine (Filter.biInter_finset_mem s).2 fun y _ => ?_
    exact Filter.inter_mem (hU y) self_mem_nhdsWithin
  filter_upwards [hU_inter] with t ht z
  obtain ⟨y, hys, hzV⟩ := mem_iUnion₂.mp (hs (mem_univ z))
  have htUy : t ∈ U y := (mem_iInter₂.mp ht y hys).1
  have ht₀Uy : t₀ ∈ U y := by
    rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hU y) with ⟨W, hW, hWK⟩
    exact hWK ⟨mem_of_mem_nhds hW, ht₀⟩
  have h1 : |f t z - f t₀ y| < ε / 2 := hbound y t htUy z hzV
  have h2 : |f t₀ z - f t₀ y| < ε / 2 := hbound y t₀ ht₀Uy z hzV
  calc
    |f t z - f t₀ z| = |(f t z - f t₀ y) - (f t₀ z - f t₀ y)| := by ring_nf
    _ ≤ |f t z - f t₀ y| + |f t₀ z - f t₀ y| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma unitMass_boundaryless
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    {K : M → Real → M → Real → Real}
    (hK : IsHeatKernel (I := I) S K) (hsm : IsHeatKernelSmooth (I := I) D K) :
    IsHeatKernelUnitMass (I := I) S K := by
  intro x t ht s hs hst
  let m : Real → Real := fun τ =>
    ∫ y, K x t y τ ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric τ)
  have hIcc : Set.Icc s t ⊆ D.carrier := icc_subset_carrier_of_isGenuine hD hs ht
  have hIoo : Set.Ioo s t ⊆ D.regular := ioo_subset_regular_of_isGenuine hD hs ht
  have hderiv (τ : Real) (hτ : τ ∈ Set.Ioo s t) : HasDerivAt m 0 τ := by
    have hsub : Set.Ioo s t ⊆ D.regular ∩ Set.Iio t := fun r hr => ⟨hIoo hr, hr.2⟩
    have hu_eq (r : Real) (hr : r ∈ Set.Ioo s t) (y : M) :
        HasDerivAt (fun _ => (1 : Real))
          (laplacianAt (I := I) (flowG (I := I) S) r (fun _ => (1 : Real)) y) r := by
      have hlap : laplacianAt (I := I) (flowG (I := I) S) r (fun _ => (1 : Real)) y = 0 := by
        rw [laplacianAt_eq_delta (flowG (I := I) S) r contMDiff_const (by rfl) y]
        exact Δ_g_const (I := I) (S.family.metric r) 1 y
      rw [hlap]
      exact hasDerivAt_const r (1 : Real)
    have hv_eq (r : Real) (hr : r ∈ Set.Ioo s t) (y : M) :
        HasDerivAt (fun r' => K x t y r')
          (-laplacianAt (I := I) (flowG (I := I) S) r (fun y' => K x t y' r) y +
            S.scalar r y * K x t y r) r :=
      hK.conj_heat_eq_regular x ht (hIoo hr) hr.2 y
    have hsm_v : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => K x t p.2 p.1) (Set.Ioo s t ×ˢ Set.univ) :=
      (hsm.jointSmooth_right x t ht).mono (Set.prod_mono hsub Set.Subset.rfl)
    have hres := integral_mul_hasDerivAt_zero_of_heat_conjHeat hS isOpen_Ioo hIoo
      contMDiffOn_const hsm_v hu_eq hv_eq hτ
    simpa only [m, one_mul] using hres
  have hm_cont (b : Real) (hb : b ∈ Set.Ioo s t) : ContinuousOn m (Set.Icc s b) := by
    have hsub : Set.Icc s b ⊆ D.carrier ∩ Set.Iio t :=
      fun r hr => ⟨hIcc ⟨hr.1, hr.2.trans hb.2.le⟩, lt_of_le_of_lt hr.2 hb.2⟩
    have hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
        ContinuousOn (fun p : Real × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (S.family.metric p.1) x₀ p.2 i j)
          (Set.Icc s b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) :=
      gram_continuousOn_carrier hS (fun r hr => (hsub hr).1)
    have hf : ContinuousOn (fun p : Real × M => K x t p.2 p.1) (Set.Icc s b ×ˢ Set.univ) :=
      (hsm.jointCont_right x t ht).mono (Set.prod_mono hsub Set.Subset.rfl)
    simpa only [m, riemannianMeasureFamily_def, SolutionOn.family_metric] using
      integral_family_cont (I := I) (M := M) isCompact_Icc hgram hf
  have hmid_mem : (s + t) / 2 ∈ Set.Ioo s t := ⟨by linarith, by linarith⟩
  have hconst_Ioo : ∀ τ ∈ Set.Ioo s t, m τ = m ((s + t) / 2) := by
    intro τ hτ
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr => (hderiv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hderiv r hr).deriv) hτ hmid_mem
  have hm_s : m s = m ((s + t) / 2) := by
    let b := (s + t) / 2
    have hcont_b := hm_cont b hmid_mem
    have heq_Ioo : Set.EqOn m (fun _ => m b) (Set.Ioo s b) :=
      fun r hr => hconst_Ioo r ⟨hr.1, hr.2.trans hmid_mem.2⟩
    have hclosed : Set.EqOn m (fun _ => m b) (Set.Icc s b) :=
      heq_Ioo.of_subset_closure hcont_b continuousOn_const Set.Ioo_subset_Icc_self
        (by rw [closure_Ioo hmid_mem.1.ne])
    exact hclosed ⟨le_rfl, hmid_mem.1.le⟩
  have hterm : Tendsto m (𝓝[Set.Ioo s t] t) (𝓝 1) := by
    have h1 := hK.conj_heat_terminal x t ht (fun _ => 1) continuous_const
    simp only [one_mul] at h1
    refine h1.mono_left (nhdsWithin_mono t ?_)
    intro r hr
    exact ⟨hIcc ⟨hr.1.le, hr.2.le⟩, hr.2⟩
  have hconst_lim : Tendsto m (𝓝[Set.Ioo s t] t) (𝓝 (m ((s + t) / 2))) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hconst_Ioo r hr).symm)
  have _ : (𝓝[Set.Ioo s t] t).NeBot := by
    rw [mem_closure_iff_nhdsWithin_neBot.symm, closure_Ioo hst.ne]
    exact ⟨hst.le, le_rfl⟩
  have hm_eq : m ((s + t) / 2) = 1 := tendsto_nhds_unique hconst_lim hterm
  exact hm_s.trans hm_eq

omit [I.Boundaryless] in
private lemma exists_bound_conjHeat_opNorm
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    {K : M → Real → M → Real → Real}
    (hK : IsHeatKernel (I := I) S K) (hsm : IsHeatKernelSmooth (I := I) D K)
    (x : M) {a t : Real} (ha : a ∈ D.carrier) (ht : t ∈ D.carrier) (hat : a < t) :
    ∃ C : Real, 0 ≤ C ∧ ∀ τ ∈ Set.Ico a t, ∀ φ : C(M, Real),
      |∫ y, φ y * K x t y τ
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric τ)| ≤ C * ‖φ‖ := by
  have hIcc : Set.Icc a t ⊆ D.carrier := icc_subset_carrier_of_isGenuine hD ha ht
  let μ (τ : Real) := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric τ)
  let T : {τ : Real // τ ∈ Set.Ico a t} → (C(M, Real) →L[Real] Real) := fun τ =>
    let _ : IsFiniteMeasure (μ τ.1) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) (S.base.metric τ.1)
    let hτ_car : τ.1 ∈ D.carrier := hIcc ⟨τ.2.1, τ.2.2.le⟩
    let hKcont : Continuous (fun y : M => K x t y τ.1) :=
      (hK.sliceSmooth_right x t ht τ.1 hτ_car τ.2.2).continuous
    let L : C(M, Real) →ₗ[Real] Real :=
      { toFun := fun φ => ∫ y, φ y * K x t y τ.1 ∂μ τ.1
        map_add' := fun φ ψ => by
          simp only [ContinuousMap.coe_add, Pi.add_apply, add_mul]
          refine integral_add ?_ ?_
          · exact ((φ.continuous.mul hKcont).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
          · exact ((ψ.continuous.mul hKcont).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
        map_smul' := fun c φ => by
          simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
            RingHom.id_apply]
          exact integral_const_mul c _ }
    L.mkContinuous (∫ y, |K x t y τ.1| ∂μ τ.1) fun φ => by
      change |∫ y, φ y * K x t y τ.1 ∂μ τ.1| ≤ (∫ y, |K x t y τ.1| ∂μ τ.1) * ‖φ‖
      have hint1 : Integrable (fun y => φ y * K x t y τ.1) (μ τ.1) :=
        (φ.continuous.mul hKcont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun y => ‖φ‖ * |K x t y τ.1|) (μ τ.1) :=
        (continuous_const.mul hKcont.abs).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc
        |∫ y, φ y * K x t y τ.1 ∂μ τ.1|
          ≤ ∫ y, |φ y * K x t y τ.1| ∂μ τ.1 := abs_integral_le_integral_abs
        _ ≤ ∫ y, ‖φ‖ * |K x t y τ.1| ∂μ τ.1 := by
            refine integral_mono hint1.abs hint2 fun y => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm y) (abs_nonneg _)
        _ = ‖φ‖ * ∫ y, |K x t y τ.1| ∂μ τ.1 := integral_const_mul _ _
        _ = (∫ y, |K x t y τ.1| ∂μ τ.1) * ‖φ‖ := mul_comm _ _
  have hpt (φ : C(M, Real)) : ∃ C : Real, ∀ τ : {τ : Real // τ ∈ Set.Ico a t}, ‖T τ φ‖ ≤ C := by
    have hlim := hK.conj_heat_terminal x t ht φ φ.continuous
    have hlim' : Tendsto (fun s => ∫ y, φ y * K x t y s ∂μ s) (𝓝[Set.Ico a t] t) (𝓝 (φ x)) := by
      refine hlim.mono_left (nhdsWithin_mono t ?_)
      intro r hr
      exact ⟨hIcc ⟨hr.1, hr.2.le⟩, hr.2⟩
    obtain ⟨δ, hδpos, hδbound⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim' 1 zero_lt_one
    let b : Real := max a (t - δ / 2)
    have hba : a ≤ b := le_max_left _ _
    have hbt : b < t := max_lt hat (by linarith)
    have hcont_Icc : ContinuousOn (fun s => ∫ y, φ y * K x t y s ∂μ s) (Set.Icc a b) := by
      have hsub : Set.Icc a b ⊆ D.carrier ∩ Set.Iio t :=
        fun r hr => ⟨hIcc ⟨hr.1, hr.2.trans hbt.le⟩, lt_of_le_of_lt hr.2 hbt⟩
      have hf : ContinuousOn (fun p : Real × M => φ p.2 * K x t p.2 p.1)
          (Set.Icc a b ×ˢ Set.univ) :=
        (φ.continuous.comp continuous_snd).continuousOn.mul
          ((hsm.jointCont_right x t ht).mono (Set.prod_mono hsub Set.Subset.rfl))
      simpa only [μ, riemannianMeasureFamily_def, SolutionOn.family_metric] using
        integral_family_cont (I := I) (M := M) isCompact_Icc
          (gram_continuousOn_carrier hS (fun r hr => (hsub hr).1)) hf
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hcont_Icc.abs).bddAbove
    refine ⟨max (|φ x| + 1) M₀, fun τ => ?_⟩
    change |∫ y, φ y * K x t y τ.1 ∂μ τ.1| ≤ max (|φ x| + 1) M₀
    rcases le_or_gt τ.1 b with hle | hlt
    · exact le_trans (hM₀ ⟨τ.1, ⟨τ.2.1, hle⟩, rfl⟩) (le_max_right _ _)
    · have hdist_t : dist τ.1 t < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr τ.2.2)]
        have hlt2 : t - δ / 2 < τ.1 := lt_of_le_of_lt (le_max_right _ _) hlt
        linarith
      have hdist : dist (∫ y, φ y * K x t y τ.1 ∂μ τ.1) (φ x) < 1 :=
        hδbound τ.2 hdist_t
      rw [Real.dist_eq] at hdist
      calc
        |∫ y, φ y * K x t y τ.1 ∂μ τ.1|
          ≤ |∫ y, φ y * K x t y τ.1 ∂μ τ.1 - φ x| + |φ x| := by
              simpa [sub_add_cancel] using abs_add_le
                (∫ y, φ y * K x t y τ.1 ∂μ τ.1 - φ x) (φ x)
        _ ≤ 1 + |φ x| := by linarith
        _ = |φ x| + 1 := add_comm _ _
        _ ≤ max (|φ x| + 1) M₀ := le_max_left _ _
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine ⟨max C 0, le_max_right _ _, fun τ hτ φ => ?_⟩
  have h1 := (T ⟨τ, hτ⟩).le_opNorm φ
  exact h1.trans (mul_le_mul_of_nonneg_right ((hC ⟨τ, hτ⟩).trans (le_max_left _ _))
    (norm_nonneg _))

omit [I.Boundaryless] in
private lemma exists_bound_fwdHeat_opNorm
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    {K : M → Real → M → Real → Real}
    (hK : IsHeatKernel (I := I) S K) (hsm : IsHeatKernelSmooth (I := I) D K)
    (z : M) {r b : Real} (hr : r ∈ D.carrier) (hb : b ∈ D.carrier) (hrb : r < b) :
    ∃ C : Real, 0 ≤ C ∧ ∀ τ ∈ Set.Ioc r b, ∀ φ : C(M, Real),
      |∫ y, φ y * K y τ z r
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric τ)| ≤ C * ‖φ‖ := by
  have hIcc : Set.Icc r b ⊆ D.carrier := icc_subset_carrier_of_isGenuine hD hr hb
  let μ (τ : Real) := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric τ)
  let T : {τ : Real // τ ∈ Set.Ioc r b} → (C(M, Real) →L[Real] Real) := fun τ =>
    let _ : IsFiniteMeasure (μ τ.1) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) (S.base.metric τ.1)
    let hτ_car : τ.1 ∈ D.carrier := hIcc ⟨τ.2.1.le, τ.2.2⟩
    let hKcont : Continuous (fun y : M => K y τ.1 z r) :=
      (hK.sliceSmooth_left z r hr τ.1 hτ_car τ.2.1).continuous
    let L : C(M, Real) →ₗ[Real] Real :=
      { toFun := fun φ => ∫ y, φ y * K y τ.1 z r ∂μ τ.1
        map_add' := fun φ ψ => by
          simp only [ContinuousMap.coe_add, Pi.add_apply, add_mul]
          refine integral_add ?_ ?_
          · exact ((φ.continuous.mul hKcont).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
          · exact ((ψ.continuous.mul hKcont).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
        map_smul' := fun c φ => by
          simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
            RingHom.id_apply]
          exact integral_const_mul c _ }
    L.mkContinuous (∫ y, |K y τ.1 z r| ∂μ τ.1) fun φ => by
      change |∫ y, φ y * K y τ.1 z r ∂μ τ.1| ≤ (∫ y, |K y τ.1 z r| ∂μ τ.1) * ‖φ‖
      have hint1 : Integrable (fun y => φ y * K y τ.1 z r) (μ τ.1) :=
        (φ.continuous.mul hKcont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun y => ‖φ‖ * |K y τ.1 z r|) (μ τ.1) :=
        (continuous_const.mul hKcont.abs).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc
        |∫ y, φ y * K y τ.1 z r ∂μ τ.1|
          ≤ ∫ y, |φ y * K y τ.1 z r| ∂μ τ.1 := abs_integral_le_integral_abs
        _ ≤ ∫ y, ‖φ‖ * |K y τ.1 z r| ∂μ τ.1 := by
            refine integral_mono hint1.abs hint2 fun y => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm y) (abs_nonneg _)
        _ = ‖φ‖ * ∫ y, |K y τ.1 z r| ∂μ τ.1 := integral_const_mul _ _
        _ = (∫ y, |K y τ.1 z r| ∂μ τ.1) * ‖φ‖ := mul_comm _ _
  have hpt (φ : C(M, Real)) : ∃ C : Real, ∀ τ : {τ : Real // τ ∈ Set.Ioc r b}, ‖T τ φ‖ ≤ C := by
    have hlim := hK.heat_initial z r hr φ φ.continuous
    have hlim' : Tendsto (fun s => ∫ y, φ y * K y s z r ∂μ s) (𝓝[Set.Ioc r b] r) (𝓝 (φ z)) := by
      refine hlim.mono_left (nhdsWithin_mono r ?_)
      intro s hs
      exact ⟨hIcc ⟨hs.1.le, hs.2⟩, hs.1⟩
    obtain ⟨δ, hδpos, hδbound⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim' 1 zero_lt_one
    let a : Real := min b (r + δ / 2)
    have hra : r < a := lt_min hrb (by linarith)
    have hab : a ≤ b := min_le_left _ _
    have hcont_Icc : ContinuousOn (fun s => ∫ y, φ y * K y s z r ∂μ s) (Set.Icc a b) := by
      have hsub : Set.Icc a b ⊆ D.carrier ∩ Set.Ioi r :=
        fun s hs => ⟨hIcc ⟨hra.le.trans hs.1, hs.2⟩, lt_of_lt_of_le hra hs.1⟩
      have hf : ContinuousOn (fun p : Real × M => φ p.2 * K p.2 p.1 z r)
          (Set.Icc a b ×ˢ Set.univ) :=
        (φ.continuous.comp continuous_snd).continuousOn.mul
          ((hsm.jointCont_left z r hr).mono (Set.prod_mono hsub Set.Subset.rfl))
      simpa only [μ, riemannianMeasureFamily_def, SolutionOn.family_metric] using
        integral_family_cont (I := I) (M := M) isCompact_Icc
          (gram_continuousOn_carrier hS (fun s hs => (hsub hs).1)) hf
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hcont_Icc.abs).bddAbove
    refine ⟨max (|φ z| + 1) M₀, fun τ => ?_⟩
    change |∫ y, φ y * K y τ.1 z r ∂μ τ.1| ≤ max (|φ z| + 1) M₀
    rcases le_or_gt a τ.1 with hle | hlt
    · exact le_trans (hM₀ ⟨τ.1, ⟨hle, τ.2.2⟩, rfl⟩) (le_max_right _ _)
    · have hdist_r : dist τ.1 r < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr τ.2.1)]
        have hlt2 : τ.1 < r + δ / 2 := lt_of_lt_of_le hlt (min_le_right _ _)
        linarith
      have hdist : dist (∫ y, φ y * K y τ.1 z r ∂μ τ.1) (φ z) < 1 :=
        hδbound τ.2 hdist_r
      rw [Real.dist_eq] at hdist
      calc
        |∫ y, φ y * K y τ.1 z r ∂μ τ.1|
          ≤ |∫ y, φ y * K y τ.1 z r ∂μ τ.1 - φ z| + |φ z| := by
              simpa [sub_add_cancel] using abs_add_le
                (∫ y, φ y * K y τ.1 z r ∂μ τ.1 - φ z) (φ z)
        _ ≤ 1 + |φ z| := by linarith
        _ = |φ z| + 1 := add_comm _ _
        _ ≤ max (|φ z| + 1) M₀ := le_max_left _ _
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine ⟨max C 0, le_max_right _ _, fun τ hτ φ => ?_⟩
  have h1 := (T ⟨τ, hτ⟩).le_opNorm φ
  exact h1.trans (mul_le_mul_of_nonneg_right ((hC ⟨τ, hτ⟩).trans (le_max_left _ _))
    (norm_nonneg _))

omit [I.Boundaryless] in
private lemma tendsto_integral_fwdHeat_mul_right
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    {K : M → Real → M → Real → Real}
    (hK : IsHeatKernel (I := I) S K) (hsm : IsHeatKernelSmooth (I := I) D K)
    (z : M) {r b : Real} (hr : r ∈ D.carrier) (hb : b ∈ D.carrier) (hrb : r < b)
    {w : Real → M → Real}
    (hw_cont : ContinuousOn (fun p : Real × M => w p.1 p.2) (Set.Icc r b ×ˢ Set.univ)) :
    Tendsto
      (fun τ => ∫ y, w τ y * K y τ z r
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric τ))
      (𝓝[Set.Ioo r b] r) (𝓝 (w r z)) := by
  have hIcc : Set.Icc r b ⊆ D.carrier := icc_subset_carrier_of_isGenuine hD hr hb
  let μ (τ : Real) := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric τ)
  obtain ⟨C, hCnonneg, hC⟩ := exists_bound_fwdHeat_opNorm hD hS hK hsm z hr hb hrb
  have hw_slice : Continuous (fun y : M => w r y) := by
    apply continuousOn_univ.mp
    exact (hw_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ => ⟨⟨le_rfl, hrb.le⟩, mem_univ y⟩)).congr (fun _ _ => rfl)
  have hlim_phi : Tendsto (fun τ => ∫ y, w r y * K y τ z r ∂μ τ) (𝓝[Set.Ioc r b] r)
      (𝓝 (w r z)) := by
    have h1 := hK.heat_initial z r hr (fun y => w r y) hw_slice
    refine h1.mono_left (nhdsWithin_mono r ?_)
    intro τ hτ
    exact ⟨hIcc ⟨hτ.1.le, hτ.2⟩, hτ.1⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  let δ : Real := ε / (2 * (C + 1))
  have hδ : 0 < δ := div_pos hε (by linarith)
  have h_unif := eventually_dist_lt_of_continuousOn
    (K := Set.Icc r b) (f := w) hw_cont (⟨le_rfl, hrb.le⟩ : r ∈ Set.Icc r b) hδ
  have h_unif' : ∀ᶠ τ in 𝓝[Set.Ioo r b] r, ∀ y : M, |w τ y - w r y| < δ :=
    h_unif.filter_mono (nhdsWithin_mono r Set.Ioo_subset_Icc_self)
  have h_phi' : ∀ᶠ τ in 𝓝[Set.Ioo r b] r,
      dist (∫ y, w r y * K y τ z r ∂μ τ) (w r z) < ε / 2 :=
    (hlim_phi.eventually (Metric.ball_mem_nhds _ hε2)).filter_mono
      (nhdsWithin_mono r Set.Ioo_subset_Ioc_self)
  filter_upwards [h_unif', h_phi', self_mem_nhdsWithin] with τ hτ_unif hτ_phi hτIoo
  have _ : IsFiniteMeasure (μ τ) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) (S.base.metric τ)
  have hτ_car : τ ∈ D.carrier := hIcc ⟨hτIoo.1.le, hτIoo.2.le⟩
  have hwτ_cont : Continuous (fun y : M => w τ y) := by
    apply continuousOn_univ.mp
    exact (hw_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ => ⟨⟨hτIoo.1.le, hτIoo.2.le⟩, mem_univ y⟩)).congr (fun _ _ => rfl)
  let ψ : C(M, Real) := ⟨fun y => w τ y - w r y, hwτ_cont.sub hw_slice⟩
  have hψ_norm : ‖ψ‖ ≤ δ := (ψ.norm_le hδ.le).mpr fun y => (hτ_unif y).le
  have hK_cont : Continuous (fun y : M => K y τ z r) :=
    (hK.sliceSmooth_left z r hr τ hτ_car hτIoo.1).continuous
  have hint1 : Integrable (fun y => w τ y * K y τ z r) (μ τ) :=
    (hwτ_cont.mul hK_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun y => w r y * K y τ z r) (μ τ) :=
    (hw_slice.mul hK_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsplit : (∫ y, w τ y * K y τ z r ∂μ τ) - (∫ y, w r y * K y τ z r ∂μ τ) =
      ∫ y, ψ y * K y τ z r ∂μ τ := by
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change w τ y * K y τ z r - w r y * K y τ z r = (w τ y - w r y) * K y τ z r
    ring
  have herr1 : |(∫ y, w τ y * K y τ z r ∂μ τ) - ∫ y, w r y * K y τ z r ∂μ τ| ≤ C * δ := by
    rw [hsplit]
    exact (hC τ ⟨hτIoo.1, hτIoo.2.le⟩ ψ).trans
      (mul_le_mul_of_nonneg_left hψ_norm hCnonneg)
  have herr1' : |(∫ y, w τ y * K y τ z r ∂μ τ) - ∫ y, w r y * K y τ z r ∂μ τ| < ε / 2 := by
    have hlt : C * δ < ε / 2 := by
      dsimp only [δ]
      rw [mul_div_assoc', div_lt_div_iff₀ (by linarith) zero_lt_two]
      nlinarith
    exact herr1.trans_lt hlt
  rw [Real.dist_eq] at hτ_phi ⊢
  calc
    |(∫ y, w τ y * K y τ z r ∂μ τ) - w r z|
      ≤ |(∫ y, w τ y * K y τ z r ∂μ τ) - ∫ y, w r y * K y τ z r ∂μ τ| +
          |(∫ y, w r y * K y τ z r ∂μ τ) - w r z| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add herr1' hτ_phi
    _ = ε := add_halves ε

private lemma pairing_heatKernel_eq_boundaryless
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    {K K' : M → Real → M → Real → Real}
    (hK : IsHeatKernel (I := I) S K) (hsm : IsHeatKernelSmooth (I := I) D K)
    (hK' : IsHeatKernel (I := I) S K') (hsm' : IsHeatKernelSmooth (I := I) D K')
    (x z : M) {r s t : Real} (hr : r ∈ D.carrier) (ht : t ∈ D.carrier)
    (hrs : r < s) (hst : s < t) :
    K' x t z r = ∫ y, K x t y s * K' y s z r
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s) ∧
      K x t z r = ∫ y, K x t y s * K' y s z r
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s) := by
  have hrt : r < t := hrs.trans hst
  have hIcc : Set.Icc r t ⊆ D.carrier := icc_subset_carrier_of_isGenuine hD hr ht
  have hIoo : Set.Ioo r t ⊆ D.regular := ioo_subset_regular_of_isGenuine hD hr ht
  let μ (τ : Real) := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric τ)
  let F : Real → Real := fun τ => ∫ y, K x t y τ * K' y τ z r ∂μ τ
  have hderiv (τ : Real) (hτ : τ ∈ Set.Ioo r t) : HasDerivAt F 0 τ := by
    have hu_eq (q : Real) (hq : q ∈ Set.Ioo r t) (y : M) :
        HasDerivAt (fun q' => K' y q' z r)
          (laplacianAt (I := I) (flowG (I := I) S) q (fun y' => K' y' q z r) y) q :=
      hK'.heat_eq_regular z hr (hIoo hq) hq.1 y
    have hv_eq (q : Real) (hq : q ∈ Set.Ioo r t) (y : M) :
        HasDerivAt (fun q' => K x t y q')
          (-laplacianAt (I := I) (flowG (I := I) S) q (fun y' => K x t y' q) y +
            S.scalar q y * K x t y q) q :=
      hK.conj_heat_eq_regular x ht (hIoo hq) hq.2 y
    have hsm_u : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => K' p.2 p.1 z r) (Set.Ioo r t ×ˢ Set.univ) :=
      (hsm'.jointSmooth_left z r hr).mono
        (Set.prod_mono (fun q hq => ⟨hIoo hq, hq.1⟩) Set.Subset.rfl)
    have hsm_v : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => K x t p.2 p.1) (Set.Ioo r t ×ˢ Set.univ) :=
      (hsm.jointSmooth_right x t ht).mono
        (Set.prod_mono (fun q hq => ⟨hIoo hq, hq.2⟩) Set.Subset.rfl)
    have hres := integral_mul_hasDerivAt_zero_of_heat_conjHeat hS isOpen_Ioo hIoo
      hsm_u hsm_v hu_eq hv_eq hτ
    refine hres.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    ring
  have hconst_F : ∀ τ ∈ Set.Ioo r t, F τ = F s := by
    intro τ hτ
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun q hq => (hderiv q hq).differentiableAt.differentiableWithinAt)
      (fun q hq => (hderiv q hq).deriv) hτ ⟨hrs, hst⟩
  -- Right limit `τ ↑ t` yields `F s = K' x t z r`
  have h_right : K' x t z r = F s := by
    have hs_car : s ∈ D.carrier := hIcc ⟨hrs.le, hst.le⟩
    obtain ⟨C, hCnonneg, hC⟩ := exists_bound_conjHeat_opNorm hD hS hK hsm x hs_car ht hst
    have hlim_phi : Tendsto (fun τ => ∫ y, K' y t z r * K x t y τ ∂μ τ) (𝓝[Set.Ico s t] t)
        (𝓝 (K' x t z r)) := by
      have h1 := hK.conj_heat_terminal x t ht (fun y => K' y t z r)
        (hK'.sliceSmooth_left z r hr t ht hrt).continuous
      refine h1.mono_left (nhdsWithin_mono t ?_)
      intro τ hτ
      exact ⟨hIcc ⟨hrs.le.trans hτ.1, hτ.2.le⟩, hτ.2⟩
    have hlim_F : Tendsto F (𝓝[Set.Ioo s t] t) (𝓝 (K' x t z r)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hε2 : 0 < ε / 2 := half_pos hε
      let δ : Real := ε / (2 * (C + 1))
      have hδ : 0 < δ := div_pos hε (by linarith)
      have h_unif := eventually_dist_lt_of_continuousOn
        (K := Set.Icc s t) (f := fun τ y => K' y τ z r)
        ((hsm'.jointCont_left z r hr).mono (Set.prod_mono
          (fun τ (hτ : τ ∈ Set.Icc s t) => ⟨hIcc ⟨hrs.le.trans hτ.1, hτ.2⟩,
            lt_of_lt_of_le hrs hτ.1⟩) Set.Subset.rfl))
        (⟨hst.le, le_rfl⟩ : t ∈ Set.Icc s t) hδ
      have h_unif' : ∀ᶠ τ in 𝓝[Set.Ioo s t] t, ∀ y : M, |K' y τ z r - K' y t z r| < δ :=
        h_unif.filter_mono (nhdsWithin_mono t Set.Ioo_subset_Icc_self)
      have h_phi' : ∀ᶠ τ in 𝓝[Set.Ioo s t] t,
          dist (∫ y, K' y t z r * K x t y τ ∂μ τ) (K' x t z r) < ε / 2 :=
        (hlim_phi.eventually (Metric.ball_mem_nhds _ hε2)).filter_mono
          (nhdsWithin_mono t Set.Ioo_subset_Ico_self)
      filter_upwards [h_unif', h_phi', self_mem_nhdsWithin] with τ hτ_unif hτ_phi hτIoo
      have _ : IsFiniteMeasure (μ τ) :=
        riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) (S.base.metric τ)
      have hτ_car : τ ∈ D.carrier := hIcc ⟨hrs.le.trans hτIoo.1.le, hτIoo.2.le⟩
      have hψ_cont : Continuous (fun y : M => K' y τ z r - K' y t z r) :=
        ((hK'.sliceSmooth_left z r hr τ hτ_car (hrs.trans hτIoo.1)).continuous).sub
          ((hK'.sliceSmooth_left z r hr t ht hrt).continuous)
      let ψ : C(M, Real) := ⟨fun y => K' y τ z r - K' y t z r, hψ_cont⟩
      have hψ_norm : ‖ψ‖ ≤ δ := (ψ.norm_le hδ.le).mpr fun y => (hτ_unif y).le
      have hK_cont : Continuous (fun y : M => K x t y τ) :=
        (hK.sliceSmooth_right x t ht τ hτ_car hτIoo.2).continuous
      have hK'_cont : Continuous (fun y : M => K' y t z r) :=
        (hK'.sliceSmooth_left z r hr t ht hrt).continuous
      have hintF : Integrable (fun y => K x t y τ * K' y τ z r) (μ τ) :=
        (hK_cont.mul ((hK'.sliceSmooth_left z r hr τ hτ_car
          (hrs.trans hτIoo.1)).continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun y => K' y t z r * K x t y τ) (μ τ) :=
        (hK'_cont.mul hK_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hsplit : F τ - ∫ y, K' y t z r * K x t y τ ∂μ τ = ∫ y, ψ y * K x t y τ ∂μ τ := by
        rw [← integral_sub hintF hint2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        change K x t y τ * K' y τ z r - K' y t z r * K x t y τ =
          (K' y τ z r - K' y t z r) * K x t y τ
        ring
      have herr1 : |F τ - ∫ y, K' y t z r * K x t y τ ∂μ τ| ≤ C * δ := by
        rw [hsplit]
        exact (hC τ ⟨hτIoo.1.le, hτIoo.2⟩ ψ).trans
          (mul_le_mul_of_nonneg_left hψ_norm hCnonneg)
      have herr1' : |F τ - ∫ y, K' y t z r * K x t y τ ∂μ τ| < ε / 2 := by
        have hlt : C * δ < ε / 2 := by
          dsimp only [δ]
          rw [mul_div_assoc', div_lt_div_iff₀ (by linarith) zero_lt_two]
          nlinarith
        exact herr1.trans_lt hlt
      rw [Real.dist_eq] at hτ_phi ⊢
      calc
        |F τ - K' x t z r|
          ≤ |F τ - ∫ y, K' y t z r * K x t y τ ∂μ τ| +
              |∫ y, K' y t z r * K x t y τ ∂μ τ - K' x t z r| := abs_sub_le _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add herr1' hτ_phi
        _ = ε := add_halves ε
    have hconst_lim : Tendsto F (𝓝[Set.Ioo s t] t) (𝓝 (F s)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with τ hτ
        exact (hconst_F τ ⟨hrs.trans hτ.1, hτ.2⟩).symm)
    have _ : (𝓝[Set.Ioo s t] t).NeBot := by
      rw [mem_closure_iff_nhdsWithin_neBot.symm, closure_Ioo hst.ne]
      exact ⟨hst.le, le_rfl⟩
    exact (tendsto_nhds_unique hconst_lim hlim_F).symm
  -- Left limit `τ ↓ r` yields `F s = K x t z r`
  have h_left : K x t z r = F s := by
    have hs_car : s ∈ D.carrier := hIcc ⟨hrs.le, hst.le⟩
    have hw_cont : ContinuousOn (fun p : Real × M => K x t p.2 p.1) (Set.Icc r s ×ˢ Set.univ) :=
      (hsm.jointCont_right x t ht).mono (Set.prod_mono
        (fun τ (hτ : τ ∈ Set.Icc r s) => ⟨hIcc ⟨hτ.1, hτ.2.trans hst.le⟩,
          lt_of_le_of_lt hτ.2 hst⟩) Set.Subset.rfl)
    have hlim_F : Tendsto F (𝓝[Set.Ioo r s] r) (𝓝 (K x t z r)) := by
      have hlim := tendsto_integral_fwdHeat_mul_right (w := fun τ y => K x t y τ)
        hD hS hK' hsm' z hr hs_car hrs hw_cont
      refine hlim.congr' (Filter.Eventually.of_forall fun τ => ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      ring
    have hconst_lim : Tendsto F (𝓝[Set.Ioo r s] r) (𝓝 (F s)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with τ hτ
        exact (hconst_F τ ⟨hτ.1, hτ.2.trans hst⟩).symm)
    have _ : (𝓝[Set.Ioo r s] r).NeBot := by
      rw [mem_closure_iff_nhdsWithin_neBot.symm, closure_Ioo hrs.ne]
      exact ⟨le_rfl, hrs.le⟩
    exact (tendsto_nhds_unique hconst_lim hlim_F).symm
  exact ⟨h_right, h_left⟩

private lemma conjHeat_pairing_nonneg_at_terminal_boundaryless
    [BoundarylessManifold I M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    {K : M → Real → M → Real → Real}
    (hK : IsHeatKernel (I := I) S K) (hsm : IsHeatKernelSmooth (I := I) D K)
    {s₀ T : Real} (hs₀ : s₀ ∈ D.carrier) (hT : T ∈ D.carrier) (hsT : s₀ < T)
    (y₀ : M) {f : M → Real} {w : Real → M → Real}
    (hw_cont : ContinuousOn (fun q : Real × M => w q.1 q.2) (Set.Icc s₀ T ×ˢ Set.univ))
    (hw_smooth : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : Real × M => w q.1 q.2) (Set.Ioo s₀ T ×ˢ Set.univ))
    (hw_eq : ∀ q ∈ Set.Ioo s₀ T, ∀ z : M,
      HasDerivAt (fun q' => w q' z)
        (-laplacianAt (I := I) (flowG (I := I) S) q (w q) z + S.scalar q z * w q z) q)
    (hw_T : ∀ z : M, w T z = f z)
    (hw_s₀ : 0 ≤ w s₀ y₀) :
    0 ≤ ∫ z, K z T y₀ s₀ * f z
      ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric T) := by
  let μ (τ : Real) := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric τ)
  have hIcc_st : Set.Icc s₀ T ⊆ D.carrier := icc_subset_carrier_of_isGenuine hD hs₀ hT
  have hIoo_sub : Set.Ioo s₀ T ⊆ D.regular := ioo_subset_regular_of_isGenuine hD hs₀ hT
  let F : Real → Real := fun r => ∫ z, K z r y₀ s₀ * w r z ∂μ r
  have hderiv (r : Real) (hr : r ∈ Set.Ioo s₀ T) : HasDerivAt F 0 r := by
    have hu_eq (q : Real) (hq : q ∈ Set.Ioo s₀ T) (z : M) :
        HasDerivAt (fun q' => K z q' y₀ s₀)
          (laplacianAt (I := I) (flowG (I := I) S) q (fun z' => K z' q y₀ s₀) z) q :=
      hK.heat_eq_regular y₀ hs₀ (hIoo_sub hq) hq.1 z
    have hsm_u : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => K p.2 p.1 y₀ s₀) (Set.Ioo s₀ T ×ˢ Set.univ) :=
      (hsm.jointSmooth_left y₀ s₀ hs₀).mono
        (Set.prod_mono (fun q hq => ⟨hIoo_sub hq, hq.1⟩) Set.Subset.rfl)
    exact integral_mul_hasDerivAt_zero_of_heat_conjHeat hS isOpen_Ioo hIoo_sub
      hsm_u hw_smooth hu_eq hw_eq hr
  let m : Real := (s₀ + T) / 2
  have hm_mem : m ∈ Set.Ioo s₀ T := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hconst_F : ∀ r ∈ Set.Ioo s₀ T, F r = F m := fun r hr =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun q hq => (hderiv q hq).differentiableAt.differentiableWithinAt)
      (fun q hq => (hderiv q hq).deriv) hr hm_mem
  have hF_T : F T = F m := by
    have hsub : Set.Icc m T ⊆ D.carrier ∩ Set.Ioi s₀ := fun r hr =>
      ⟨hIcc_st ⟨hm_mem.1.le.trans hr.1, hr.2⟩, lt_of_lt_of_le hm_mem.1 hr.1⟩
    have hprod_cont : ContinuousOn (fun p : Real × M => K p.2 p.1 y₀ s₀ * w p.1 p.2)
        (Set.Icc m T ×ˢ Set.univ) :=
      ((hsm.jointCont_left y₀ s₀ hs₀).mono (Set.prod_mono hsub Set.Subset.rfl)).mul
        (hw_cont.mono (Set.prod_mono (fun r hr => ⟨hm_mem.1.le.trans hr.1, hr.2⟩) Set.Subset.rfl))
    have hF_cont : ContinuousOn F (Set.Icc m T) := by
      simpa only [F, μ, riemannianMeasureFamily_def, SolutionOn.family_metric] using
        integral_family_cont (I := I) (M := M) isCompact_Icc
          (gram_continuousOn_carrier hS (fun r hr => (hsub hr).1)) hprod_cont
    have heq_Ioo : Set.EqOn F (fun _ => F m) (Set.Ioo m T) :=
      fun r hr => hconst_F r ⟨hm_mem.1.trans hr.1, hr.2⟩
    have hclosed : Set.EqOn F (fun _ => F m) (Set.Icc m T) :=
      heq_Ioo.of_subset_closure hF_cont continuousOn_const Set.Ioo_subset_Icc_self
        (by rw [closure_Ioo hm_mem.2.ne])
    exact hclosed ⟨hm_mem.2.le, le_rfl⟩
  have hF_m : F m = w s₀ y₀ := by
    have hm_car : m ∈ D.carrier := hIcc_st ⟨hm_mem.1.le, hm_mem.2.le⟩
    have hw_cont_m : ContinuousOn (fun p : Real × M => w p.1 p.2) (Set.Icc s₀ m ×ˢ Set.univ) :=
      hw_cont.mono (Set.prod_mono (fun r hr => ⟨hr.1, hr.2.trans hm_mem.2.le⟩) Set.Subset.rfl)
    have hlim_F : Tendsto F (𝓝[Set.Ioo s₀ m] s₀) (𝓝 (w s₀ y₀)) := by
      have hlim := tendsto_integral_fwdHeat_mul_right hD hS hK hsm y₀ hs₀ hm_car
        hm_mem.1 hw_cont_m
      refine hlim.congr' (Filter.Eventually.of_forall fun r => ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      ring
    have hconst_lim : Tendsto F (𝓝[Set.Ioo s₀ m] s₀) (𝓝 (F m)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact (hconst_F r ⟨hr.1, hr.2.trans hm_mem.2⟩).symm)
    have _ : (𝓝[Set.Ioo s₀ m] s₀).NeBot := by
      rw [mem_closure_iff_nhdsWithin_neBot.symm, closure_Ioo hm_mem.1.ne]
      exact ⟨le_rfl, hm_mem.1.le⟩
    exact tendsto_nhds_unique hconst_lim hlim_F
  have heq : (∫ z, K z T y₀ s₀ * f z ∂μ T) = F T := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hw_T z]
  rw [heq, hF_T, hF_m]
  exact hw_s₀

private lemma nonneg_of_sub_le_step_boundaryless
    [BoundarylessManifold I M] [NeZero (Module.finrank Real E)]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    {K : M → Real → M → Real → Real}
    (hK : IsHeatKernel (I := I) S K) (hsm : IsHeatKernelSmooth (I := I) D K)
    {a b : Real} (hab : Set.Icc a b ⊆ D.regular)
    {ρ : Real}
    (hspan : ∀ (T : D.RegularTime), (T : Real) ∈ Set.Icc a b →
      ∀ h : Real, ∀ hh : 0 < h, h ≤ ρ → a ≤ (T : Real) - h →
        ∀ u0 : DifferentialGeometry.Integral.L2.SmoothCcTensor (S.family.metric (T : Real)) 0 0,
          ∃ V : Nat → Real →
              DifferentialGeometry.Analysis.Parabolic.TensorSpectral.TensorEigenIdx
                (I := I) (M := M) (S.family.metric (T : Real)) 0 0 → Real,
          ∃ phi : Nat → Nat,
          ∃ ulim : Real →
              DifferentialGeometry.Analysis.Parabolic.TensorSpectral.TensorEigenIdx
                (I := I) (M := M) (S.family.metric (T : Real)) 0 0 → Real,
            IsConjGalerkinSubseq (I := I) (M := M) S T h u0 V phi ulim ∧
            DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
              (RealTimeInterval.closed 0 h hh.le)
              (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real))
              (fun s x => (conjCoeff (I := I) (M := M) S ((T : Real) - s) : M → Real) x)
              (fun s x =>
                DifferentialGeometry.Analysis.Spectral.scalarSpecSum
                  (I := I) (M := M) (S.family.metric (T : Real))
                  (fun i r => ulim r i) s x))
    {C : Real}
    (hC : ∀ t ∈ Set.Icc a b, ∀ z : M, |(conjCoeff (I := I) (M := M) S t : M → Real) z| ≤ C)
    (x₀ : M) {T : Real} (hT : T ∈ Set.Icc a b) (y₀ : M) {s₀ : Real} (hs₀ : s₀ ∈ Set.Icc a b)
    (hsT : s₀ < T) (hstep : T - s₀ ≤ ρ) :
    0 ≤ K x₀ T y₀ s₀ := by
  classical
  let μ (τ : Real) := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric τ)
  have hT_reg : T ∈ D.regular := hab hT
  have hT_car : T ∈ D.carrier := D.regular_subset hT_reg
  have hs₀_car : s₀ ∈ D.carrier := D.regular_subset (hab hs₀)
  have hKcont : Continuous (fun z : M => K z T y₀ s₀) :=
    (hK.sliceSmooth_left y₀ s₀ hs₀_car T hT_car hsT).continuous
  by_contra hneg_ge
  have hneg : K x₀ T y₀ s₀ < 0 := lt_of_not_ge hneg_ge
  have hU : {z : M | K z T y₀ s₀ < 0} ∈ 𝓝 x₀ :=
    hKcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hneg)
  obtain ⟨f, _, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp hU
  let φ : C^∞⟮I, M; 𝓘(Real, Real), Real⟯ := ⟨f, f.contMDiff⟩
  let u0 : DifferentialGeometry.Integral.L2.SmoothCcTensor (S.family.metric T) 0 0 :=
    DifferentialGeometry.Analysis.Sobolev.scalarCc (I := I) (M := M) (S.family.metric T) φ
  let h : Real := T - s₀
  have hh : 0 < h := sub_pos.mpr hsT
  have hleft : a ≤ T - h := by dsimp only [h]; linarith [hs₀.1]
  obtain ⟨V, phi, ulim, hlim, hpot⟩ :=
    hspan ⟨T, hT_reg⟩ hT h hh hstep hleft u0
  let v : Real → M → Real := fun τ z =>
    DifferentialGeometry.Analysis.Spectral.scalarSpecSum
      (I := I) (M := M) (S.family.metric T) (fun i r => ulim r i) τ z
  have hv_init (z : M) : 0 ≤ v 0 z := by
    have h1 := congrFun (galerkinLim_initial (I := I) (M := M) hlim) z
    have h2 := congrFun (DifferentialGeometry.Analysis.Sobolev.scalar0_scalarCc
      (I := I) (M := M) (S.family.metric T) φ) z
    dsimp only [v]
    rw [h1, h2]
    exact f.nonneg
  have hV_upper : ∀ τ ∈ Set.Icc 0 h, ∀ z : M,
      (conjCoeff (I := I) (M := M) S (T - τ) : M → Real) z ≤ C := by
    intro τ hτ z
    have hmem : T - τ ∈ Set.Icc a b :=
      ⟨by linarith [hs₀.1, hτ.2], by linarith [hT.2, hτ.1]⟩
    exact (le_abs_self _).trans (hC (T - τ) hmem z)
  have hv_nonneg : ∀ τ ∈ Set.Icc 0 h, ∀ z : M, 0 ≤ v τ z :=
    DifferentialGeometry.Analysis.Parabolic.heat_pot_nonneg (I := I)
      (reverseFamily (I := I) (M := M) (flowG (I := I) S) T) hh.le
      (fun τ z => (conjCoeff (I := I) (M := M) S (T - τ) : M → Real) z) v hpot
      C hV_upper hv_init
  let w : Real → M → Real := reverseHeat T v
  have hw_s₀ : 0 ≤ w s₀ y₀ := by
    change 0 ≤ v (T - s₀) y₀
    exact hv_nonneg h ⟨hh.le, le_rfl⟩ y₀
  have hw_T (z : M) : w T z = f z := by
    change v (T - T) z = f z
    rw [sub_self]
    have h1 := congrFun (galerkinLim_initial (I := I) (M := M) hlim) z
    have h2 := congrFun (DifferentialGeometry.Analysis.Sobolev.scalar0_scalarCc
      (I := I) (M := M) (S.family.metric T) φ) z
    dsimp only [v]
    exact h1.trans h2
  have hpot' : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
      (RealTimeInterval.closed 0 h hh.le)
      (reverseFamily (I := I) (M := M) (flowG (I := I) S) T)
      (fun τ z => -S.scalar (T - τ) z) v :=
    { jointSmooth := hpot.jointSmooth
      jointCont := hpot.jointCont
      sliceSmooth := hpot.sliceSmooth
      equation := fun τ hτ z => by simpa only [conjCoeff_apply] using hpot.equation τ hτ z }
  have hrev_cont : Continuous (fun q : Real × M => (T - q.1, q.2)) :=
    (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hmaps_cont : Set.MapsTo (fun q : Real × M => (T - q.1, q.2))
      (Set.Icc s₀ T ×ˢ Set.univ)
      ((RealTimeInterval.closed 0 h hh.le).carrier ×ˢ Set.univ) :=
    fun q hq => ⟨⟨sub_nonneg.mpr hq.1.2, by dsimp only [h]; linarith [hq.1.1]⟩, mem_univ _⟩
  have hw_cont : ContinuousOn (fun q : Real × M => w q.1 q.2) (Set.Icc s₀ T ×ˢ Set.univ) := by
    have hcomp := hpot.jointCont.comp hrev_cont.continuousOn hmaps_cont
    exact hcomp.congr fun _ _ => rfl
  have hrev_smooth : ContMDiff (𝓘(Real, Real).prod I) (𝓘(Real, Real).prod I) ∞
      (fun q : Real × M => (T - q.1, q.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hmaps_smooth : Set.MapsTo (fun q : Real × M => (T - q.1, q.2))
      (Set.Ioo s₀ T ×ˢ Set.univ)
      ((RealTimeInterval.closed 0 h hh.le).regular ×ˢ Set.univ) :=
    fun q hq => ⟨⟨sub_pos.mpr hq.1.2, by dsimp only [h]; linarith [hq.1.1]⟩, mem_univ _⟩
  have hw_smooth : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : Real × M => w q.1 q.2) (Set.Ioo s₀ T ×ˢ Set.univ) := by
    have hcomp := hpot.jointSmooth.comp hrev_smooth.contMDiffOn hmaps_smooth
    exact hcomp.congr fun _ _ => rfl
  have hw_eq (q : Real) (hq : q ∈ Set.Ioo s₀ T) (z : M) :
      HasDerivAt (fun q' => w q' z)
        (-laplacianAt (I := I) (flowG (I := I) S) q (w q) z + S.scalar q z * w q z) q :=
    heat_pot_to_conj (RealTimeInterval.closed 0 h hh.le) (flowG (I := I) S) S.scalar v T q
      hpot' ⟨sub_pos.mpr hq.2, by dsimp only [h]; linarith [hq.1]⟩ z
  have hInt_nonneg : 0 ≤ ∫ z, K z T y₀ s₀ * f z ∂μ T :=
    conjHeat_pairing_nonneg_at_terminal_boundaryless hD hS hK hsm hs₀_car hT_car hsT y₀
      hw_cont hw_smooth hw_eq hw_T hw_s₀
  let _ : (μ T).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (S.base.metric T)
  have hG_cont : Continuous (fun z : M => -(K z T y₀ s₀ * f z)) :=
    (hKcont.mul f.contMDiff.continuous).neg
  have hG_int : Integrable (fun z : M => -(K z T y₀ s₀ * f z)) (μ T) :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (S.base.metric T) hG_cont (HasCompactSupport.of_compactSpace _)
  have hG_nonneg : 0 ≤ (fun z : M => -(K z T y₀ s₀ * f z)) := by
    intro z
    change 0 ≤ -(K z T y₀ s₀ * f z)
    by_cases hz : z ∈ tsupport f
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hf hz).le f.nonneg)
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, neg_zero]
  have hG_x₀ : -(K x₀ T y₀ s₀ * f x₀) ≠ 0 := by
    rw [f.eq_one, mul_one]
    exact neg_ne_zero.mpr hneg.ne
  have hpos := integral_pos_of_integrable_nonneg_nonzero hG_cont hG_int hG_nonneg hG_x₀
  rw [integral_neg] at hpos
  linarith

private lemma nonneg_boundaryless
    [BoundarylessManifold I M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    {K : M → Real → M → Real → Real}
    (hK : IsHeatKernel (I := I) S K) (hsm : IsHeatKernelSmooth (I := I) D K)
    (x : M) {t : Real} (ht : t ∈ D.carrier) (y : M) {s : Real} (hs : s ∈ D.carrier)
    (hst : s < t) :
    0 ≤ K x t y s := by
  by_cases hdim : Module.finrank Real E = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hdim
    have hsubH : Subsingleton H := I.injective.subsingleton
    have hsrc : (chartAt H x).source = {x} := by
      ext z
      refine ⟨fun hz => ?_, fun hz => ?_⟩
      · exact (chartAt H x).injOn hz (mem_chart_source H x) (Subsingleton.elim _ _)
      · rw [mem_singleton_iff.mp hz]
        exact mem_chart_source H x
    have hopen : IsOpen ({x} : Set M) := hsrc ▸ (chartAt H x).open_source
    have hclosed : IsClosed ({x} : Set M) := isClosed_singleton
    let φ : M → Real := Set.indicator {x} (fun _ => 1)
    have hφ_cont : Continuous φ := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z = x
      · subst z
        refine (continuousAt_const (y := (1 : Real))).congr ?_
        filter_upwards [hopen.mem_nhds rfl] with w hw
        simp [φ, mem_singleton_iff.mp hw]
      · refine (continuousAt_const (y := (0 : Real))).congr ?_
        filter_upwards [hclosed.isOpen_compl.mem_nhds hz] with w hw
        simp only [φ, Set.indicator_of_notMem hw]
    have hlap_zero (r : Real) (f : M → Real) (z : M) :
        laplacianAt (I := I) (flowG (I := I) S) r f z = 0 := by
      unfold laplacianAt laplacian divergence
      have _ : Subsingleton (TangentSpace I z) := hsub
      have hL : ((flowG (I := I) S).connection r
          (gradientFun ((flowG (I := I) S).metric r) f) z).toLinearMap = 0 :=
        Subsingleton.elim _ _
      rw [hL, map_zero]
    have hIoo : Set.Ioo s t ⊆ D.regular := ioo_subset_regular_of_isGenuine hD hs ht
    have hIcc : Set.Icc s t ⊆ D.carrier := icc_subset_carrier_of_isGenuine hD hs ht
    have hderiv (r : Real) (hr : r ∈ Set.Ioo s t) :
        HasDerivAt (fun r' => K x r' y s) 0 r := by
      simpa only [hlap_zero] using hK.heat_eq_regular y hs (hIoo hr) hr.1 x
    let m : Real := (s + t) / 2
    have hm_mem : m ∈ Set.Ioo s t := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hconst_Ioo : ∀ r ∈ Set.Ioo s t, K x r y s = K x m y s := fun r hr =>
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun q hq => (hderiv q hq).differentiableAt.differentiableWithinAt)
        (fun q hq => (hderiv q hq).deriv) hr hm_mem
    have hK_t : K x t y s = K x m y s := by
      have hsub_mt : Set.Icc m t ⊆ D.carrier ∩ Set.Ioi s :=
        fun r hr => ⟨hIcc ⟨hm_mem.1.le.trans hr.1, hr.2⟩, lt_of_lt_of_le hm_mem.1 hr.1⟩
      have hcont : ContinuousOn (fun r => K x r y s) (Set.Icc m t) :=
        (hsm.jointCont_left y s hs).comp (continuous_id.prodMk continuous_const).continuousOn
          (fun r hr => ⟨hsub_mt hr, mem_univ x⟩)
      have heq_Ioo : Set.EqOn (fun r => K x r y s) (fun _ => K x m y s) (Set.Ioo m t) :=
        fun r hr => hconst_Ioo r ⟨hm_mem.1.trans hr.1, hr.2⟩
      have hclosed_eq := heq_Ioo.of_subset_closure hcont continuousOn_const
        Set.Ioo_subset_Icc_self (by rw [closure_Ioo hm_mem.2.ne])
      exact hclosed_eq ⟨hm_mem.2.le, le_rfl⟩
    let μ (r : Real) := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric r)
    have hlim_lhs : Tendsto (fun r => ∫ z, φ z * K z r y s ∂μ r) (𝓝[Set.Ioo s t] s)
        (𝓝 (φ y)) := by
      refine (hK.heat_initial y s hs φ hφ_cont).mono_left (nhdsWithin_mono s ?_)
      intro r hr
      exact ⟨hIcc ⟨hr.1.le, hr.2.le⟩, hr.1⟩
    have hlim_mass : Tendsto (fun r => ∫ z, φ z ∂μ r) (𝓝[Set.Ioo s t] s)
        (𝓝 (∫ z, φ z ∂μ s)) := by
      have hcont_mass : ContinuousOn (fun r => ∫ z, φ z ∂μ r) (Set.Icc s t) := by
        simpa only [μ, riemannianMeasureFamily_def, SolutionOn.family_metric] using
          integral_family_cont (I := I) (M := M) isCompact_Icc
            (gram_continuousOn_carrier hS hIcc)
            (hφ_cont.comp continuous_snd).continuousOn
      exact (hcont_mass s ⟨le_rfl, hst.le⟩).mono_left
        (nhdsWithin_mono s Set.Ioo_subset_Icc_self)
    have hlim_rhs : Tendsto (fun r => K x t y s * ∫ z, φ z ∂μ r) (𝓝[Set.Ioo s t] s)
        (𝓝 (K x t y s * ∫ z, φ z ∂μ s)) :=
      tendsto_const_nhds.mul hlim_mass
    have hlim_lhs' : Tendsto (fun r => K x t y s * ∫ z, φ z ∂μ r) (𝓝[Set.Ioo s t] s)
        (𝓝 (φ y)) := by
      refine hlim_lhs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      by_cases hzx : z = x
      · subst z
        simp only [φ, Set.indicator_of_mem (mem_singleton x), one_mul, mul_one]
        exact (hconst_Ioo r hr).trans hK_t.symm
      · simp [φ, hzx]
    have _ : (𝓝[Set.Ioo s t] s).NeBot := by
      rw [mem_closure_iff_nhdsWithin_neBot.symm, closure_Ioo hst.ne]
      exact ⟨le_rfl, hst.le⟩
    have heq_val : K x t y s * ∫ z, φ z ∂μ s = φ y :=
      tendsto_nhds_unique hlim_rhs hlim_lhs'
    let _ : IsFiniteMeasureOnCompacts
        (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)) :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) (S.base.metric s)
    let _ : (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)).IsOpenPosMeasure :=
      riemannianVolumeMeasure_isOpenPosMeasure (S.base.metric s)
    have hφ_int : Integrable φ
        (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)) :=
      hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hφ_nonneg : 0 ≤ φ := fun z => Set.indicator_nonneg (fun _ _ => zero_le_one) z
    have hφ_x : φ x ≠ 0 := by simp [φ]
    have hmass_pos : 0 < ∫ z, φ z
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s) :=
      integral_pos_of_integrable_nonneg_nonzero hφ_cont hφ_int hφ_nonneg hφ_x
    have hφy_nonneg : 0 ≤ φ y := hφ_nonneg y
    rw [← heq_val] at hφy_nonneg
    exact nonneg_of_mul_nonneg_left hφy_nonneg hmass_pos
  · have : NeZero (Module.finrank Real E) := ⟨hdim⟩
    have hreg_nonneg {a b : Real} (hab : Set.Icc a b ⊆ D.regular) :
        ∀ {r₁ r₂ : Real}, r₁ ∈ Set.Icc a b → r₂ ∈ Set.Icc a b → r₁ < r₂ →
          ∀ x' y' : M, 0 ≤ K x' r₂ y' r₁ := by
      obtain ⟨ρ, hρpos, _, hspan⟩ := gallim_span (I := I) (M := M) S hS hab
      obtain ⟨C, _, hC⟩ := conjCoeff_span (I := I) (M := M) S hS hab
      have hstep : ∀ (n : Nat) {r₁ r₂ : Real}, r₁ ∈ Set.Icc a b → r₂ ∈ Set.Icc a b → r₁ < r₂ →
          r₂ - r₁ ≤ (n : Real) * ρ → ∀ x' y' : M, 0 ≤ K x' r₂ y' r₁ := by
        intro n
        induction n with
        | zero =>
          intro r₁ r₂ _ _ hlt hle
          simp only [Nat.cast_zero, zero_mul] at hle
          linarith
        | succ n ih =>
          intro r₁ r₂ hr₁ hr₂ hlt hle x' y'
          by_cases hsmall : r₂ - r₁ ≤ ρ
          · exact nonneg_of_sub_le_step_boundaryless hD hS hK hsm hab hspan hC
              x' hr₂ y' hr₁ hlt hsmall
          · push Not at hsmall
            let r : Real := r₁ + ρ
            have hr₁r : r₁ < r := by dsimp [r]; linarith
            have hrr₂ : r < r₂ := by dsimp [r]; linarith
            have hr_mem : r ∈ Set.Icc a b :=
              ⟨hr₁.1.trans hr₁r.le, hrr₂.le.trans hr₂.2⟩
            have hle_n : r₂ - r ≤ (n : Real) * ρ := by
              dsimp [r]
              push_cast at hle
              linarith
            have hsemi := (pairing_heatKernel_eq_boundaryless hD hS hK hsm hK hsm x' y'
              (D.regular_subset (hab hr₁)) (D.regular_subset (hab hr₂)) hr₁r hrr₂).1
            rw [hsemi]
            refine integral_nonneg fun z => mul_nonneg ?_ ?_
            · exact ih hr_mem hr₂ hrr₂ hle_n x' z
            · exact nonneg_of_sub_le_step_boundaryless hD hS hK hsm hab hspan hC
                z hr_mem y' hr₁ hr₁r (by dsimp [r]; linarith)
      intro r₁ r₂ hr₁ hr₂ hlt x' y'
      let n : Nat := Nat.ceil ((r₂ - r₁) / ρ)
      have hdiv : (r₂ - r₁) / ρ ≤ (n : Real) := Nat.le_ceil _
      have hle : r₂ - r₁ ≤ (n : Real) * ρ := (div_le_iff₀ hρpos).mp hdiv
      exact hstep n hr₁ hr₂ hlt hle x' y'
    let m : Real := (s + t) / 2
    have hm_lt : s < m ∧ m < t := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hIoo_reg : Set.Ioo s t ⊆ D.regular := ioo_subset_regular_of_isGenuine hD hs ht
    have hIcc_st : Set.Icc s t ⊆ D.carrier := icc_subset_carrier_of_isGenuine hD hs ht
    have hs'_nonneg : ∀ s' ∈ Set.Ioo s m, 0 ≤ K x t y s' := by
      intro s' hs'
      have hsub_mt : Set.Icc m t ⊆ D.carrier ∩ Set.Ioi s' := fun r hr =>
        ⟨hIcc_st ⟨hs'.1.le.trans (hs'.2.le.trans hr.1), hr.2⟩,
          lt_of_lt_of_le hs'.2 hr.1⟩
      have hcont_t : ContinuousOn (fun r => K x r y s') (Set.Icc m t) :=
        (hsm.jointCont_left y s' (hIcc_st ⟨hs'.1.le, (hs'.2.trans hm_lt.2).le⟩)).comp
          (continuous_id.prodMk continuous_const).continuousOn
          (fun r hr => ⟨hsub_mt hr, mem_univ x⟩)
      have hnonneg_Ioo : ∀ r ∈ Set.Ioo m t, 0 ≤ K x r y s' := by
        intro r hr
        have hIcc_sub : Set.Icc s' r ⊆ D.regular := fun q hq =>
          hIoo_reg ⟨lt_of_lt_of_le hs'.1 hq.1, lt_of_le_of_lt hq.2 hr.2⟩
        exact hreg_nonneg hIcc_sub (left_mem_Icc.mpr (hs'.2.trans hr.1).le)
          (right_mem_Icc.mpr (hs'.2.trans hr.1).le) (hs'.2.trans hr.1) x y
      have hlim_nonneg : ∀ᶠ r in 𝓝[Set.Ioo m t] t, 0 ≤ K x r y s' :=
        eventually_nhdsWithin_of_forall hnonneg_Ioo
      have ht_mem : t ∈ Set.Icc m t := ⟨hm_lt.2.le, le_rfl⟩
      have hlim : Tendsto (fun r => K x r y s') (𝓝[Set.Ioo m t] t) (𝓝 (K x t y s')) :=
        (hcont_t t ht_mem).mono_left (nhdsWithin_mono t Set.Ioo_subset_Icc_self)
      have _ : (𝓝[Set.Ioo m t] t).NeBot := by
        rw [mem_closure_iff_nhdsWithin_neBot.symm, closure_Ioo hm_lt.2.ne]
        exact ⟨hm_lt.2.le, le_rfl⟩
      exact ge_of_tendsto hlim hlim_nonneg
    have hsub_sm : Set.Icc s m ⊆ D.carrier ∩ Set.Iio t := fun r hr =>
      ⟨hIcc_st ⟨hr.1, hr.2.trans hm_lt.2.le⟩, lt_of_le_of_lt hr.2 hm_lt.2⟩
    have hcont_s : ContinuousOn (fun r => K x t y r) (Set.Icc s m) :=
      (hsm.jointCont_right x t ht).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr => ⟨hsub_sm hr, mem_univ y⟩)
    have hlim_s : Tendsto (fun r => K x t y r) (𝓝[Set.Ioo s m] s) (𝓝 (K x t y s)) :=
      (hcont_s s ⟨le_rfl, hm_lt.1.le⟩).mono_left
        (nhdsWithin_mono s Set.Ioo_subset_Icc_self)
    have _ : (𝓝[Set.Ioo s m] s).NeBot := by
      rw [mem_closure_iff_nhdsWithin_neBot.symm, closure_Ioo hm_lt.1.ne]
      exact ⟨le_rfl, hm_lt.1.le⟩
    exact ge_of_tendsto hlim_s (eventually_nhdsWithin_of_forall hs'_nonneg)

private lemma positive_boundaryless
    [BoundarylessManifold I M] [ConnectedSpace M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    {K : M → Real → M → Real → Real}
    (hK : IsHeatKernel (I := I) S K) (hsm : IsHeatKernelSmooth (I := I) D K)
    (x : M) {t : Real} (ht : t ∈ D.carrier) (y : M) {s : Real} (hs : s ∈ D.carrier)
    (hst : s < t) :
    0 < K x t y s := by
  let μ (τ : Real) := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric τ)
  let r₂ : Real := (s + t) / 2
  have hsr₂ : s < r₂ := by dsimp [r₂]; linarith
  have hr₂t : r₂ < t := by dsimp [r₂]; linarith
  have hIoo : Set.Ioo s t ⊆ D.regular := ioo_subset_regular_of_isGenuine hD hs ht
  have hIcc : Set.Icc s t ⊆ D.carrier := icc_subset_carrier_of_isGenuine hD hs ht
  have hr₂_car : r₂ ∈ D.carrier := hIcc ⟨hsr₂.le, hr₂t.le⟩
  have hunit := unitMass_boundaryless hD hS hK hsm x t ht r₂ hr₂_car hr₂t
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : M, 0 < K x t z₀ r₂ := by
    by_contra hall
    push Not at hall
    have hzero : ∀ z : M, K x t z r₂ = 0 := fun z =>
      le_antisymm (hall z) (nonneg_boundaryless hD hS hK hsm x ht z hr₂_car hr₂t)
    simp only [hzero, integral_zero] at hunit
    exact zero_ne_one hunit
  have hinit1 : Tendsto (fun τ => ∫ z, K z τ y s ∂μ τ) (𝓝[D.carrier ∩ Set.Ioi s] s) (𝓝 1) := by
    simpa only [one_mul] using hK.heat_initial y s hs (fun _ => 1) continuous_const
  have hinit1' : Tendsto (fun τ => ∫ z, K z τ y s ∂μ τ) (𝓝[Set.Ioo s r₂] s) (𝓝 1) :=
    hinit1.mono_left (nhdsWithin_mono s fun τ hτ => ⟨hIcc ⟨hτ.1.le, (hτ.2.trans hr₂t).le⟩, hτ.1⟩)
  have _ : (𝓝[Set.Ioo s r₂] s).NeBot := by
    rw [mem_closure_iff_nhdsWithin_neBot.symm, closure_Ioo hsr₂.ne]
    exact ⟨le_rfl, hsr₂.le⟩
  have hev_half : ∀ᶠ τ in 𝓝[Set.Ioo s r₂] s, (1 / 2 : Real) < ∫ z, K z τ y s ∂μ τ :=
    hinit1'.eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨r₁, hr₁_half, hr₁_mem⟩ := (hev_half.and self_mem_nhdsWithin).exists
  have hr₁_car : r₁ ∈ D.carrier := hIcc ⟨hr₁_mem.1.le, (hr₁_mem.2.trans hr₂t).le⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : M, 0 < K w₀ r₁ y s := by
    by_contra hall
    push Not at hall
    have hzero : ∀ w : M, K w r₁ y s = 0 := fun w =>
      le_antisymm (hall w) (nonneg_boundaryless hD hS hK hsm w hr₁_car y hs hr₁_mem.1)
    simp only [hzero, integral_zero] at hr₁_half
    norm_num at hr₁_half
  let r₃ : Real := (r₂ + t) / 2
  have hr₂r₃ : r₂ < r₃ := by dsimp [r₃]; linarith
  have hr₃t : r₃ < t := by dsimp [r₃]; linarith
  let T : Real := r₃ - r₁
  have hTpos : 0 < T := by dsimp [T]; linarith [hr₁_mem.2]
  let τ : Real := r₂ - r₁
  have hτ_mem : τ ∈ Set.Ioo 0 T := ⟨sub_pos.mpr hr₁_mem.2, by dsimp [τ, T]; linarith⟩
  let S' := S.timeShift r₁
  let G := flowG (I := I) S'
  let u : Real → M → Real := fun q z => K z (r₁ + q) y s
  have hS' : IsSolutionOn (I := I) S' := isSolutionOn_timeShift hS r₁
  have hu_sol : DifferentialGeometry.Analysis.Parabolic.IsHeatOn
      (RealTimeInterval.closed 0 T hTpos.le) G u := by
    have hshift_smooth : ContMDiff (𝓘(Real, Real).prod I) (𝓘(Real, Real).prod I) ∞
        (fun p : Real × M => (r₁ + p.1, p.2)) :=
      (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
    have hshift_cont : Continuous (fun p : Real × M => (r₁ + p.1, p.2)) :=
      (continuous_const.add continuous_fst).prodMk continuous_snd
    refine
      { jointSmooth := (hsm.jointSmooth_left y s hs).comp hshift_smooth.contMDiffOn ?_
        jointCont := (hsm.jointCont_left y s hs).comp hshift_cont.continuousOn ?_
        sliceSmooth := fun q hq => ?_
        equation := fun q hq z => ?_ }
    · intro p hp
      have hmem : r₁ + p.1 ∈ Set.Ioo s t := ⟨by linarith [hp.1.1, hr₁_mem.1],
        by dsimp [T] at hp; linarith [hp.1.2, hr₃t]⟩
      exact ⟨⟨hIoo hmem, hmem.1⟩, mem_univ _⟩
    · intro p hp
      have h1 : s < r₁ + p.1 := by linarith [hp.1.1, hr₁_mem.1]
      have h2 : r₁ + p.1 < t := by dsimp [T] at hp; linarith [hp.1.2, hr₃t]
      exact ⟨⟨hIcc ⟨h1.le, h2.le⟩, h1⟩, mem_univ _⟩
    · have h1 : s < r₁ + q := by linarith [hq.1, hr₁_mem.1]
      have h2 : r₁ + q < t := by dsimp [T] at hq; linarith [hq.2, hr₃t]
      exact hK.sliceSmooth_left y s hs (r₁ + q) (hIcc ⟨h1.le, h2.le⟩) h1
    · have hmem : r₁ + q ∈ Set.Ioo s t := ⟨by linarith [hq.1, hr₁_mem.1],
        by dsimp [T] at hq; linarith [hq.2, hr₃t]⟩
      have hder := (hK.heat_eq_regular y hs (hIoo hmem) hmem.1 z).comp q
        ((hasDerivAt_id q).const_add r₁)
      have heq_metric : (flowG (I := I) S').metric q = (flowG (I := I) S).metric (r₁ + q) := by
        simp only [flowG, S', SolutionOn.timeShift, SolutionFamily.timeShift]
        rw [add_comm q r₁]
      have heq_conn : (flowG (I := I) S').connection q =
          (flowG (I := I) S).connection (r₁ + q) := by
        simp only [flowG]
        exact congrArg (leviCivitaConnection (I := I)) heq_metric
      simpa only [u, Function.comp_def, mul_one, zero_mul, add_zero, G, laplacianAt,
        heq_metric, heq_conn] using hder
  have hu_init : ∀ z : M, 0 ≤ u 0 z := fun z => by
    change 0 ≤ K z (r₁ + 0) y s
    rw [add_zero]
    exact nonneg_boundaryless hD hS hK hsm z hr₁_car y hs hr₁_mem.1
  have hu_w₀ : 0 < u 0 w₀ := by
    change 0 < K w₀ (r₁ + 0) y s
    rw [add_zero]
    exact hw₀
  have hG_smooth : MetricFamilySmoothOn (I := I) (M := M) (D.timeShift r₁)
      (G.restrict (D.timeShift r₁)).metric :=
    hS'.smoothMetric
  have hslab : Set.Icc 0 τ ⊆ (D.timeShift r₁).regular := fun q hq =>
    hIoo ⟨by linarith [hq.1, hr₁_mem.1], by dsimp [τ] at hq; linarith [hq.2, hr₂t]⟩
  have hconn : ∀ q ∈ Set.Icc 0 τ, G.connection q = leviCivitaConnection (I := I) (G.metric q) :=
    fun _ _ => rfl
  have hKw₀ : 0 < K z₀ r₂ y s := by
    have hpos :=
      DifferentialGeometry.Analysis.Parabolic.heat_pos_of_initial_pos_of_metricFamilySmoothOn
        (I := I) G hTpos.le u hu_sol hu_init hu_w₀ hτ_mem hG_smooth hslab hconn z₀
    simpa only [u, τ, add_sub_cancel] using hpos
  have hsemi := (pairing_heatKernel_eq_boundaryless hD hS hK hsm hK hsm x y
    hs ht hsr₂ hr₂t).1
  rw [hsemi]
  let _ : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric r₂)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) (S.base.metric r₂)
  let _ : (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric r₂)).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (S.base.metric r₂)
  have hf_cont : Continuous (fun z : M => K x t z r₂ * K z r₂ y s) :=
    ((hK.sliceSmooth_right x t ht r₂ hr₂_car hr₂t).continuous).mul
      ((hK.sliceSmooth_left y s hs r₂ hr₂_car hsr₂).continuous)
  have hf_int : Integrable (fun z : M => K x t z r₂ * K z r₂ y s)
      (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric r₂)) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf_nonneg : 0 ≤ (fun z : M => K x t z r₂ * K z r₂ y s) := fun z =>
    mul_nonneg (nonneg_boundaryless hD hS hK hsm x ht z hr₂_car hr₂t)
      (nonneg_boundaryless hD hS hK hsm z hr₂_car y hs hsr₂)
  have hf_z₀ : K x t z₀ r₂ * K z₀ r₂ y s ≠ 0 := (mul_pos hz₀ hKw₀).ne'
  exact integral_pos_of_integrable_nonneg_nonzero hf_cont hf_int hf_nonneg hf_z₀

private lemma off_component_eq_zero_boundaryless
    [BoundarylessManifold I M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    {K : M → Real → M → Real → Real}
    (hK : IsHeatKernel (I := I) S K) (hsm : IsHeatKernelSmooth (I := I) D K)
    (x : M) {t : Real} (ht : t ∈ D.carrier) (y : M) {s : Real} (hs : s ∈ D.carrier)
    (hst : s < t) (hy : y ∉ connectedComponent x) :
    K x t y s = 0 := by
  let : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  have hC_clopen : IsClopen (connectedComponent x) := isClopen_connectedComponent
  have hCc_clopen : IsClopen (connectedComponent x)ᶜ := hC_clopen.compl
  let φ : M → Real := Set.indicator (connectedComponent x)ᶜ (fun _ => 1)
  have hφ_ev_one {z : M} (hz : z ∈ (connectedComponent x)ᶜ) :
      φ =ᶠ[𝓝 z] fun _ => (1 : Real) := by
    filter_upwards [hCc_clopen.isOpen.mem_nhds hz] with w hw
    simp [φ, Set.indicator_of_mem hw]
  have hφ_ev_zero {z : M} (hz : z ∈ connectedComponent x) :
      φ =ᶠ[𝓝 z] fun _ => (0 : Real) := by
    filter_upwards [hC_clopen.isOpen.mem_nhds hz] with w hw
    simp [φ, Set.indicator_of_notMem (notMem_compl_iff.mpr hw)]
  have hφ_smooth : ContMDiff I 𝓘(Real, Real) ∞ φ := by
    intro z
    by_cases hz : z ∈ connectedComponent x
    · exact ((contMDiffAt_const (c := (0 : Real))).congr_of_eventuallyEq
        (hφ_ev_zero hz)).contMDiffWithinAt
    · exact ((contMDiffAt_const (c := (1 : Real))).congr_of_eventuallyEq
        (hφ_ev_one hz)).contMDiffWithinAt
  have hlap_zero (r : Real) (z : M) :
      laplacianAt (I := I) (flowG (I := I) S) r φ z = 0 := by
    unfold laplacianAt
    by_cases hz : z ∈ connectedComponent x
    · have heq := laplacian_congr_of_eventuallyEq ((flowG (I := I) S).connection r)
        ((flowG (I := I) S).metric r) hφ_smooth.contMDiffAt contMDiffAt_const (hφ_ev_zero hz)
      rw [heq, laplacian_const]
    · have heq := laplacian_congr_of_eventuallyEq ((flowG (I := I) S).connection r)
        ((flowG (I := I) S).metric r) hφ_smooth.contMDiffAt contMDiffAt_const (hφ_ev_one hz)
      rw [heq, laplacian_const]
  let μ (τ : Real) := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric τ)
  let m : Real → Real := fun τ => ∫ z, φ z * K x t z τ ∂μ τ
  have hIcc : Set.Icc s t ⊆ D.carrier := icc_subset_carrier_of_isGenuine hD hs ht
  have hIoo : Set.Ioo s t ⊆ D.regular := ioo_subset_regular_of_isGenuine hD hs ht
  have hderiv (τ : Real) (hτ : τ ∈ Set.Ioo s t) : HasDerivAt m 0 τ := by
    have hsub : Set.Ioo s t ⊆ D.regular ∩ Set.Iio t := fun r hr => ⟨hIoo hr, hr.2⟩
    have hu_eq (r : Real) (_ : r ∈ Set.Ioo s t) (z : M) :
        HasDerivAt (fun _ => φ z)
          (laplacianAt (I := I) (flowG (I := I) S) r φ z) r := by
      rw [hlap_zero]
      exact hasDerivAt_const r (φ z)
    have hv_eq (r : Real) (hr : r ∈ Set.Ioo s t) (z : M) :
        HasDerivAt (fun r' => K x t z r')
          (-laplacianAt (I := I) (flowG (I := I) S) r (fun z' => K x t z' r) z +
            S.scalar r z * K x t z r) r :=
      hK.conj_heat_eq_regular x ht (hIoo hr) hr.2 z
    have hsm_u : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => φ p.2) (Set.Ioo s t ×ˢ Set.univ) :=
      (hφ_smooth.comp contMDiff_snd).contMDiffOn
    have hsm_v : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => K x t p.2 p.1) (Set.Ioo s t ×ˢ Set.univ) :=
      (hsm.jointSmooth_right x t ht).mono (Set.prod_mono hsub Set.Subset.rfl)
    exact integral_mul_hasDerivAt_zero_of_heat_conjHeat hS isOpen_Ioo hIoo
      hsm_u hsm_v hu_eq hv_eq hτ
  let mid : Real := (s + t) / 2
  have hmid_mem : mid ∈ Set.Ioo s t := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hconst_Ioo : ∀ τ ∈ Set.Ioo s t, m τ = m mid := fun τ hτ =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr => (hderiv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hderiv r hr).deriv) hτ hmid_mem
  have hm_s : m s = m mid := by
    have hsub : Set.Icc s mid ⊆ D.carrier ∩ Set.Iio t :=
      fun r hr => ⟨hIcc ⟨hr.1, hr.2.trans hmid_mem.2.le⟩, lt_of_le_of_lt hr.2 hmid_mem.2⟩
    have hf : ContinuousOn (fun p : Real × M => φ p.2 * K x t p.2 p.1)
        (Set.Icc s mid ×ˢ Set.univ) :=
      (hφ_smooth.continuous.comp continuous_snd).continuousOn.mul
        ((hsm.jointCont_right x t ht).mono (Set.prod_mono hsub Set.Subset.rfl))
    have hm_cont : ContinuousOn m (Set.Icc s mid) := by
      simpa only [m, μ, riemannianMeasureFamily_def, SolutionOn.family_metric] using
        integral_family_cont (I := I) (M := M) isCompact_Icc
          (gram_continuousOn_carrier hS (fun r hr => (hsub hr).1)) hf
    have heq_Ioo : Set.EqOn m (fun _ => m mid) (Set.Ioo s mid) :=
      fun r hr => hconst_Ioo r ⟨hr.1, hr.2.trans hmid_mem.2⟩
    have hclosed := heq_Ioo.of_subset_closure hm_cont continuousOn_const
      Set.Ioo_subset_Icc_self (by rw [closure_Ioo hmid_mem.1.ne])
    exact hclosed ⟨le_rfl, hmid_mem.1.le⟩
  have hterm : Tendsto m (𝓝[Set.Ioo s t] t) (𝓝 0) := by
    have h1 := hK.conj_heat_terminal x t ht φ hφ_smooth.continuous
    have hφx : φ x = 0 := by
      simp [φ, Set.indicator_of_notMem (notMem_compl_iff.mpr mem_connectedComponent)]
    rw [hφx] at h1
    refine h1.mono_left (nhdsWithin_mono t fun r hr => ⟨hIcc ⟨hr.1.le, hr.2.le⟩, hr.2⟩)
  have hconst_lim : Tendsto m (𝓝[Set.Ioo s t] t) (𝓝 (m mid)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hconst_Ioo r hr).symm)
  have _ : (𝓝[Set.Ioo s t] t).NeBot := by
    rw [mem_closure_iff_nhdsWithin_neBot.symm, closure_Ioo hst.ne]
    exact ⟨hst.le, le_rfl⟩
  have hm_zero : m s = 0 := hm_s.trans (tendsto_nhds_unique hconst_lim hterm)
  by_contra hne
  let _ : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) (S.base.metric s)
  let _ : (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (S.base.metric s)
  have hprod_cont : Continuous (fun z : M => φ z * K x t z s) :=
    hφ_smooth.continuous.mul (hK.sliceSmooth_right x t ht s hs hst).continuous
  have hprod_int : Integrable (fun z : M => φ z * K x t z s)
      (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)) :=
    hprod_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hprod_nonneg : 0 ≤ (fun z : M => φ z * K x t z s) := fun z =>
    mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) z)
      (nonneg_boundaryless hD hS hK hsm x ht z hs hst)
  have hprod_y : φ y * K x t y s ≠ 0 := by
    dsimp only [φ]
    rw [Set.indicator_of_mem (mem_compl hy), one_mul]
    exact hne
  have hpos := integral_pos_of_integrable_nonneg_nonzero hprod_cont hprod_int hprod_nonneg hprod_y
  change 0 < m s at hpos
  linarith

end BoundarylessCore

section MainClosedManifold

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every smooth conjugate heat kernel on a closed Ricci flow over a genuine time interval has
unit mass on every earlier slice: `∫_M K(x, t; y, s) dg_s(y) = 1`. -/
theorem heatKernel_unitMass
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    {K : M → Real → M → Real → Real}
    (hK : IsHeatKernel (I := I) S K) (hsm : IsHeatKernelSmooth (I := I) D K) :
    IsHeatKernelUnitMass (I := I) S K := by
  let Φ : BoundarylessLift I M ≃ₘ^∞⟮𝓘(Real, E), I⟯ M :=
    BoundarylessLift.interiorDiffeomorph (I := I) (M := M)
  let _ : MeasurableSpace (BoundarylessLift I M) := borel (BoundarylessLift I M)
  let _ : BorelSpace (BoundarylessLift I M) := ⟨rfl⟩
  let S' := SolutionOn.pullback S Φ
  have hS' : IsSolutionOn (I := 𝓘(Real, E)) S' := hS.pullback S Φ
  let K' := liftHeatKernel Φ K
  have hK' : IsHeatKernel (I := 𝓘(Real, E)) S' K' := isHeatKernel_pullback Φ hK
  have hsm' : IsHeatKernelSmooth (I := 𝓘(Real, E)) D K' := isHeatKernelSmooth_pullback Φ hsm
  have hunit := unitMass_boundaryless hD hS' hK' hsm'
  intro x t ht s hs hst
  have hu := hunit (Φ.symm x) t ht s hs hst
  have hmeas_eq :
      riemannianVolumeMeasure (I := 𝓘(Real, E)) (M := BoundarylessLift I M) (S'.base.metric s) =
        Measure.map (Φ.symm : M → BoundarylessLift I M)
          (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)) :=
    riemannianVolumeMeasure_pullback_cross (S.base.metric s) Φ
  have hKcont : Continuous (fun y : BoundarylessLift I M => K' (Φ.symm x) t y s) :=
    ((hK.sliceSmooth_right (Φ (Φ.symm x)) t ht s hs hst).continuous).comp Φ.continuous
  rw [hmeas_eq, integral_map Φ.symm.continuous.aemeasurable hKcont.aestronglyMeasurable] at hu
  convert hu using 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [K', liftHeatKernel, Diffeomorph.apply_symm_apply]

/-- Every smooth conjugate heat kernel on a closed Ricci flow over a genuine time interval
satisfies the Chapman–Kolmogorov semigroup identity
`K(x, t; z, r) = ∫ K(x, t; y, s) K(y, s; z, r) dg_s(y)`. -/
theorem heatKernel_semigroup
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    {K : M → Real → M → Real → Real}
    (hK : IsHeatKernel (I := I) S K) (hsm : IsHeatKernelSmooth (I := I) D K) :
    IsHeatKernelSemigroup (I := I) S K := by
  let Φ : BoundarylessLift I M ≃ₘ^∞⟮𝓘(Real, E), I⟯ M :=
    BoundarylessLift.interiorDiffeomorph (I := I) (M := M)
  let _ : MeasurableSpace (BoundarylessLift I M) := borel (BoundarylessLift I M)
  let _ : BorelSpace (BoundarylessLift I M) := ⟨rfl⟩
  let S' := SolutionOn.pullback S Φ
  have hS' : IsSolutionOn (I := 𝓘(Real, E)) S' := hS.pullback S Φ
  let K' := liftHeatKernel Φ K
  have hK' : IsHeatKernel (I := 𝓘(Real, E)) S' K' := isHeatKernel_pullback Φ hK
  have hsm' : IsHeatKernelSmooth (I := 𝓘(Real, E)) D K' := isHeatKernelSmooth_pullback Φ hsm
  intro x t ht z r hr s hs hrs hst
  have hp := (pairing_heatKernel_eq_boundaryless hD hS' hK' hsm' hK' hsm'
    (Φ.symm x) (Φ.symm z) hr ht hrs hst).1
  have hmeas_eq :
      riemannianVolumeMeasure (I := 𝓘(Real, E)) (M := BoundarylessLift I M) (S'.base.metric s) =
        Measure.map (Φ.symm : M → BoundarylessLift I M)
          (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)) :=
    riemannianVolumeMeasure_pullback_cross (S.base.metric s) Φ
  have hprod_cont : Continuous (fun y : BoundarylessLift I M =>
      K' (Φ.symm x) t y s * K' y s (Φ.symm z) r) :=
    (((hK.sliceSmooth_right (Φ (Φ.symm x)) t ht s hs hst).continuous).comp Φ.continuous).mul
      (((hK.sliceSmooth_left (Φ (Φ.symm z)) r hr s hs hrs).continuous).comp Φ.continuous)
  rw [hmeas_eq, integral_map Φ.symm.continuous.aemeasurable hprod_cont.aestronglyMeasurable] at hp
  simp only [K', liftHeatKernel, Diffeomorph.apply_symm_apply] at hp
  exact hp

/-- Uniqueness of smooth conjugate heat kernels on a closed Ricci flow over a genuine time
interval: any two smooth heat kernels `K, K'` agree for all `x, y : M` and `s < t` in
`D.carrier`. -/
theorem heatKernel_unique
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    {K K' : M → Real → M → Real → Real}
    (hK : IsHeatKernel (I := I) S K) (hsm : IsHeatKernelSmooth (I := I) D K)
    (hK' : IsHeatKernel (I := I) S K') (hsm' : IsHeatKernelSmooth (I := I) D K')
    (x : M) {t : Real} (ht : t ∈ D.carrier) (z : M) {r : Real} (hr : r ∈ D.carrier)
    (hrt : r < t) :
    K' x t z r = K x t z r := by
  let Φ : BoundarylessLift I M ≃ₘ^∞⟮𝓘(Real, E), I⟯ M :=
    BoundarylessLift.interiorDiffeomorph (I := I) (M := M)
  let _ : MeasurableSpace (BoundarylessLift I M) := borel (BoundarylessLift I M)
  let _ : BorelSpace (BoundarylessLift I M) := ⟨rfl⟩
  let S' := SolutionOn.pullback S Φ
  have hS' : IsSolutionOn (I := 𝓘(Real, E)) S' := hS.pullback S Φ
  let K₁ := liftHeatKernel Φ K
  let K₂ := liftHeatKernel Φ K'
  have hK₁ : IsHeatKernel (I := 𝓘(Real, E)) S' K₁ := isHeatKernel_pullback Φ hK
  have hsm₁ : IsHeatKernelSmooth (I := 𝓘(Real, E)) D K₁ := isHeatKernelSmooth_pullback Φ hsm
  have hK₂ : IsHeatKernel (I := 𝓘(Real, E)) S' K₂ := isHeatKernel_pullback Φ hK'
  have hsm₂ : IsHeatKernelSmooth (I := 𝓘(Real, E)) D K₂ := isHeatKernelSmooth_pullback Φ hsm'
  let s : Real := (r + t) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hst : s < t := by dsimp [s]; linarith
  obtain ⟨h1, h2⟩ := pairing_heatKernel_eq_boundaryless hD hS' hK₁ hsm₁ hK₂ hsm₂
    (Φ.symm x) (Φ.symm z) hr ht hrs hst
  have h12 : K₂ (Φ.symm x) t (Φ.symm z) r = K₁ (Φ.symm x) t (Φ.symm z) r := h1.trans h2.symm
  simpa only [K₁, K₂, liftHeatKernel, Diffeomorph.apply_symm_apply] using h12

/-- Nonnegativity of any smooth conjugate heat kernel on a closed Ricci flow over a genuine time
interval: `0 ≤ K(x, t; y, s)` for all `x, y : M` and `s < t` in `D.carrier`. -/
theorem heatKernel_nonneg
    {D : RealTimeInterval} (hD : D.IsGenuine)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    {K : M → Real → M → Real → Real}
    (hK : IsHeatKernel (I := I) S K) (hsm : IsHeatKernelSmooth (I := I) D K)
    (x : M) {t : Real} (ht : t ∈ D.carrier) (y : M) {s : Real} (hs : s ∈ D.carrier)
    (hst : s < t) :
    0 ≤ K x t y s := by
  let Φ : BoundarylessLift I M ≃ₘ^∞⟮𝓘(Real, E), I⟯ M :=
    BoundarylessLift.interiorDiffeomorph (I := I) (M := M)
  let _ : MeasurableSpace (BoundarylessLift I M) := borel (BoundarylessLift I M)
  let _ : BorelSpace (BoundarylessLift I M) := ⟨rfl⟩
  let S' := SolutionOn.pullback S Φ
  have hS' : IsSolutionOn (I := 𝓘(Real, E)) S' := hS.pullback S Φ
  let K' := liftHeatKernel Φ K
  have hK' : IsHeatKernel (I := 𝓘(Real, E)) S' K' := isHeatKernel_pullback Φ hK
  have hsm' : IsHeatKernelSmooth (I := 𝓘(Real, E)) D K' := isHeatKernelSmooth_pullback Φ hsm
  have hnn := nonneg_boundaryless hD hS' hK' hsm' (Φ.symm x) ht (Φ.symm y) hs hst
  simpa only [K', liftHeatKernel, Diffeomorph.apply_symm_apply] using hnn

/-- Strict positivity of any smooth conjugate heat kernel on a closed connected manifold over a
genuine time interval, discharging `HeatKernelPositiveStatement`. -/
theorem heatKernel_positive [ConnectedSpace M] :
    HeatKernelPositiveStatement (E := E) (H := H) (I := I) (M := M) := by
  intro D hD S hS K hK hsm x t ht y s hs hst
  let Φ : BoundarylessLift I M ≃ₘ^∞⟮𝓘(Real, E), I⟯ M :=
    BoundarylessLift.interiorDiffeomorph (I := I) (M := M)
  let _ : MeasurableSpace (BoundarylessLift I M) := borel (BoundarylessLift I M)
  let _ : BorelSpace (BoundarylessLift I M) := ⟨rfl⟩
  let S' := SolutionOn.pullback S Φ
  have hS' : IsSolutionOn (I := 𝓘(Real, E)) S' := hS.pullback S Φ
  let K' := liftHeatKernel Φ K
  have hK' : IsHeatKernel (I := 𝓘(Real, E)) S' K' := isHeatKernel_pullback Φ hK
  have hsm' : IsHeatKernelSmooth (I := 𝓘(Real, E)) D K' := isHeatKernelSmooth_pullback Φ hsm
  have hpos := positive_boundaryless hD hS' hK' hsm' (Φ.symm x) ht (Φ.symm y) hs hst
  simpa only [K', liftHeatKernel, Diffeomorph.apply_symm_apply] using hpos

/-- Connected-component reduction of any smooth conjugate heat kernel on an arbitrary closed
manifold over a genuine time interval, discharging `HeatKernelComponentStatement`. -/
theorem heatKernel_component :
    HeatKernelComponentStatement (E := E) (H := H) (I := I) (M := M) := by
  intro D hD S hS K hK hsm x t ht y s hs hst
  let Φ : BoundarylessLift I M ≃ₘ^∞⟮𝓘(Real, E), I⟯ M :=
    BoundarylessLift.interiorDiffeomorph (I := I) (M := M)
  let _ : MeasurableSpace (BoundarylessLift I M) := borel (BoundarylessLift I M)
  let _ : BorelSpace (BoundarylessLift I M) := ⟨rfl⟩
  let S' := SolutionOn.pullback S Φ
  have hS' : IsSolutionOn (I := 𝓘(Real, E)) S' := hS.pullback S Φ
  let K' := liftHeatKernel Φ K
  have hK' : IsHeatKernel (I := 𝓘(Real, E)) S' K' := isHeatKernel_pullback Φ hK
  have hsm' : IsHeatKernelSmooth (I := 𝓘(Real, E)) D K' := isHeatKernelSmooth_pullback Φ hsm
  constructor
  · intro hy
    let U : TopologicalSpace.Opens (BoundarylessLift I M) :=
      DifferentialGeometry.connectedComponentOpen (I := 𝓘(Real, E)) (Φ.symm x)
    let : CompactSpace U :=
      DifferentialGeometry.connectedComponentOpen_compactSpace (I := 𝓘(Real, E)) (Φ.symm x)
    let : ConnectedSpace U :=
      DifferentialGeometry.connectedComponentOpen_connectedSpace (I := 𝓘(Real, E)) (Φ.symm x)
    let : LocallyConnectedSpace (BoundarylessLift I M) :=
      ChartedSpace.locallyConnectedSpace E (BoundarylessLift I M)
    have hU_clopen : IsClopen (U : Set (BoundarylessLift I M)) := isClopen_connectedComponent
    let _ : MeasurableSpace U := borel U
    let _ : BorelSpace U := ⟨rfl⟩
    let S_U :=
      DifferentialGeometry.CheegerGromovCompactness.solutionOnRestrictOpen
        (I := 𝓘(Real, E)) S' U
    have hS_U : IsSolutionOn (I := 𝓘(Real, E)) S_U :=
      DifferentialGeometry.CheegerGromovCompactness.isSolutionOn_restrictOpen
        (I := 𝓘(Real, E)) S' hS' U
    let K_U : U → Real → U → Real → Real := fun a t' b s' => K' a.1 t' b.1 s'
    have hval_smooth : ContMDiff 𝓘(Real, E) 𝓘(Real, E) ∞
        (Subtype.val : U → BoundarylessLift I M) :=
      contMDiff_subtype_val
    have h_ext_lem (φ : U → Real) (hφ : Continuous φ) :
        ∃ φ_ext : BoundarylessLift I M → Real, Continuous φ_ext ∧
          (∀ z : U, φ_ext z.1 = φ z) ∧
          (∀ z ∉ (U : Set (BoundarylessLift I M)), φ_ext z = 0) := by
      classical
      let φ_ext : BoundarylessLift I M → Real := fun z =>
        if hz : z ∈ (U : Set (BoundarylessLift I M)) then φ ⟨z, hz⟩ else 0
      have hU_cont : ContinuousOn φ_ext (U : Set (BoundarylessLift I M)) := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine hφ.congr fun ⟨z, hz⟩ => ?_
        rw [Set.domRestrict_apply]
        dsimp only [φ_ext]
        split_ifs with hz'
        · rfl
        · exact False.elim (hz' hz)
      have hUc_cont : ContinuousOn φ_ext (U : Set (BoundarylessLift I M))ᶜ :=
        continuousOn_const.congr fun z hz => by dsimp only [φ_ext]; rw [dite_eq_right hz]
      refine ⟨φ_ext, ?_, fun z => dite_eq_left z.2, fun z hz => dite_eq_right hz⟩
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ (U : Set (BoundarylessLift I M))
      · exact (hU_cont z hz).continuousAt (hU_clopen.isOpen.mem_nhds hz)
      · exact (hUc_cont z hz).continuousAt (hU_clopen.isClosed.isOpen_compl.mem_nhds hz)
    have hint_ext (r : Real) (g : BoundarylessLift I M → Real) (hg : Continuous g)
        (hg0 : ∀ z ∉ (U : Set (BoundarylessLift I M)), g z = 0) :
        (∫ z : U, g z.1 ∂riemannianVolumeMeasure (I := 𝓘(Real, E)) (M := U)
            (S_U.base.metric r)) =
          ∫ z : BoundarylessLift I M, g z ∂riemannianVolumeMeasure
            (I := 𝓘(Real, E)) (M := BoundarylessLift I M) (S'.base.metric r) := by
      have hmap := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_map_restrictOpen
        (I := 𝓘(Real, E)) (S'.base.metric r) U
      change Measure.map (Subtype.val : U → BoundarylessLift I M)
          (riemannianVolumeMeasure (I := 𝓘(Real, E)) (M := U) (S_U.base.metric r)) =
        (riemannianVolumeMeasure (I := 𝓘(Real, E)) (M := BoundarylessLift I M)
          (S'.base.metric r)).restrict (U : Set (BoundarylessLift I M)) at hmap
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg0, ← hmap]
      exact (integral_map continuous_subtype_val.aemeasurable hg.aestronglyMeasurable).symm
    have hK_U : IsHeatKernel (I := 𝓘(Real, E)) S_U K_U := by
      refine
        { sliceSmooth_left := fun b s' hs' t' ht' hs't' =>
            (hK'.sliceSmooth_left b.1 s' hs' t' ht' hs't').comp hval_smooth
          sliceSmooth_right := fun a t' ht' s' hs' hs't' =>
            (hK'.sliceSmooth_right a.1 t' ht' s' hs' hs't').comp hval_smooth
          heat_eq := fun b s' hs' t' ht' hs't' a => ?_
          heat_initial := fun b s' hs' φ hφ => ?_
          conj_heat_eq := fun a t' ht' s' hs' hs't' b => ?_
          conj_heat_terminal := fun a t' ht' φ hφ => ?_ }
      · have heq := hK'.heat_eq b.1 s' hs' t' ht' hs't' a.1
        have hlap : laplacianAt (I := 𝓘(Real, E)) (flowG (I := 𝓘(Real, E)) S_U) t'
              (fun a' => K_U a' t' b s') a =
            laplacianAt (I := 𝓘(Real, E)) (flowG (I := 𝓘(Real, E)) S') t'
              (fun a' => K' a' t' b.1 s') a.1 := by
          unfold laplacianAt
          exact laplacian_restrictOpen (S'.base.metric t') U
            (fun a' => K' a' t' b.1 s') (hK'.sliceSmooth_left b.1 s' hs' t' ht' hs't') a
        rw [hlap]
        exact heq
      · obtain ⟨φ_ext, hφ_cont, hφ_in, hφ_out⟩ := h_ext_lem φ hφ
        have hlim := hK'.heat_initial b.1 s' hs' φ_ext hφ_cont
        rw [hφ_in b] at hlim
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t' ht'
        have hKcont : Continuous (fun z => K' z t' b.1 s') :=
          (hK'.sliceSmooth_left b.1 s' hs' t' ht'.1 ht'.2).continuous
        refine (hint_ext t' (fun z => φ_ext z * K' z t' b.1 s')
          (hφ_cont.mul hKcont) ?_).symm.trans ?_
        · intro z hz
          simp [hφ_out z hz]
        · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          dsimp only
          rw [hφ_in z]
      · have heq := hK'.conj_heat_eq a.1 t' ht' s' hs' hs't' b.1
        have hlap : laplacianAt (I := 𝓘(Real, E)) (flowG (I := 𝓘(Real, E)) S_U) s'
              (fun b' => K_U a t' b' s') b =
            laplacianAt (I := 𝓘(Real, E)) (flowG (I := 𝓘(Real, E)) S') s'
              (fun b' => K' a.1 t' b' s') b.1 := by
          unfold laplacianAt
          exact laplacian_restrictOpen (S'.base.metric s') U
            (fun b' => K' a.1 t' b' s') (hK'.sliceSmooth_right a.1 t' ht' s' hs' hs't') b
        have hR : S_U.scalar s' b = S'.scalar s' b.1 :=
          DifferentialGeometry.CheegerGromovCompactness.scalar_restrictOpen
            (I := 𝓘(Real, E)) S' U s' b
        rw [hlap, hR]
        exact heq
      · obtain ⟨φ_ext, hφ_cont, hφ_in, hφ_out⟩ := h_ext_lem φ hφ
        have hlim := hK'.conj_heat_terminal a.1 t' ht' φ_ext hφ_cont
        rw [hφ_in a] at hlim
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s' hs'
        have hKcont : Continuous (fun z => K' a.1 t' z s') :=
          (hK'.sliceSmooth_right a.1 t' ht' s' hs'.1 hs'.2).continuous
        refine (hint_ext s' (fun z => φ_ext z * K' a.1 t' z s')
          (hφ_cont.mul hKcont) ?_).symm.trans ?_
        · intro z hz
          simp [hφ_out z hz]
        · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          dsimp only
          rw [hφ_in z]
    have hprodSmooth : ContMDiff (𝓘(Real, Real).prod 𝓘(Real, E))
        (𝓘(Real, Real).prod 𝓘(Real, E)) ∞ (fun q : Real × U => (q.1, q.2.1)) :=
      contMDiff_fst.prodMk (hval_smooth.comp contMDiff_snd)
    have hprodCont : Continuous (fun q : Real × U => (q.1, q.2.1)) := hprodSmooth.continuous
    have hquadSmooth :
        ContMDiff ((𝓘(Real, Real).prod 𝓘(Real, E)).prod (𝓘(Real, Real).prod 𝓘(Real, E)))
          ((𝓘(Real, Real).prod 𝓘(Real, E)).prod (𝓘(Real, Real).prod 𝓘(Real, E))) ∞
          (fun p : (Real × U) × (Real × U) => ((p.1.1, p.1.2.1), (p.2.1, p.2.2.1))) :=
      (hprodSmooth.comp contMDiff_fst).prodMk (hprodSmooth.comp contMDiff_snd)
    have hsm_U : IsHeatKernelSmooth (I := 𝓘(Real, E)) D K_U :=
      { jointSmooth_left := fun b s' hs' =>
          (hsm'.jointSmooth_left b.1 s' hs').comp hprodSmooth.contMDiffOn
            (fun q hq => ⟨hq.1, mem_univ _⟩)
        jointCont_left := fun b s' hs' =>
          (hsm'.jointCont_left b.1 s' hs').comp hprodCont.continuousOn
            (fun q hq => ⟨hq.1, mem_univ _⟩)
        jointSmooth_right := fun a t' ht' =>
          (hsm'.jointSmooth_right a.1 t' ht').comp hprodSmooth.contMDiffOn
            (fun q hq => ⟨hq.1, mem_univ _⟩)
        jointCont_right := fun a t' ht' =>
          (hsm'.jointCont_right a.1 t' ht').comp hprodCont.continuousOn
            (fun q hq => ⟨hq.1, mem_univ _⟩)
        jointSmooth_all := hsm'.jointSmooth_all.comp hquadSmooth.contMDiffOn (fun p hp => hp) }
    have hy' : Φ.symm y ∈ connectedComponent (Φ.symm x) := by
      apply Φ.symm.continuous.image_connectedComponent_subset
      exact ⟨y, hy, rfl⟩
    have hpos := heatKernel_positive (E := E) (H := E) (I := 𝓘(Real, E)) (M := U)
      D hD S_U hS_U K_U hK_U hsm_U ⟨Φ.symm x, mem_connectedComponent⟩ t ht ⟨Φ.symm y, hy'⟩ s hs hst
    simpa only [K_U, K', liftHeatKernel, Diffeomorph.apply_symm_apply] using hpos
  · intro hy
    have hy' : Φ.symm y ∉ connectedComponent (Φ.symm x) := by
      intro hmem
      apply hy
      have himg : Φ (Φ.symm y) ∈ connectedComponent (Φ (Φ.symm x)) := by
        apply Φ.continuous.image_connectedComponent_subset
        exact ⟨Φ.symm y, hmem, rfl⟩
      simpa only [Diffeomorph.apply_symm_apply] using himg
    have h0 := off_component_eq_zero_boundaryless hD hS' hK' hsm' (Φ.symm x) ht (Φ.symm y) hs
      hst hy'
    simpa only [K', liftHeatKernel, Diffeomorph.apply_symm_apply] using h0

end MainClosedManifold

end DifferentialGeometry.RicciFlow

end
