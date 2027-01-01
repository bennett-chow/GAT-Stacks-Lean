/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardClassical

/-! # Physical energy and dissipation on the original open manifold -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Identification of the minimal spatial gradient at almost every clock
and of the physical scalar dissipation on the open interval. -/
def nativeForwardPhysicalBalance {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT)
    (V : timeL2 (TensorH1Compl (S.family.metric c) 0 0) T)
    (u : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)))
    (f : ℝ → M → ℝ) : Prop :=
  let q := S.family.metric c
  let g := fun t => S.family.metric (c - T + t)
  let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    F.metricBound (c - T + t) ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
  let pt := projIcc 0 T hT.le
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  let e := scalarMetricFamilyEnergy q g hb
  let ν := volume.restrict (Ioo 0 T)
  let Y := fun t => ∫ x, f t x ^ 2 ∂μ t
  let G := fun t => ∫ x, normGradSqFun (g t) (f t) x ∂μ t
  let R := fun t => ∫ x, metricScalarAt (g t) x * f t x ^ 2 ∂μ t
  (∀ t ∈ Ioo 0 T, Y t = ∫ x, u (pt t) x ^ 2 ∂μ t) ∧
    (∀ᵐ t ∂ν, ∃ ht : t ∈ Icc (0 : ℝ) T,
      let a := scalarH1MetricEquiv q (g t) (hb t ht) (V t)
      ((fun x => (scalarGlobalGradient (g t) a x : E)) =ᵐ[μ t]
        fun x => (gradFun (g t) (f t) x : E)) ∧
      Integrable (normGradSqFun (g t) (f t)) (μ t) ∧ G t = e (pt t) (V t) (V t)) ∧
    Integrable Y ν ∧ Integrable G ν ∧ Integrable R ν ∧
    nativeInteriorDissipation 0 T Y (fun t => 2 * G t + R t)

/-- The physical first energy identity does not require any further spatial
integrability hypothesis on the smooth representative. -/
def nativeForwardPhysicalEnergyContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (F : NativeSlabEvolution (c := c) S hT) (V u),
      nativeForwardHeatPath S hT F V u →
      ∀ f, nativeForwardRepresentative S hT (c := c) u f →
        nativeForwardPhysicalBalance S hT F V u f

variable {D : RealTimeInterval}

-- Use H¹ locality as in ScalarWeakLaplacian, before any physical L² gradient estimate.
open private scalar_core_rep scalar_core_grad from
  RicciFlow.Analysis.Sobolev.ScalarWeakLaplacian in
private lemma smooth_gradient (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hr : f =ᵐ[riemannianVolumeMeasure I M g] scalarH1ToL2 g a) :
    (fun x => (scalarGlobalGradient g a x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      fun x => (gradFun g f x : E) := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K := CompactExhaustion.choice M
  let μ := riemannianVolumeMeasure I M g
  have hl (n : ℕ) : (fun x => (scalarGlobalGradient g a x : E)) =ᵐ[μ.restrict (K n)]
      fun x => (gradFun g f x : E) := by
    obtain ⟨χ, hχ, hz, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I
      (K.isCompact n).isClosed (K.subset_interior_succ n) (n := ⊤)
    have hc : HasCompactSupport (χ : M → ℝ) :=
      HasCompactSupport.of_support_subset_isCompact (K.isCompact (n + 1))
        (fun x hx => Classical.byContradiction fun h => hx (hz x h))
    let v := fun x => χ x * f x
    have hv : ContMDiff I 𝓘(ℝ) ∞ v := χ.contMDiff.mul hf
    have hvc : HasCompactSupport v := hc.mul_right
    let b := smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g v hv hvc⟩
    have he (x : M) (hx : x ∈ K n) : v =ᶠ[𝓝 x] f := by
      filter_upwards [hχ.filter_mono (nhds_le_nhdsSet hx)] with y hy
      simp only [v, hy, one_mul]
    have hm := ae_restrict_mem (μ := μ) (K.isCompact n).measurableSet
    have hl := scalarGlobalGradient_congr_restrict_of_representatives g (K n) a b f v hr
      (scalar_core_rep g v hv hvc) (hm.mono (fun x hx => (he x hx).self_of_nhds.symm))
    filter_upwards [hl, ae_restrict_of_ae (scalar_core_grad g v hv hvc), hm] with x ha hb hx
    rw [ha, hb]
    change gradFun g v x = gradFun g f x
    simp only [gradFun_def, (he x hx).mfderiv_eq]
    rfl
  have he := (ae_eq_restrict_iUnion_iff (fun n => K n) _ _).mpr hl
  simpa only [K.iUnion_eq, Measure.restrict_univ] using he

private lemma spatial_energy (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hr : f =ᵐ[riemannianVolumeMeasure I M g] scalarH1ToL2 g a) :
    let μ := riemannianVolumeMeasure I M g
    ((fun x => (scalarGlobalGradient g a x : E)) =ᵐ[μ] fun x => (gradFun g f x : E)) ∧
      Integrable (normGradSqFun g f) μ ∧
      (∫ x, normGradSqFun g f x ∂μ) = scalarMinimalEnergy g a a := by
  intro μ
  have hg := smooth_gradient g a f hf hr
  have he : (fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x))
      =ᵐ[μ] normGradSqFun g f := by
    filter_upwards [hg] with x hx
    rw [hx]
    rfl
  obtain ⟨hi, hv⟩ := scalarMinimalEnergy_eq_integral_globalGradient g a a
  exact ⟨hg, hi.congr he, (integral_congr_ae he.symm).trans hv.symm⟩

/-- The actual first dissipation and physical gradient on the same smooth path. -/
theorem native_forward_physical_energy
    (S : SolutionOn (I := I) (M := M) D) : nativeForwardPhysicalEnergyContract S := by
  intro hS c T hT hKD F V u hpath f hf
  unfold nativeForwardPhysicalBalance
  intro q g hb pt μ e ν Y G R
  obtain ⟨_, hY, hR, hG, hdis, _⟩ := native_forward_dissipation S hS c T hT hKD F V u hpath
  have hy (t : ℝ) (ht : t ∈ Ioo 0 T) : Y t = ∫ x, u (pt t) x ^ 2 ∂μ t := by
    apply integral_congr_ae
    filter_upwards [(hf.2 t ht).2.2.1] with x hx
    exact congrArg (· ^ 2) hx
  have hs : Ioo 0 T ⊆ Icc (0 : ℝ) T := Ioo_subset_Icc_self
  have ha : ∀ᵐ t ∂ν, ∃ ht : t ∈ Icc (0 : ℝ) T,
      let a := scalarH1MetricEquiv q (g t) (hb t ht) (V t)
      ((fun x => (scalarGlobalGradient (g t) a x : E)) =ᵐ[μ t]
        fun x => (gradFun (g t) (f t) x : E)) ∧
      Integrable (normGradSqFun (g t) (f t)) (μ t) ∧ G t = e (pt t) (V t) (V t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hs hpath.2.1] with t ht he
    refine ⟨hs ht, ?_⟩
    let J := scalarH1MetricEquiv q (g t) (hb t (hs ht))
    have heq : f t =ᵐ[μ t] scalarH1ToL2 (g t) (J (V t)) := by
      have h := (hf.2 t ht).2.2.1
      change f t =ᵐ[μ t] u (pt t) at h
      change u (pt t) = scalarH1ToL2 q (V t) at he
      rw [he] at h
      exact h.trans (scalarH1MetricEquiv_ae q (g t) (hb t (hs ht)) (V t)).2.symm
    have he' := spatial_energy (g t) (J (V t)) (f t) (hf.2 t ht).1 heq
    rw [show pt t = ⟨t, hs ht⟩ from projIcc_of_mem hT.le _]
    exact he'
  let Y₀ := fun t => ∫ x, u (pt t) x ^ 2 ∂μ (pt t)
  let R₀ := fun t => ∫ x, metricScalarAt (g (pt t)) x * u (pt t) x ^ 2 ∂μ (pt t)
  let G₀ := fun t => e (pt t) (V t) (V t)
  have hy' : Y₀ =ᵐ[ν] Y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [Y₀, pt, projIcc_of_mem hT.le (hs ht)] using (hy t ht).symm
  have hr' : R₀ =ᵐ[ν] R := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp only [R₀, R]
    rw [show pt t = ⟨t, hs ht⟩ from projIcc_of_mem hT.le _]
    apply integral_congr_ae
    filter_upwards [(hf.2 t ht).2.2.1] with x hx
    have h : f t x = u ⟨t, hs ht⟩ x := by
      simpa only [projIcc_of_mem hT.le (hs ht)] using hx
    exact congrArg (fun a : ℝ => metricScalarAt (g t) x * a ^ 2) h.symm
  have hg' : G₀ =ᵐ[ν] G := ha.mono fun _ h => h.choose_spec.2.2.symm
  have hyi : Integrable Y₀ ν := (hY.integrableOn_Icc).mono_set hs
  have hri : Integrable R₀ ν := (hR.integrableOn_Icc).mono_set hs
  have hgi : Integrable G₀ ν := hG.mono_measure (Measure.restrict_mono hs le_rfl)
  refine ⟨hy, ha, hyi.congr hy', hgi.congr hg', hri.congr hr', ?_⟩
  intro φ hφ hφc hφs
  refine Eq.trans ?_ ((hdis φ hφ hφc hφs).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hg', hr'] with t hg hr
    exact congrArg₂ (fun a b => φ t * (2 * a + b)) hg.symm hr.symm
  · apply integral_congr_ae
    filter_upwards [hy'] with t h
    exact congrArg (deriv φ t * ·) h

end DifferentialGeometry.PDE.RicciFlow
end
