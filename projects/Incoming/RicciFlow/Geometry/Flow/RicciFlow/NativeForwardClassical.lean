/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGluing
import RicciFlow.Analysis.Sobolev.ScalarWeakLaplacian
import RicciFlow.Analysis.Sobolev.CovectorWeakNormSubsolution
import RicciFlow.Geometry.Integration.RicciFlow
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportVariation
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! # The physical heat equation for the original variational path -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis
open DifferentialGeometry.Integral.DivergenceTheorem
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

/-- The weak heat trajectory solves the unforced equation at every interior
time and point, with the Levi-Civita connection of that time slice. -/
def nativeForwardClassicalContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (F : NativeSlabEvolution (c := c) S hT) (V u),
      nativeForwardHeatPath S hT F V u →
      ∀ f, nativeForwardRepresentative S hT (c := c) u f →
      ∀ t ∈ Ioo 0 T, ∀ x : M,
        let g := S.family.metric (c - T + t)
        HasDerivAt (fun r => f r x) (laplacian (LeviCivita g) g (f t) x) t

variable {D : RealTimeInterval} {c T : ℝ}

private lemma energy_transfer (q g : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q g C)
    (U : TensorH1Compl q 0 0) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (he : (scalarH1ToL2 q U : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] f)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hc : HasCompactSupport ψ) :
    let b := smoothToTensorH1Compl q 0 0 ⟨SmoothCcTensor.ofScalar q ψ hψ hc⟩
    let j := scalarH1MetricEquiv q g hb
    scalarMinimalEnergy g (j U) (j b) =
      -(∫ x, ψ x * laplacian (LeviCivita g) g f x ∂riemannianVolumeMeasure I M g) := by
  intro b j
  let μ := riemannianVolumeMeasure I M g
  let Δψ := ΔG g ⟨ψ, hψ⟩
  let Δf := ΔG g ⟨f, hf⟩
  obtain ⟨hΔ, hweak⟩ := hasScalarWeakLaplacian_smoothCc g ψ hψ hc
  have hj : j b = smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g ψ hψ hc⟩ := by
    exact scalarH1MetricEquiv_ofScalar q g hb ψ hψ hc
  have hrep : (scalarH1ToL2 g (j U) : M → ℝ) =ᵐ[μ] f :=
    (scalarH1MetricEquiv_ae q g hb U).2.trans he
  have ha : (fun x => ⟪(hΔ.toLp Δψ) x, scalarH1ToL2 g (j U) x⟫_ℝ)
      =ᵐ[μ] fun x => f x * Δψ x := by
    filter_upwards [hrep, hΔ.coeFn_toLp] with x hx hy
    rw [Real.inner_apply, hx, show hΔ.toLp Δψ x = Δψ x from hy, mul_comm]
  have hi : Integrable (fun x => f x * Δψ x) μ :=
    ((Lp.memLp (scalarH1ToL2 g (j U))).ae_eq hrep).integrable_mul hΔ
  have hk : Integrable (fun x => ψ x * Δf x) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (hψ.continuous.mul (Δ_g_contMDiff g ⟨f, hf⟩).continuous) hc.mul_right
  have hgreen : (∫ x, f x * Δψ x - ψ x * Δf x ∂μ) = 0 :=
    green_second_identity_of_hasCompactSupport g hf hψ (.inr hc)
  rw [integral_sub hi hk, sub_eq_zero] at hgreen
  rw [scalarMinimalEnergy_symm, hj, (hasScalarWeakLaplacian_iff_energy g _ _).mp hweak,
    L2.inner_def, integral_congr_ae ha, hgreen]
  simp only [laplacian_levi_eq g hf, Δf, μ]

open DifferentialGeometry.Tensor.Coordinates

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private lemma time_facts {f : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => f p.1 p.2)
      (Ioo 0 T ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × M => deriv (fun r => f r p.2) p.1) (Ioo 0 T ×ˢ univ) ∧
    ∀ t ∈ Ioo 0 T, ∀ x : M, DifferentiableAt ℝ (fun r => f r x) t := by
  constructor
  · intro p hp
    exact (timeDeriv_smoothAt (m := ∞)
      ((hf p hp).contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp))
      (by simp)).continuousAt.continuousWithinAt
  · intro t ht x
    have hh := ((hf (t, x) ⟨ht, mem_univ x⟩).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp t
        (contMDiffAt_id.prodMk (contMDiffAt_const (c := x)))
    exact (contMDiffAt_iff_contDiffAt.mp hh).differentiableAt (by simp)

omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma shifted_gram
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hKD : Icc (c - T) c ⊆ D.regular) (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => chartGramMatrix (S.family.metric (c - T + p.1)) α p.2 i j)
      (Ioo 0 T ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
  let Sf := S.timeShift (c - T)
  have hSf : IsSolutionOn Sf := isSolutionOn_timeShift hS (c - T)
  have hs : Ioo 0 T ⊆ (D.timeShift (c - T)).regular := by
    intro t ht
    change t + (c - T) ∈ D.regular
    exact hKD ⟨le_add_of_nonneg_left ht.1.le, by linarith [ht.2]⟩
  have hgf : Sf.family.metric = fun t => S.family.metric (c - T + t) := by
    funext t
    exact congrArg S.family.metric (add_comm t (c - T))
  have hh := hSf.smoothMetric.chartGramMatrix_contDiffOn (G := Sf.family) hs α i j
  rw [hgf] at hh
  exact hh

open private forward_metric from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardChartHeat in
private lemma pairing_derivative
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hKD : Icc (c - T) c ⊆ D.regular) (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => f p.1 p.2)
      (Ioo 0 T ×ˢ univ))
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hc : HasCompactSupport ψ)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    let g := fun r => S.family.metric (c - T + r)
    let μ := fun r => riemannianVolumeMeasure I M (g r)
    HasDerivAt (fun r => ∫ x, f r x * ψ x ∂μ r)
      (∫ x, deriv (fun r => f r x) t * ψ x -
        metricScalarAt (g t) x * f t x * ψ x ∂μ t) t := by
  intro g μ
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨_, _, hpde⟩ := forward_metric S hS hKD
  have hh : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (fun p : ℝ × M => f p.1 p.2 * ψ p.2)
      (Ioo 0 T ×ˢ univ) :=
    (hf.mul (hψ.comp contMDiff_snd).contMDiffOn).of_le (by simp)
  have hd := hasDerivAt_integral_riemannianMeasureFamily_of_compact_support g isOpen_Ioo
    (shifted_gram S hS hKD)
    (fun r x => f r x * ψ x) hh hc
    (fun _ _ x hx => by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]) ht
  apply hd.congr_deriv
  apply integral_congr_ae
  filter_upwards with x
  rw [(((time_facts hf).2 t ht x).hasDerivAt.mul_const (ψ x)).deriv,
    traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g (hpde t (Ioo_subset_Icc_self ht)) x]
  ring

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open private laplacian_jointContinuousOn from
  RicciFlow.Analysis.Sobolev.CovectorWeakNormSubsolution in
omit [SigmaCompactSpace M] in
private lemma laplace_continuous
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hKD : Icc (c - T) c ⊆ D.regular) (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => f p.1 p.2)
      (Ioo 0 T ×ˢ univ))
    (hs : ∀ t ∈ Ioo 0 T, ContMDiff I 𝓘(ℝ) ∞ (f t)) :
    let g := fun s => S.family.metric (c - T + s)
    ContinuousOn (fun p : ℝ × M => laplacian (LeviCivita (g p.1)) (g p.1) (f p.1) p.2)
      (Ioo 0 T ×ˢ univ) := by
  classical
  intro g
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let F : ℝ → C^∞⟮I, M; ℝ⟯ := fun t => if h : t ∈ Ioo 0 T then ⟨f t, hs t h⟩ else 0
  have hFt (t : ℝ) (ht : t ∈ Ioo 0 T) : F t = ⟨f t, hs t ht⟩ := dite_eq_left ht
  have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (Ioo 0 T ×ˢ univ) :=
    hf.congr fun p hp => by rw [hFt p.1 hp.1]; rfl
  have hz : CovectorWeakNorm.JointSmoothOn (Ioo 0 T) g (fun _ => 0) := by
    refine ⟨shifted_gram S hS hKD, ?_⟩
    exact ((contMDiff_zeroSection ℝ (fun x : M => TangentSpace I x →L[ℝ] ℝ)).comp
      contMDiff_snd).contMDiffOn
  apply (laplacian_jointContinuousOn g _ isOpen_Ioo hz F hF).congr
  intro p hp
  dsimp only
  rw [hFt p.1 hp.1, laplacian_levi_eq _ (hs _ hp.1)]

open private scalar_core_ae from RicciFlow.Analysis.Sobolev.ScalarWeakEvolutionLocalDual in
private lemma dual_derivative
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT)
    (V : timeL2 (TensorH1Compl (S.family.metric c) 0 0) T)
    (u : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)))
    (f : ℝ → M → ℝ) (hf : nativeForwardRepresentative S hT (c := c) u f)
    (hu : nativeForwardHeatPath S hT F V u) :
    let g := fun t => S.family.metric (c - T + t)
    let μ := fun r => riemannianVolumeMeasure I M (g r)
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ ψ : M → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ →
      HasDerivAt (fun r => ∫ x, f r x * ψ x ∂μ r)
        ((∫ x, ψ x * laplacian (LeviCivita (g t)) (g t) (f t) x ∂μ t) -
          ∫ x, metricScalarAt (g t) x * f t x * ψ x ∂μ t) t := by
  intro g μ
  let q := S.family.metric c
  let pt := projIcc 0 T hT.le
  let j := scalarH1ToL2 q
  obtain ⟨_, ha, p, hp, hd⟩ := hu
  have hs : Ioo 0 T ⊆ Icc (0 : ℝ) T := Ioo_subset_Icc_self
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae_restrict_of_subset hs ha,
    ae_restrict_of_ae_restrict_of_subset hs hd, ae_restrict_of_ae_restrict_of_subset hs
      p.ae_hasDerivWithinAt_toFun] with t ht ha' hd' hder ψ hψ hc
  let b := smoothToTensorH1Compl q 0 0 ⟨SmoothCcTensor.ofScalar q ψ hψ hc⟩
  have htest (r : ℝ) (hr : r ∈ Ioo 0 T) : (j b : M → ℝ) =ᵐ[μ r] ψ := by
    have h := scalar_core_ae q g (pt r) ψ hψ hc
    simpa only [pt, projIcc_of_mem hT.le (hs hr)] using h
  have hp' : (fun r => ∫ x, f r x * ψ x ∂μ r) =ᶠ[𝓝 t] fun r => p.toFun r b := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    have he : p.toFun r b = ∫ x, u (pt r) x * j b x ∂μ r := by
      simpa only [pt, projIcc_of_mem hT.le (hs hr)] using hp r (hs hr) b
    rw [he]
    apply integral_congr_ae
    filter_upwards [(hf.2 r hr).2.2.1, htest r hr] with x h1 h2
    exact congrArg₂ (· * ·) h1 h2.symm
  have hv : (j (V t) : M → ℝ) =ᵐ[μ t] f t := by
    change u (pt t) = j (V t) at ha'
    rw [← ha']
    exact (hf.2 t ht).2.2.1.symm
  have h1 := hder.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have h2 : HasDerivAt (fun r => p.toFun r b) (p.deriv t b) t := by
    simpa only [map_zero, add_zero, zero_add] using h1.clm_apply (hasDerivAt_const t b)
  apply (h2.congr_of_eventuallyEq hp').congr_deriv
  let hb := F.metricBound (c - T + t) ⟨le_add_of_nonneg_right ht.1.le, by linarith [ht.2]⟩
  let J := scalarH1MetricEquiv q (g t) hb
  have he : p.deriv t b = -scalarMinimalEnergy (g t) (J (V t)) (J b) -
      ∫ x, metricScalarAt (g t) x * j (V t) x * j b x ∂μ t := by
    have hm := hd' b
    rw [projIcc_of_mem hT.le (hs ht)] at hm
    exact hm
  rw [he, energy_transfer q (g t) hb (V t) (f t) (hf.2 t ht).1 hv ψ hψ hc, neg_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards [hv, htest t ht] with x hx hy
  rw [hx, hy]

omit [I.Boundaryless] in
private lemma cancel_volume (g : SmoothRiemannianMetric I M)
    (d l w : M → ℝ) (hd : Continuous d) (hl : Continuous l) (hw : Continuous w)
    (h : ∀ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ →
      (∫ x, d x * ψ x - w x * ψ x ∂riemannianVolumeMeasure I M g) =
        (∫ x, ψ x * l x ∂riemannianVolumeMeasure I M g) -
        ∫ x, w x * ψ x ∂riemannianVolumeMeasure I M g) :
    d = l := by
  let μ := riemannianVolumeMeasure I M g
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  apply μ.eq_of_ae_eq _ hd hl
  apply ae_eq_of_integral_contMDiff_smul_eq I hd.locallyIntegrable hl.locallyIntegrable
  intro ψ hψ hc
  have hdψ : Integrable (fun x => d x * ψ x) μ :=
    (hd.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hwψ : Integrable (fun x => w x * ψ x) μ :=
    (hw.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have he := h ψ hψ hc
  rw [integral_sub hdψ hwψ, sub_left_inj] at he
  simp only [smul_eq_mul]
  exact (integral_congr_ae (ae_of_all μ (fun x => mul_comm (ψ x) (d x)))).trans he

private lemma slice_cont {X : Type*} [TopologicalSpace X]
    {A : Set ℝ} (d : ℝ → X → ℝ)
    (h : ContinuousOn (fun p : ℝ × X => d p.1 p.2) (A ×ˢ univ))
    {t : ℝ} (ht : t ∈ A) : Continuous (d t) := by
  have hh : Continuous (fun x : X => (t, x)) := continuous_const.prodMk continuous_id
  exact h.comp_continuous hh (fun x => ⟨ht, mem_univ x⟩)

private lemma slices_eq {X : Type*} [TopologicalSpace X]
    {A : Set ℝ} (hA : IsOpen A) (d l : ℝ → X → ℝ)
    (hd : ContinuousOn (fun p : ℝ × X => d p.1 p.2) (A ×ˢ univ))
    (hl : ContinuousOn (fun p : ℝ × X => l p.1 p.2) (A ×ˢ univ))
    (he : ∀ᵐ t ∂volume.restrict A, d t = l t) :
    ∀ t ∈ A, ∀ x : X, d t x = l t x := by
  intro t ht x
  have h : (fun t => d t x) =ᵐ[volume.restrict A] fun t => l t x :=
    he.mono fun _ h => congrFun h x
  have hc : ContinuousOn (fun t => (t, x)) A :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hm : MapsTo (fun t => (t, x)) A (A ×ˢ univ) := fun _ h => ⟨h, mem_univ x⟩
  exact Measure.eqOn_open_of_ae_eq h hA (hd.comp hc hm) (hl.comp hc hm) ht

open private forward_metric from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardChartHeat in
open private scalar_joint from RicciFlow.Analysis.Sobolev.ScalarWeakEvolutionLocalDual in
/-- The smooth representative satisfies the actual classical heat equation,
with the same clock and no zeroth-order term. -/
theorem native_forward_classical
    (S : SolutionOn (I := I) (M := M) D) : nativeForwardClassicalContract S := by
  intro hS c T hT hKD F V u hu f hf
  let g := fun t => S.family.metric (c - T + t)
  let d := fun t x => deriv (fun r => f r x) t
  let l := fun t => laplacian (LeviCivita (g t)) (g t) (f t)
  have ht := time_facts hf.1
  have hl := laplace_continuous S hS hKD f hf.1 (fun r hr => (hf.2 r hr).1)
  obtain ⟨hg, hsub, _⟩ := forward_metric S hS hKD
  have hgood : ∀ᵐ t ∂volume.restrict (Ioo 0 T), d t = l t := by
    filter_upwards [dual_derivative S hT F V u f hf hu, ae_restrict_mem measurableSet_Ioo]
      with t htest ht'
    have hd := slice_cont d ht.1 ht'
    have hl' := slice_cont l hl ht'
    have hR := slice_cont (fun r => metricScalarAt (g r)) (scalar_joint hg)
      (hsub (Ioo_subset_Icc_self ht'))
    apply cancel_volume (g t) (d t) (l t) (fun x => metricScalarAt (g t) x * f t x)
      hd hl' (hR.mul (hf.2 t ht').1.continuous)
    intro ψ hψ hc
    exact (pairing_derivative S hS hKD f hf.1 ψ hψ hc ht').unique (htest ψ hψ hc)
  have heq := slices_eq isOpen_Ioo d l ht.1 hl hgood
  intro t htime x
  exact ((ht.2 t htime x).hasDerivAt).congr_deriv (heq t htime x)

end DifferentialGeometry.PDE.RicciFlow
end
