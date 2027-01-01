/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotential
import RicciFlow.Analysis.Heat.Evolving.NormalGeneratorBounds
import RicciFlow.Analysis.Integration.TriangularBoundedDerivative

/-!
# Actual interior differentiation of finite-regularity heat potentials

The actual applied generator supplies derivatives and a common norm bound.
Joint continuity then proves derivative integrability and differentiation of
the original scalar potential in the retained finite chart norm.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Analysis.Integration
open DifferentialGeometry.Geometry.Operator RicciFlow.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
private theorem actual_deriv_hasDerivAt {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → Y} {v : Y} {t : ℝ} (hd : HasDerivAt f v t) : HasDerivAt f (deriv f t) t :=
  hd.differentiableAt.hasDerivAt

private theorem actual_deriv_norm_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → Y} {v : Y} {t B : ℝ} (hd : HasDerivAt f v t) (hv : ‖v‖ ≤ B) :
    ‖deriv f t‖ ≤ B := by rwa [hd.deriv]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedSpace ℝ (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

/-- The actual later-time derivative of the continuously extended applied chart
integrand. Positive-gap identities and integrability are proved below. -/
def NormalParametrixAtlas.heatPotentialChartDerivative
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ : IsOpen J) (d : NormalParametrixAtlas b g Q J₀ J)
    (N m : ℕ) {a z : ℝ} (f : ℝ → M → ℝ)
    (hf : ∀ r ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) m (f r)) (t r : ℝ) :
    FiniteChartJetSpace d.cores m :=
  deriv (fun u => d.heatPotentialChartIntegrand b g Q hJ N m f hf u r) t

/-- The actual applied generator differentiates the time integrand, with one
bound chosen before the forcing. Only the forcing slice at the earlier time
enters, so no time derivative of the forcing is required. -/
theorem NormalParametrixAtlas.heatPotentialChartIntegrand_derivative_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) {a z : ℝ} (hKJ : Icc a z ⊆ J) :
    ∃ C ≥ 1, ∀ f : ℝ → M → ℝ,
      ∀ hf : ∀ r ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (f r),
      ∀ r, ∀ hr : r ∈ Icc a z, ∀ t ∈ Icc a z, r < t →
      ∃ hR : ContMDiff I 𝓘(ℝ, ℝ) m
        (laplacianSubPotential (g t) (Q t)
          (normalParametrixOperator g d.coefficients d.domain d.radius N r t (f r)) +
          normalResidualOperator g Q d.coefficients d.domain d.radius N r t (f r)),
        HasDerivAt (fun u => d.heatPotentialChartIntegrand b g Q hJ N m f
          (fun r hr => (hf r hr).of_le (by simp)) u r)
          (finiteChartJetObservation d.cores m _ hR) t ∧
        ‖finiteChartJetObservation d.cores m _ hR‖ ≤
          C * ‖finiteChartJetObservation d.cores (m + 2) (f r) (hf r hr)‖ := by
  obtain ⟨C, hC, hb⟩ := d.generator_bounds b g hJ₀ hg Q hQ hJ hJJ₀
    isCompact_Icc (convex_Icc a z) hKJ N m
  refine ⟨C, hC, ?_⟩
  intro f hf r hr t ht hrt
  obtain ⟨_, hR, _, hd, hn, _⟩ := hb (f r) (hf r hr) r hr t ht hrt
  refine ⟨hR, ?_, hn⟩
  apply HasDerivAt.congr_of_eventuallyEq (𝕜 := ℝ) (F := FiniteChartJetSpace d.cores m) hd
  filter_upwards [Ioi_mem_nhds hrt] with u hu
  have hru : r < u := hu
  simp only [heatPotentialChartIntegrand, dite_eq_left hr, extendedOperatorChartJet,
    ite_eq_right (ne_of_lt hru)]

/-- Compactness of the continuously observed forcing gives one common bound
on the actual applied time derivatives throughout the strict triangle. -/
theorem NormalParametrixAtlas.heatPotentialChartDerivative_uniform_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) {a z : ℝ} (hKJ : Icc a z ⊆ J)
    (f : ℝ → M → ℝ)
    (hf : ∀ r ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (f r))
    (hc : Continuous (fun r : Icc a z => finiteChartJetObservation d.cores (m + 2)
      (f r.val) (hf r.val r.property))) :
    ∃ L : ℝ≥0, ∀ r ∈ Icc a z, ∀ t ∈ Ioo r z,
      HasDerivAt (fun u => d.heatPotentialChartIntegrand b g Q hJ N m f
        (fun r hr => (hf r hr).of_le (by simp)) u r)
        (d.heatPotentialChartDerivative b g Q hJ N m f
          (fun r hr => (hf r hr).of_le (by simp)) t r) t ∧
      ‖d.heatPotentialChartDerivative b g Q hJ N m f
          (fun r hr => (hf r hr).of_le (by simp)) t r‖ ≤ L := by
  obtain ⟨C, hC, hdb⟩ := d.heatPotentialChartIntegrand_derivative_bound b g hJ₀ hg Q hQ
    hJ hJJ₀ N m hKJ
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  let L : ℝ≥0 := ⟨C * max B 0, mul_nonneg (zero_le_one.trans hC) (le_max_right _ _)⟩
  refine ⟨L, ?_⟩
  intro r hr t ht
  obtain ⟨hR, hd, hn⟩ := hdb f hf r hr t ⟨hr.1.trans ht.1.le, ht.2.le⟩ ht.1
  refine ⟨actual_deriv_hasDerivAt (Y := FiniteChartJetSpace d.cores m) hd, ?_⟩
  have hdn := actual_deriv_norm_le (Y := FiniteChartJetSpace d.cores m) hd hn
  exact hdn.trans (mul_le_mul_of_nonneg_left
    ((hB ⟨r, hr⟩ (mem_univ _)).trans (le_max_left _ _)) (zero_le_one.trans hC))

/-- The actual scalar potential has its genuine interior derivative in the
retained chart norm: the forcing term plus the integral of the actual applied
time derivatives. Their integrability follows from continuity and the bound. -/
theorem NormalParametrixAtlas.heatPotential_hasDerivAt_integral_generator
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) {a z : ℝ} (hKJ : Icc a z ⊆ J)
    (f : ℝ → M → ℝ)
    (hf : ∀ r ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (f r))
    (hc : Continuous (fun r : Icc a z => finiteChartJetObservation d.cores (m + 2)
      (f r.val) (hf r.val r.property))) :
    ∃ hV : ∀ t ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) m (d.heatPotential b g Q N a t f),
      ∀ t, ∀ ht : t ∈ Ioo a z,
        IntegrableOn (d.heatPotentialChartDerivative b g Q hJ N m f
          (fun r hr => (hf r hr).of_le (by simp)) t) (Ioc a t) ∧
        HasDerivAt (finiteChartJetFamily d.cores m (Icc a z)
          (fun t => d.heatPotential b g Q N a t f) hV)
          (finiteChartJetObservation d.cores m (f t) ((hf t (Ioo_subset_Icc_self ht)).of_le
            (by simp)) + ∫ r in a..t, d.heatPotentialChartDerivative b g Q hJ N m f
              (fun r hr => (hf r hr).of_le (by simp)) t r) t := by
  let : CompleteSpace (FiniteChartJetSpace d.cores m) := finiteChartJetSpace_complete d.cores m
  let hfm (r : ℝ) (hr : r ∈ Icc a z) : ContMDiff I 𝓘(ℝ, ℝ) m (f r) :=
    (hf r hr).of_le (by simp)
  have hcm : Continuous (fun r : Icc a z =>
      finiteChartJetObservation d.cores m (f r.val) (hfm r.val r.property)) :=
    (finiteChartJetRestrict d.cores (show m ≤ m + 2 by omega)).continuous.comp hc
  let H := d.heatPotentialChartIntegrand b g Q hJ N m f hfm
  let D (t r : ℝ) := deriv (fun u => H u r) t
  have hH := d.continuousOn_heatPotentialChartIntegrand b g hJ₀ hg Q hJ hJJ₀ N m hKJ f hfm hcm
  obtain ⟨L, hdb⟩ := d.heatPotentialChartDerivative_uniform_bound b g hJ₀ hg Q hQ
    hJ hJJ₀ N m hKJ f hf hc
  have hd (r : ℝ) (hr : r ∈ Icc a z) (u : ℝ) (hu : u ∈ Ioo r z) :
      HasDerivAt (fun v => H v r) (D u r) u := (hdb r hr u hu).1
  have hb (r : ℝ) (hr : r ∈ Icc a z) (u : ℝ) (hu : u ∈ Ioo r z) : ‖D u r‖ ≤ L :=
    (hdb r hr u hu).2
  have hreg (t : ℝ) (ht : t ∈ Icc a z) :=
    (d.heatPotential_regular_and_jets b g hJ₀ hg Q hJ hJJ₀ N m hKJ ht f hfm hcm).2.2
  choose hV hobs using hreg
  refine ⟨hV, ?_⟩
  intro t ht
  have hti : IntegrableOn (D t) (Ioc a t) :=
    integrableOn_triangular_derivative (F := FiniteChartJetSpace d.cores m)
      (H := H) (D := D) (C := (L : ℝ)) ht.1 ht.2 hH
    (fun r hr => hd r ⟨hr.1.le, (hr.2.trans ht.2).le⟩ t ⟨hr.2, ht.2⟩)
    (fun r hr => hb r ⟨hr.1.le, (hr.2.trans ht.2).le⟩ t ⟨hr.2, ht.2⟩)
  refine ⟨hti, ?_⟩
  have hder := triangular_integral_hasDerivAt_of_bound (F := FiniteChartJetSpace d.cores m)
    (H := H) (D := D) (C := L) ht.1 ht.2 hH hd hb
  have htt : H t t = finiteChartJetObservation d.cores m (f t)
      (hfm t (Ioo_subset_Icc_self ht)) := by
    dsimp only [H]
    rw [heatPotentialChartIntegrand, dite_eq_left (Ioo_subset_Icc_self ht)]
    exact d.extendedOperatorChartJet_diag b g Q hJ N m (f t) (hfm t (Ioo_subset_Icc_self ht)) t
  rw [htt] at hder
  apply HasDerivAt.congr_of_eventuallyEq (𝕜 := ℝ) (F := FiniteChartJetSpace d.cores m) hder
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
  rw [finiteChartJetFamily_eq d.cores m (Icc a z) _ hV hu (hV u hu)]
  exact hobs u hu

end HeatParametrix
