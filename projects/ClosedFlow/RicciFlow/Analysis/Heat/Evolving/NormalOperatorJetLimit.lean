/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalGlobalOperatorBound
import RicciFlow.Analysis.Heat.Evolving.NormalCoordinateAmplitudeSupport
import RicciFlow.Analysis.Heat.GaussianLocalJetLimit

/-!
# Strong fixed-input diagonal limits of the actual parametrix chart jets

The base time ranges over one fixed compact set, including its endpoint.
The supported coordinate product is zero-extended from its genuine normal ball;
its actual finite spatial jets give the uniform Gaussian limit. The zero-gap
object is the input function, not a value of the pointwise parametrix kernel.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- For one fixed actual Cm input, every true spatial jet of U_N(s+h,s) tends
uniformly on the compact base-time and output-core product to the corresponding
input jet. The same closed gap interval is used through its zero face. -/
theorem normalParametrix_operator_chart_tendsto_jets
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (ψ : ℕ → ℝ × (M × M) → ℝ) {D : Set (ℝ × (M × M))} (hD : IsOpen D)
    (V₀ : Set (ℝ × M)) {ρ : ℝ} (hρ : 0 < ρ) (N m : ℕ)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) D)
    (hψ : ∀ j ≤ N, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (ψ j) D)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V₀ → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0)
    (hfinite : ∀ q ∈ D, riemannianEDistOf (g q.1) q.2.1 q.2.2 ≠ ⊤)
    (hbase : ∀ t ∈ J, ∀ y : M, (t, y) ∈ V₀)
    (hdiag : ∀ t ∈ J, ∀ x : M, (t, x, x) ∈ D ∧ ψ 0 (t, x, x) = 1)
    (α : M) {U : Set E} (hU : IsOpen U) (hUc : U ⊆ (extChartAt I α).target)
    (T : NormalChartTube b g J α)
    (hUT : ∀ t ∈ J, ∀ x ∈ U, (t, (extChartAt I α).symm x) ∈ T.base)
    (hρr : 3 * ρ < T.radius)
    {K : Set E} [CompactSpace K] (hKU : K ⊆ U)
    {S : Set ℝ} [CompactSpace S] {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hSJ : ∀ h ∈ Icc (0 : ℝ) h₀, ∀ s ∈ S, s ∈ J ∧ s + h ∈ J)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) :
    ∀ q ≤ m, ∃ F : Icc (0 : ℝ) h₀ → C(S × K, E [×q]→L[ℝ] ℝ),
      (∀ h, 0 < h.val → ∀ sx, F h sx = iteratedFDeriv ℝ q
        (normalParametrixOperator g ψ D ρ N sx.1.val (sx.1.val + h.val) φ ∘
          (extChartAt I α).symm) sx.2.val) ∧
      (∀ sx, F ⟨0, ⟨le_rfl, hh₀.le⟩⟩ sx =
        iteratedFDeriv ℝ q (φ ∘ (extChartAt I α).symm) sx.2.val) ∧
      Tendsto F (𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀.le⟩⟩)
        (𝓝 (F ⟨0, ⟨le_rfl, hh₀.le⟩⟩)) := by
  let e := coordinateMetricFrame g α
  let A (z : (ℝ × ℝ) × (E × E)) := normalCoordinateParametrixAmplitude b e g ψ D ρ N
    z.1.1 (z.1.2, (extChartAt I α).symm z.2.1) z.2.2
  let Y (z : (ℝ × ℝ) × (E × E)) := expMap (g z.1.2) ((extChartAt I α).symm z.2.1)
    (orthonormalFrameVector b e (z.1.2, (extChartAt I α).symm z.2.1) z.2.2)
  have hAmp := contMDiffOn_normalCoordinateParametrixAmplitude b e g hJ hg ψ hD V₀ ρ N
    hS hψ hzero T.isOpen_base T.time_subset T.radius T.smooth_map T.smooth_density
    (fun p hp _ _ => hbase p.1 (T.time_subset hp).1 _)
  have hA := contDiffOn_normalCoordinateParametrixAmplitude_chart b e g ψ D ρ N α T.radius
    hUc hUT hAmp
  have hY := contMDiffOn_normalMap_chart b e g α T.radius hUc hUT T.smooth_map
  let f (z : (ℝ × ℝ) × (E × E)) := A z * φ (Y z)
  have hf : ContDiffOn ℝ m f ((J ×ˢ J) ×ˢ (U ×ˢ Metric.ball (0 : E) T.radius)) :=
    (hA.of_le (by simp)).mul ((hφ.comp_contMDiffOn (hY.of_le (by simp))).contDiffOn)
  have hz : ∀ p ∈ J ×ˢ J, ∀ x ∈ U, ∀ v ∈ Metric.ball (0 : E) T.radius,
      3 * ρ < ‖v‖ → f (p, x, v) = 0 := by
    intro p hp x hx v hv hrv
    have ha := normalCoordinateParametrixAmplitude_eq_zero_of_two_mul_lt_norm b e g ψ hfinite
      hρ N p.1 (p.2, (extChartAt I α).symm x) v (T.radial_distance _ (hUT p.2 hp.2 x hx) v hv)
      (by linarith)
    change A (p, x, v) * φ (Y (p, x, v)) = 0
    rw [show A (p, x, v) = 0 from ha, zero_mul]
  let θ (z : Icc (0 : ℝ) h₀ × S) : ℝ × ℝ := (z.2.val, z.2.val + z.1.val)
  have hθ : Continuous θ := by fun_prop
  have hθJ (z : Icc (0 : ℝ) h₀ × S) : θ z ∈ J ×ˢ J := hSJ _ z.1.property _ z.2.property
  obtain ⟨_, hjets⟩ := gaussianSpatialAverage_local_contDiffOn_and_tendsto_jets hh₀ (hJ.prod hJ)
    hU hKU θ hθ hθJ hρr f hf hz
  let G (h : Icc (0 : ℝ) h₀) (s : S) (x : E) := gaussianSpatialAverage h.val
    ((Metric.closedBall (0 : E) (3 * ρ)).indicator (fun v => f (θ (h, s), x, v)))
  have heq (h : Icc (0 : ℝ) h₀) (hh : 0 < h.val) (s : S) : EqOn (G h s)
      (normalParametrixOperator g ψ D ρ N s.val (s.val + h.val) φ ∘ (extChartAt I α).symm) U := by
    intro x hx
    obtain ⟨Ψ, hsrc, htgt, hmap⟩ := T.slice _ (hUT _ (hθJ (h, s)).2 x hx)
    have hi := normalParametrix_integrable_and_gaussian_representation b e g ψ hD V₀ hρ N hS hψ
      hzero hfinite s.val (s.val + h.val, (extChartAt I α).symm x) (by linarith)
      (hbase _ (hθJ (h, s)).2) hρr (by linarith) Ψ hsrc htgt hmap
      (T.radial_distance _ (hUT _ (hθJ (h, s)).2 x hx)) φ hφ.continuous
    have he := hi.2.2
    change normalParametrixOperator g ψ D ρ N s.val (s.val + h.val) φ
      ((extChartAt I α).symm x) = _ at he
    simpa only [G, θ, f, A, Y, add_sub_cancel_left, Function.comp_apply] using he.symm
  have heq₀ (s : S) : EqOn (G ⟨0, ⟨le_rfl, hh₀.le⟩⟩ s)
      (φ ∘ (extChartAt I α).symm) U := by
    intro x hx
    have ht := (hθJ (⟨0, ⟨le_rfl, hh₀.le⟩⟩, s)).1
    have hp := hUT s.val ht x hx
    have ha := normalCoordinateParametrixAmplitude_diagonal b e g ψ hρ N
      (s.val, (extChartAt I α).symm x) (T.density_zero _ hp)
      (hdiag s.val ht _).1 (hdiag s.val ht _).2
    have hy : Y ((s.val, s.val), x, (0 : E)) = (extChartAt I α).symm x := by
      dsimp only [Y]
      simp only [orthonormalFrameVector, inner_zero_right, zero_smul, Finset.sum_const_zero]
      exact expMap_zero _ _
    have h0 : (0 : E) ∈ Metric.closedBall (0 : E) (3 * ρ) := by
      simp only [Metric.mem_closedBall, dist_self]
      positivity
    change gaussianSpatialAverage 0 ((Metric.closedBall (0 : E) (3 * ρ)).indicator
      (fun v => f ((s.val, s.val + 0), x, v))) = _
    rw [gaussianSpatialAverage, ite_eq_left rfl, indicator_of_mem h0, add_zero]
    change A ((s.val, s.val), x, 0) * φ (Y ((s.val, s.val), x, 0)) = _
    rw [show A ((s.val, s.val), x, 0) = 1 from ha, hy, one_mul]
    rfl
  intro q hq
  obtain ⟨F, hF, hlim⟩ := hjets q hq
  refine ⟨F, ?_, ?_, hlim⟩
  · intro h hh sx
    rw [hF]
    have he := (heq h hh sx.1).eventuallyEq_of_mem (hU.mem_nhds (hKU sx.2.property))
    exact (he.iteratedFDeriv ℝ q).eq_of_nhds
  · intro sx
    rw [hF]
    have he := (heq₀ sx.1).eventuallyEq_of_mem (hU.mem_nhds (hKU sx.2.property))
    exact (he.iteratedFDeriv ℝ q).eq_of_nhds

end HeatParametrix
