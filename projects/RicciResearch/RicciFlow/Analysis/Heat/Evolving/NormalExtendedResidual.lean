/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalResidualFamily
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The actual residual action with zero on the diagonal

The scalar extension has the already proved actual chart observations.
Changing the endpoint does not change its genuine time integral.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
/-- The original scalar residual action with zero substituted only on the diagonal. -/
def NormalParametrixAtlas.extendedResidualAction
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (d : NormalParametrixAtlas b g Q J₀ J)
    (N : ℕ) (s t : ℝ) (φ : M → ℝ) : M → ℝ :=
  if s = t then 0 else normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ

/-- The actual residual extension is spatially Cm for continuous inputs. -/
theorem NormalParametrixAtlas.contMDiff_extendedResidualAction
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) (φ : M → ℝ) (hφ : Continuous φ)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) :
    ContMDiff I 𝓘(ℝ, ℝ) m (d.extendedResidualAction b g Q N s t φ) := by
  by_cases he : s = t
  · rw [extendedResidualAction, ite_eq_left he]
    change ContMDiff I 𝓘(ℝ, ℝ) m (fun _ : M => (0 : ℝ))
    exact contMDiff_const
  · have hj := d.contMDiffOn_residualOperator_joint b g hJ₀ hg Q hQ hJ hJJ₀ N φ hφ
    have hE : ContMDiff I 𝓘(ℝ, ℝ) m
        (normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ) :=
      contMDiff_parameter_slice (V := ℝ × ℝ) (m := m) (p := (s, t))
        (f := fun p => normalResidualOperator g Q d.coefficients d.domain d.radius N p.1 p.2 φ)
        (hj.of_le (by simp)) ⟨hs, ht, lt_of_le_of_ne hst he⟩
    simpa only [extendedResidualAction, ite_eq_right he] using hE

/-- The actual scalar residual extension has exactly the retained residual observations. -/
theorem NormalParametrixAtlas.observation_extendedResidualAction
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) (φ : M → ℝ) (hφ : Continuous φ)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t)
    (hA : ContMDiff I 𝓘(ℝ, ℝ) m (d.extendedResidualAction b g Q N s t φ)) :
    finiteChartJetObservation d.cores m (d.extendedResidualAction b g Q N s t φ) hA =
      d.residualChartJet b g hJ₀ hg Q hQ hJ hJJ₀ N m φ hφ (s, t) := by
  by_cases he : s = t
  · subst t
    rw [d.residualChartJet_diag]
    have hz : d.extendedResidualAction b g Q N s s φ = 0 := by
      simp only [extendedResidualAction, ite_true]
    rw [finiteChartJetObservation_congr d.cores m hA contMDiff_const hz]
    funext i q
    apply ContinuousMap.ext
    intro x
    change iteratedFDeriv ℝ q.val (fun _ : E => (0 : ℝ)) x.val = 0
    rw [iteratedFDeriv_fun_zero]
    rfl
  · have hj := d.contMDiffOn_residualOperator_joint b g hJ₀ hg Q hQ hJ hJJ₀ N φ hφ
    have hE : ContMDiff I 𝓘(ℝ, ℝ) m
        (normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ) :=
      contMDiff_parameter_slice (V := ℝ × ℝ) (m := m) (p := (s, t))
        (f := fun p => normalResidualOperator g Q d.coefficients d.domain d.radius N p.1 p.2 φ)
        (hj.of_le (by simp)) ⟨hs, ht, lt_of_le_of_ne hst he⟩
    rw [d.residualChartJet_eq b g hJ₀ hg Q hQ hJ hJJ₀ N m φ hφ hs ht
      (lt_of_le_of_ne hst he) hE]
    exact finiteChartJetObservation_congr d.cores m hA hE (by
      simp only [extendedResidualAction, ite_eq_right he])

omit [I.Boundaryless] in
/-- Changing the single time endpoint leaves the original residual time integral unchanged. -/
theorem NormalParametrixAtlas.intervalIntegral_extendedResidualAction
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (d : NormalParametrixAtlas b g Q J₀ J)
    (N : ℕ) (s t : ℝ) (f : ℝ → M → ℝ) (x : M) :
    (∫ r in s..t, d.extendedResidualAction b g Q N r t (f r) x) =
      ∫ r in s..t, normalResidualOperator g Q d.coefficients d.domain d.radius N r t (f r) x := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne t] with r hr _
  simp only [extendedResidualAction, ite_eq_right hr]

end HeatParametrix
