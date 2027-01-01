/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalScalarAmplitudeRegularity
import RicciFlow.Analysis.Heat.Evolving.NormalResidualSupport

/-!
# Actual smooth coordinate amplitudes of the two finite residual terms

Both use the actual Gram density and dg_s/dg_t. The annular term vanishes
on the inner vector ball for every point of the open output domain.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The actual principal and annular coordinate amplitudes are jointly smooth
through equal times. Their regularity follows from the actual metric, potential,
transport coefficients, cutoff and normal density, not an operator estimate. -/
theorem contMDiffOn_normalResidual_coordinate_amplitudes
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J ×ˢ univ))
    (ψ : ℕ → ℝ × (M × M) → ℝ) {D : Set (ℝ × (M × M))}
    (hD : IsOpen D) (hDJ : ∀ q ∈ D, q.1 ∈ J) (V : Set (ℝ × M)) (ρ : ℝ) (N : ℕ)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) D)
    (hψ : ∀ j ≤ N, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (ψ j) D)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0)
    {U : Set (ℝ × M)} (hU : IsOpen U) (hUJ : U ⊆ J ×ˢ univ) (r : ℝ)
    (hY : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) I ∞
      (fun q : (ℝ × M) × E => expMap (g q.1.1) q.1.2 (orthonormalFrameVector b e q.1 q.2))
      (U ×ˢ Metric.ball 0 r))
    (hDensity : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × M) × E => normalCoordinateDensity b e g q.1 q.2)
      (U ×ˢ Metric.ball 0 r))
    (hbase : ∀ p ∈ U, ∀ v ∈ Metric.ball (0 : E) r,
      (p.1, expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) ∈ V) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × ((ℝ × M) × E) => normalCoordinateScalarAmplitude b e g
        (fun _ => normalPrincipalResidualAmplitude g Q ψ D ρ N) z.1 z.2.1 z.2.2)
      (J ×ˢ (U ×ˢ Metric.ball 0 r)) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × ((ℝ × M) × E) => normalCoordinateScalarAmplitude b e g
        (normalAnnularAmplitude g ψ D ρ N) z.1 z.2.1 z.2.2)
      (J ×ˢ (U ×ˢ Metric.ball 0 r)) := by
  have hprincipal := contMDiffOn_normalCutoff_heatAmplitude g hJ hg hD hDJ V ρ hS hzero
    Q hQ (hψ N le_rfl)
  have hp : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × (ℝ × (M × M)) => normalPrincipalResidualAmplitude g Q ψ D ρ N z.2)
      {z | (z.2.1, z.2.2.1) ∈ V} :=
    hprincipal.comp contMDiff_snd.contMDiffOn (fun _ hz => hz)
  have ha := contMDiffOn_normalAnnularAmplitude g hJ hg ψ hD hDJ V ρ N hS hψ hzero
  exact ⟨contMDiffOn_normalCoordinateScalarAmplitude b e g hJ hg _ V hp hU hUJ r
    hY hDensity hbase,
    contMDiffOn_normalCoordinateScalarAmplitude b e g hJ hg _ V ha hU hUJ r
      hY hDensity hbase⟩

omit [I.Boundaryless] in
/-- The actual radial distance law gives inner vanishing of the complete annular
coordinate amplitude, including both actual volume factors. -/
theorem normalCoordinate_annularAmplitude_eq_zero_of_norm_lt
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (ψ : ℕ → ℝ × (M × M) → ℝ)
    {D : Set (ℝ × (M × M))} (hD : IsOpen D) (V : Set (ℝ × M)) {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ContinuousOn (fun q : ℝ × (M × M) =>
      (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) D)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0)
    (N : ℕ) (s : ℝ) (p : ℝ × M) (v : E)
    (hbase : (p.1, expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) ∈ V)
    (hd : riemannianEDistOf (g p.1) p.2
      (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) = ENNReal.ofReal ‖v‖)
    (hv : ‖v‖ < ρ) :
    normalCoordinateScalarAmplitude b e g (normalAnnularAmplitude g ψ D ρ N) s p v = 0 := by
  have hz := normalAnnularAmplitude_eq_zero_of_distance_lt g ψ hD V hρ hS hzero N s
    (p.1, expMap (g p.1) p.2 (orthonormalFrameVector b e p v), p.2) hbase (by
      rw [riemannianEDistOf_comm, hd, ENNReal.toReal_ofReal (norm_nonneg _)]
      exact hv)
  simp only [normalCoordinateScalarAmplitude, hz, mul_zero]

end HeatParametrix
