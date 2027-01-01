/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.VectorGalerkinMass
import RicciFlow.Geometry.Integration.RicciFlow
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportVariation
import DifferentialGeometry.Analysis.Calculus.FiniteDimension

/-!
# Physical vector mass variation along actual Ricci flow

Compact support permits differentiation on noncompact manifolds. The actual
metric equation and volume variation give the curvature terms. Finite-dimensional
evaluation upgrades this to operator-norm differentiation; the final formula
retains both moving coefficients and reversed physical time.
-/

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Compactly supported vector pairings have the actual Ricci-flow first variation. -/
theorem hasDerivAt_vectorL2Pairing
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (U W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x))
    {t : ℝ} (ht : t ∈ D.regular) :
    HasDerivAt (fun s => ∫ x, (S.family.metric s).inner x (U x) (W x)
      ∂riemannianVolumeMeasure I M (S.family.metric s))
      (∫ x, -2 * ricciTensor (S.family.metric t) x (U x) (W x) -
        metricScalarAt (S.family.metric t) x *
          (S.family.metric t).inner x (U x) (W x)
        ∂riemannianVolumeMeasure I M (S.family.metric t)) t := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M => (S.family.metric p.1).inner p.2 (U p.2) (W p.2))
      (D.regular ×ˢ (univ : Set M)) := by
    intro p hp
    exact ((hS.smoothMetric.pairSmoothAt
      (D.regular_isOpen.mem_nhds hp.1) ![U, W]).of_le (by simp)).contMDiffWithinAt
  have hd := hasDerivAt_integral_riemannianMeasureFamily_of_compact_support
    S.family.metric D.regular_isOpen
    (fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn Subset.rfl α i j)
    (fun s x => (S.family.metric s).inner x (U x) (W x)) hf hU
    (fun s _ x hx => by
      have hzero : U x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
      rw [hzero, ((S.family.metric s).inner x).map_zero₂ (W x)])
    ht
  have hpde (x : M) (v w : TangentSpace I x) :
      HasDerivAt (fun s => (S.family.metric s).inner x v w)
        (-2 * ricciTensor (S.family.metric t) x v w) t := by
    simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using
      metricDerivAt S hS ⟨t, ht⟩ x v w
  apply hd.congr_deriv
  apply integral_congr_ae
  filter_upwards with x
  rw [(hpde x (U x) (W x)).deriv,
    traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow S.family.metric hpde x]
  ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
/-- The physical finite-core mass is differentiable in operator norm along actual Ricci flow. -/
theorem differentiableAt_vectorGalerkinMass
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    {t : ℝ} (ht : t ∈ D.regular) :
    DifferentiableAt ℝ (fun s => vectorGalerkinMass (S.family.metric s) J hJ) t := by
  rw [differentiableAt_clm_apply]
  intro u
  rw [differentiableAt_clm_apply]
  intro v
  exact (hasDerivAt_vectorL2Pairing S hS (J u) (J v) (hJ u) ht).differentiableAt

/-- The operator derivative of the mass evaluates to the physical curvature variation. -/
theorem deriv_vectorGalerkinMass_apply
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    {t : ℝ} (ht : t ∈ D.regular) (u v : V) :
    deriv (fun s => vectorGalerkinMass (S.family.metric s) J hJ) t u v =
      ∫ x, -2 * ricciTensor (S.family.metric t) x (J u x) (J v x) -
        metricScalarAt (S.family.metric t) x *
          (S.family.metric t).inner x (J u x) (J v x)
        ∂riemannianVolumeMeasure I M (S.family.metric t) := by
  have hd := (differentiableAt_vectorGalerkinMass S hS J hJ ht).hasDerivAt
  have hp := (hd.clm_apply (hasDerivAt_const t u)).clm_apply (hasDerivAt_const t v)
  have he := hp.unique (hasDerivAt_vectorL2Pairing S hS (J u) (J v) (hJ u) ht)
  simpa only [map_zero, zero_apply, add_zero] using he

/-- Reversed actual Ricci flow and moving finite coefficients give the physical mass derivative. -/
theorem hasDerivWithinAt_reversed_vectorGalerkinMass
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    {c τ : ℝ} (ht : c - τ ∈ D.regular)
    {γ : ℝ → V} {w : V} {A : Set ℝ} (hγ : HasDerivWithinAt γ w A τ) :
    HasDerivWithinAt (fun s => vectorGalerkinMass (S.family.metric (c - s)) J hJ
      (γ s) (γ s))
      (2 * vectorGalerkinMass (S.family.metric (c - τ)) J hJ w (γ τ) +
        ∫ x, 2 * ricciTensor (S.family.metric (c - τ)) x (J (γ τ) x) (J (γ τ) x) +
          metricScalarAt (S.family.metric (c - τ)) x *
            (S.family.metric (c - τ)).inner x (J (γ τ) x) (J (γ τ) x)
          ∂riemannianVolumeMeasure I M (S.family.metric (c - τ))) A τ := by
  let m : ℝ → V →L[ℝ] V →L[ℝ] ℝ :=
    fun s => vectorGalerkinMass (S.family.metric s) J hJ
  have hm := (differentiableAt_vectorGalerkinMass S hS J hJ ht).hasDerivAt
  have hr := hm.scomp τ ((hasDerivAt_const τ c).sub (hasDerivAt_id τ))
  have hp := (hr.hasDerivWithinAt.clm_apply hγ).clm_apply hγ
  apply hp.congr_deriv
  have hsymm : m (c - τ) (γ τ) w = m (c - τ) w (γ τ) := by
    apply integral_congr_ae
    filter_upwards with x
    exact (S.family.metric (c - τ)).symm x _ _
  have hneg : -(deriv m (c - τ) (γ τ) (γ τ)) =
      ∫ x, 2 * ricciTensor (S.family.metric (c - τ)) x (J (γ τ) x) (J (γ τ) x) +
        metricScalarAt (S.family.metric (c - τ)) x *
          (S.family.metric (c - τ)).inner x (J (γ τ) x) (J (γ τ) x)
        ∂riemannianVolumeMeasure I M (S.family.metric (c - τ)) := by
    rw [deriv_vectorGalerkinMass_apply S hS J hJ ht, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    ring
  change (((0 - 1) • deriv m (c - τ)) (γ τ) + m (c - τ) w) (γ τ) +
    m (c - τ) (γ τ) w = _
  simp only [zero_sub, neg_smul, one_smul, add_apply,
    neg_apply]
  rw [hsymm, ← hneg]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
