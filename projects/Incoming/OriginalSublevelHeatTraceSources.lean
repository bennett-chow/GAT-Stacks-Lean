/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelTrace
import OriginalSublevelHeatActionSources

/-! # Heat on the actual open sublevel -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Minimal zero trace at the same clocks as the squared Laplacian. -/
def nativeSublevelHeatTraceContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ), IsCompact (domain ρ l) →
    RegularLevel (E := E) ρ l →
    let W := nativeStrictSublevel ρ l
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W.isOpen)
    let SW := solutionOnRestrictOpen S W
    let q := SW.family.metric c
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) W q
    let L := Lp ℝ 2 μ
    (∀ t, Measure.map (Subtype.val : W → M)
      (riemannianVolumeMeasure 𝓘(ℝ, E) W (SW.family.metric t)) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric t)).restrict (domain ρ l)) ∧
    ∃ (F : NativeSlabEvolution (c := c) SW hT) (P : L →L[ℝ] L),
      nativeForwardFixedVariation SW hT F ∧
      nativeForwardCoreVariation SW hT F ∧
      nativeForwardEndpointPairing SW hT F P ∧
      (∀ f h : L, (∀ᵐ x ∂μ, f x ≤ h x) → ∀ᵐ x ∂μ, P f x ≤ P h x) ∧
      ∃ A : ℝ, 1 ≤ A ∧ ∀ f : L, ∃ V u w,
        nativeForwardHeatPath SW hT F V u ∧ nativeForwardBalance SW hT F V u ∧
        nativeForwardRepresentative SW hT (c := c) u w ∧
        nativeForwardAveragedEstimate SW hT (c := c) w ∧
        (∀ t ∈ Ioo 0 T, nativeSublevelJetAgreement (S.family.metric (c - T + t)) ρ l (w t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), nativeSublevelTrace
          (S.family.metric (c - T + t)) ρ l (nativeSublevelLift W (w t))) ∧
        (∀ (K V₀ B : ℝ), 0 ≤ K → 0 ≤ V₀ → 0 ≤ B → (∀ᵐ x ∂μ, |f x| ≤ B) →
          let g := fun t => S.family.metric (c - T + t)
          let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
          let η := fun t => (m t).restrict (domain ρ l)
          let ν := volume.restrict (Ioo 0 T)
          let U := fun t => nativeSublevelLift W (w t)
          let C := fun t x => metricScalarAt (g t) x ^ 2 / 2 +
            tensorSq (g t) (ricciBilinear (g t)) x
          let J := fun t => ∫ x, C t x ∂m t
          (∀ᵐ t ∂ν, IsKahler (g t) ∧ LeviNonnegative (g t) ρ l ∧
            IsFiniteMeasure (m t) ∧ (m t).real univ ≤ V₀ ∧ Integrable (C t) (m t) ∧
            (∀ᵐ x ∂η t, -K ≤ metricScalarAt (g t) x) ∧
            nativeDirichletApproximation (g t) ρ l (U t)) →
          Integrable J ν →
          ∀ a b : ℝ, 0 < a → a < b → b < T →
            nativeActionBound (volume.restrict (Icc a b)) η
              (fun t => tensorSq (g t) (hermitianHessian (g t) (U t)))
              (((1 + K * T) * (V₀ * B ^ 2) / 2 / a + B ^ 2 * ∫ t, J t ∂ν) / 2)) ∧
        nativeForwardPhysicalBalance SW hT F V u w ∧
        (∀ t ∈ Ioo 0 T, ∀ x : W,
          let g := SW.family.metric (c - T + t)
          HasDerivAt (fun r => w r x) (laplacian (LeviCivita g) g (w t) x) t) ∧
        u ⟨0, le_rfl, hT.le⟩ = f ∧ u ⟨T, hT.le, le_rfl⟩ = P f ∧ ‖V‖ ^ 2 ≤ A * ‖f‖ ^ 2 ∧
        ∀ B : ℝ, 0 ≤ B → (∀ᵐ x ∂μ, |f x| ≤ B) → ∀ t : Icc (0 : ℝ) T,
          (∀ᵐ x ∂μ, |u t x| ≤ B) ∧
          (∀ᵐ x ∂riemannianVolumeMeasure 𝓘(ℝ, E) W (SW.family.metric (c - T + t)), |u t x| ≤ B) ∧
          ((t : ℝ) ∈ Ioo 0 T → ∀ x, |w t x| ≤ B)

/-- First-order zero trace and the squared Laplacian belong to the same path. -/
theorem native_sublevel_heat_trace {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : nativeSublevelHeatTraceContract S := by
  intro hS c T hT hKD ρ l hc hr W _σW SW q μ L
  obtain ⟨hm, F, P, hv, hk, hP, hord, A, hA, hf⟩ :=
    native_sublevel_heat_action S hS c T hT hKD ρ l hc hr
  refine ⟨hm, F, P, hv, hk, hP, hord, A, hA, ?_⟩
  intro f
  obtain ⟨V, u, w, hp, hb, hw, ha, hj, he⟩ := hf f
  refine ⟨V, u, w, hp, hb, hw, ha, hj, ?_, he⟩
  have hs : Ioo 0 T ⊆ Icc (0 : ℝ) T := Ioo_subset_Icc_self
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ha.1,
    ae_restrict_of_ae_restrict_of_subset hs hp.2.1] with t ht hd hu
  let g := SW.family.metric (c - T + t)
  let ν := riemannianVolumeMeasure 𝓘(ℝ, E) W g
  let pt := projIcc 0 T hT.le
  have hmt := F.metricBound (c - T + t) ⟨le_add_of_nonneg_right ht.1.le, by linarith [ht.2]⟩
  let J := scalarH1MetricEquiv q g hmt
  have hu' : w t =ᵐ[ν] scalarH1ToL2 g (J (V t)) := by
    have h : w t =ᵐ[ν] u (pt t) := (hw.2 t ht).2.2.1
    change u (pt t) = scalarH1ToL2 q (V t) at hu
    rw [hu] at h
    exact h.trans (scalarH1MetricEquiv_ae q g hmt (V t)).2.symm
  exact native_sublevel_trace (S.family.metric (c - T + t)) ρ l hr (w t)
    (J (V t)) (hw.2 t ht).1 hu' hd

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_sublevel_heat_trace))

end DifferentialGeometry.PDE.RicciFlow
end
