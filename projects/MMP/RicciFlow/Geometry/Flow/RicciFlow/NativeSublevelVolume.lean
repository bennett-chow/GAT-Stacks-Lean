/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardAveraging
import RicciFlow.Geometry.Flow.RicciFlow.NativeKilledAction
import DifferentialGeometry.Analysis.Integration.Measure.SublevelVolume

/-! # Physical volume on a strict regular sublevel -/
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

/-- The actual open carrier for the Dirichlet evolution. -/
def nativeStrictSublevel (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) : TopologicalSpace.Opens M :=
  ⟨{x | ρ x < l}, isOpen_lt ρ.contMDiff.continuous continuous_const⟩

/-- No boundary mass is charged when the open volume is sent to the closed sublevel. -/
def nativeSublevelVolumeContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ), RegularLevel (E := E) ρ l →
    let W := nativeStrictSublevel ρ l
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W.isOpen)
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    μ {x | ρ x = l} = 0 ∧
      Measure.map (Subtype.val : W → M) (riemannianVolumeMeasure 𝓘(ℝ, E) W (g.restrictOpen W)) =
        μ.restrict (domain ρ l)

open private smallRealModel from RicciFlow.Geometry.Operator.KahlerDirichletHessian in
private lemma positive_rank_null (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (rho : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ) (hreg : RegularLevel (E := E) rho a)
    (hpos : 0 < Module.finrank ℝ E) :
    riemannianVolumeMeasure 𝓘(ℝ, E) M g {x | rho x = a} = 0 := by
  classical
  -- Use the same change of model as the Kähler sublevel Stokes proof.
  let m := Module.finrank ℝ E - 1
  have hm : Module.finrank ℝ E = m + 1 := (Nat.sub_add_cancel hpos).symm
  obtain ⟨N, hN, hcharts, hsmooth, hsep, hσ, e⟩ :=
    smallRealModel (E := E) (M := M) (m + 1) hm
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  let I := 𝓘(ℝ, Topology.Morse.MorseModel (m + 1))
  let Phi : N ≃ₘ⟮I, 𝓘(ℝ, E)⟯ M := e
  let r : N → ℝ := rho ∘ Phi
  have hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r := rho.contMDiff.comp Phi.contMDiff
  have hregular : ∀ x : N, r x = a → ¬ Topology.Morse.IsCriticalPointAt I r x := by
    intro x hx hz
    apply hreg (Phi x) hx
    change mfderiv I 𝓘(ℝ, ℝ) r x = 0 at hz
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) rho (Phi x) = 0
    have hs : Function.Surjective (mfderiv I 𝓘(ℝ, E) Phi x) := by
      rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := Phi) (x := x) (by simp)]
      exact (Phi.mfderivToContinuousLinearEquiv (by simp) x).surjective
    rw [mfderiv_comp x (rho.contMDiff.mdifferentiable (by simp) _)
      (Phi.contMDiff.mdifferentiable (by simp) _)] at hz
    ext Z
    obtain ⟨Y, rfl⟩ := hs Z
    exact congrArg (fun T => T Y) hz
  let gN := Diffeomorph.pullbackMetricCross g Phi
  have hn := Topology.Morse.riemannianVolumeMeasure_levelSet_eq_zero I gN r a hr hregular
  have hs : MeasurableSet {x : N | r x = a} :=
    (isClosed_eq hr.continuous continuous_const).measurableSet
  unfold gN at hn
  rw [riemannianVolumeMeasure_pullback_cross, Measure.map_apply Phi.symm.continuous.measurable
    hs] at hn
  have he : Phi.symm ⁻¹' {x : N | r x = a} = {x | rho x = a} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, r, Function.comp_apply, Phi.apply_symm_apply]
  rwa [he] at hn

/-- The actual strict-sublevel inclusion carries the full closed-domain volume. -/
theorem native_sublevel_volume (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeSublevelVolumeContract g := by
  intro ρ l hr W _σW μ
  have hnull : μ {x | ρ x = l} = 0 := by
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with he | hp
    · let : Subsingleton E := Module.finrank_zero_iff.mp he
      have hz : Module.finrank ℂ E = 0 := Module.finrank_zero_iff.mpr inferInstance
      have hn := zero_rank_regular_level_empty hz ρ l hr
      have h : {x | ρ x = l} = (∅ : Set M) := by
        apply eq_empty_of_forall_notMem
        exact fun x hx => hn.false ⟨x, hx⟩
      rw [h, measure_empty]
    exact positive_rank_null g ρ l hr hp
  refine ⟨hnull, ?_⟩
  rw [map_riemannianVolumeMeasure_restrictOpen]
  apply Measure.restrict_congr_set
  filter_upwards [show ∀ᵐ x ∂μ, ρ x ≠ l by
    simpa only [ae_iff, not_not] using hnull] with x hx
  exact propext (show ρ x < l ↔ ρ x ≤ l from lt_iff_le_not_ge.trans
    ⟨fun h => h.1, fun h => ⟨h, fun h' => hx (le_antisymm h h')⟩⟩)

end DifferentialGeometry.PDE.RicciFlow
end
