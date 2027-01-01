/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompactInitialLift
import OriginalSublevelApproximationSources

/-! # One bound for a fixed source on the exhaustion -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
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

/-- The cost is fixed before the level. Every sufficiently large admissible
sublevel has a forward path with that bound and the prescribed initial trace. -/
def nativeCompactSublevelActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (v : M → ℝ) (B : ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ v → HasCompactSupport v →
    0 ≤ B → (∀ x, |v x| ≤ B) →
    let g := fun t => S.family.metric (c - T + t)
    let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
    let ν := volume.restrict (Ioo 0 T)
    let C := fun t x => metricScalarAt (g t) x ^ 2 / 2 + tensorSq (g t) (ricciBilinear (g t)) x
    let J := fun t => ∫ x, C t x ∂m t
    (∀ᵐ t ∂ν, IsKahler (g t) ∧ Integrable (C t) (m t)) → Integrable J ν →
    let A₀ := (∫ x, normGradSqFun (g 0) v x ∂m 0) + B ^ 2 * ∫ t, J t ∂ν
    ∀ ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ∀ᶠ l : ℝ in atTop,
      IsCompact (domain ρ l) → RegularLevel (E := E) ρ l →
      (∀ᵐ t ∂ν, LeviNonnegative (g t) ρ l) →
      let W := nativeStrictSublevel ρ l
      let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W.isOpen)
      let SW := solutionOnRestrictOpen S W
      let q := SW.family.metric c
      let μ := riemannianVolumeMeasure 𝓘(ℝ, E) W q
      let h := fun t => SW.family.metric (c - T + t)
      let ξ := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) W (h t)
      let η := fun t => (m t).restrict (domain ρ l)
      let L := Lp ℝ 2 μ
      let f := fun x : W => v (x : M)
      tsupport v ⊆ (W : Set M) ∧ HasCompactSupport f ∧
      (∀ t, Measure.map (Subtype.val : W → M) (ξ t) = η t) ∧
      (∀ t, ∀ x : W, laplacian (LeviCivita (h t)) (h t) f x =
        laplacian (LeviCivita (g t)) (g t) v (x : M)) ∧
      ∃ (F : NativeSlabEvolution (c := c) SW hT) (P : L →L[ℝ] L), ∃ V u w,
        nativeForwardEndpointPairing SW hT F P ∧
        nativeForwardHeatPath SW hT F V u ∧ nativeForwardBalance SW hT F V u ∧
        nativeForwardRepresentative SW hT (c := c) u w ∧
        nativeForwardPhysicalBalance SW hT F V u w ∧
        (∀ t ∈ Ioo 0 T, ∀ x : W,
          HasDerivAt (fun r => w r x) (laplacian (LeviCivita (h t)) (h t) (w t) x) t) ∧
        (∀ t ∈ Ioo 0 T, ∀ x, |w t x| ≤ B) ∧
        (u ⟨0, le_rfl, hT.le⟩ : W → ℝ) =ᵐ[μ] f ∧
        u ⟨T, hT.le, le_rfl⟩ = P (u ⟨0, le_rfl, hT.le⟩) ∧
        (∀ t ∈ Ioo 0 T, nativeSublevelJetAgreement (g t) ρ l (w t)) ∧
        (∀ᵐ t ∂ν, nativeDirichletApproximation (g t) ρ l (nativeSublevelLift W (w t))) ∧
        let Z := fun t => ∫ x, laplacian (LeviCivita (h t)) (h t) (w t) x ^ 2 ∂ξ t
        Integrable Z ν ∧ (∫ t, Z t ∂ν) ≤ A₀ ∧
        nativeActionBound ν η (fun t =>
          tensorSq (g t) (hermitianHessian (g t) (nativeSublevelLift W (w t)))) (A₀ / 2)

/-- Place the level above the compact support before using either action
inequality. Only the physical energy and the ambient curvature enter the cost. -/
theorem native_compact_sublevel_action {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : nativeCompactSublevelActionContract S := by
  intro hS c T hT hKD v B hv hc hB hvB g m ν C J hg hJ A₀ ρ
  have hcompact : IsCompact (tsupport v) := hc
  obtain ⟨a, ha⟩ := hcompact.bddAbove_image ρ.contMDiff.continuous.continuousOn
  filter_upwards [eventually_gt_atTop a] with l hl
  intro hcl hr hlev W _σW SW q μ h ξ η L f
  have hs : tsupport v ⊆ (W : Set M) := fun x hx =>
    show ρ x < l from lt_of_le_of_lt (ha ⟨x, hx, rfl⟩) hl
  obtain ⟨hfc, z, hz, henergy⟩ :=
    native_compact_initial_lift (I := 𝓘(ℝ, E)) W q v hv hc hs
  obtain ⟨hm, F, P, _, _, hP, _, _, _, hf⟩ :=
    native_uniform_sublevel_action S hS c T hT hKD ρ l hcl hr
  let y := scalarH1ToL2 q z
  have hy : ∀ᵐ x ∂μ, |y x| ≤ B := by
    filter_upwards [hz] with x hx
    exact le_trans (congrArg abs hx).le (hvB x)
  obtain ⟨V, u, w, hp, hb, hw, _, hj, _, hap, hcost, he, hd, h0, hT', _, hbound⟩ := hf y
  refine ⟨hs, hfc, fun t => hm (c - T + t), fun t => laplacian_restrictOpen (g t) W v hv,
    F, P, V, u, w, hP, hp, hb, hw, he, hd, ?_, ?_, ?_, hj, hap, ?_⟩
  · exact fun t ht => (hbound B hB hy ⟨t, ht.1.le, ht.2.le⟩).2.2 ht
  · rw [h0]
    exact hz
  · rw [h0]
    exact hT'
  have hk := (hg.and hlev).mono fun _ ht => And.intro ht.1.1 (And.intro ht.2 ht.1.2)
  have hact := hcost B hB hy hk hJ z rfl
  have hcmp := F.metricBound (c - T + 0)
    (show c - T + 0 ∈ Icc (c - T) c from ⟨by simp, by linarith⟩)
  have heq := (henergy (g 0) _ hcmp).1
  have hh := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    F.metricBound (c - T + t) ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
  have hid : scalarMetricFamilyEnergy q h hh ⟨0, le_rfl, hT.le⟩ z z =
      ∫ x, normGradSqFun (g 0) v x ∂m 0 := heq
  dsimp only at hact
  rw [hid] at hact
  exact hact

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_compact_sublevel_action))

end DifferentialGeometry.PDE.RicciFlow
end
