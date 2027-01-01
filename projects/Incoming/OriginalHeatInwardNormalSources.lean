/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeInwardNormal
import OriginalHeatInwardVolumeSources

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

/-- The model density implication with an actual normalized operator in hand. -/
def nativeNormalizedDensity (n : ℕ) : Prop :=
  let X := ℝ × EuclideanSpace ℝ (Fin n)
  let H := {z : X | 0 < z.1}
  ∀ h : SmoothRiemannianMetric 𝓘(ℝ, X) X,
    let c := normGradSqFun h (Prod.fst : X → ℝ)
    ContDiff ℝ ∞ c → (∀ z, 0 < c z) → ∀ L₀ : NativeInwardOperator n,
    (∀ (f : X → ℝ) (z : X), ContDiffAt ℝ 2 f z →
      laplacian (LeviCivita h) h f z / c z = nativeInwardApply L₀ f z) →
    let ν := volume.restrict H
    let T := fun (w : X → ℝ) z => w z ^ 2 + normGradSqFun h w z
    let G := fun (w : X → ℝ) z => T w z + laplacian (LeviCivita h) h w z ^ 2
    ∀ O L : Set X, IsOpen O → IsCompact L → L ⊆ O →
    ∀ F : X → ℝ, tsupport F ⊆ L → ContDiffOn ℝ ∞ F H → (∀ z ∉ H, F z = 0) →
      Integrable (G F) ν →
      (∃ v : ℕ → X → ℝ, (∀ j, ContDiff ℝ ∞ (v j) ∧ tsupport (v j) ⊆ L ∩ H) ∧
        (∀ j, Integrable (T (F - v j)) ν) ∧
        Tendsto (fun j => ∫ z, T (F - v j) z ∂ν) atTop (𝓝 0)) →
      ∀ ε : ℝ, 0 < ε → ∃ w : X → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
        tsupport w ⊆ O ∧ (∀ z, z.1 = 0 → w z = 0) ∧ Integrable (G (w - F)) ν ∧
        (∫ z, G (w - F) z ∂ν) ≤ ε

/-- The normalized model problem suffices at every physical heat slice. -/
def nativeHeatInwardNormalContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  (∀ n, nativeNormalizedDensity n) →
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
    ∃ Q : ∀ x, ρ x = l → NativeSublevelPatch ρ l x,
    (∀ x, ∀ hx : ρ x = l, nativePatchTransportContract (Q x hx)) ∧
    (∀ x, ∀ hx : ρ x = l, ∀ t ∈ Ioo 0 T,
      nativePatchMetricContract (S.family.metric (c - T + t)) (Q x hx)) ∧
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
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
          nativeSublevelTrace (S.family.metric (c - T + t)) ρ l
            (fun x => χ x * nativeSublevelLift W (w t) x)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x, ∀ hx : ρ x = l,
          ∀ χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, tsupport (χ : M → ℝ) ⊆ (Q x hx).U →
            nativePatchCoordinateTrace (S.family.metric (c - T + t)) (Q x hx)
              (fun y => χ y * nativeSublevelLift W (w t) y)) ∧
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
            (∀ᵐ x ∂η t, -K ≤ metricScalarAt (g t) x)) →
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

/-- Supply the normalized expression for the same coordinate metric at
each occurrence of the half-space density problem. -/
theorem native_heat_inward_normal {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : nativeHeatInwardNormalContract S := by
  intro hd
  apply native_heat_inward_volume S
  intro n h
  obtain ⟨hc, hp, L, he⟩ := native_inward_normal n h
  exact hd n h hc hp L he

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_heat_inward_normal))

end DifferentialGeometry.PDE.RicciFlow
end
