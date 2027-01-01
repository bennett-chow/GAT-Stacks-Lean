/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsNatural

/-! # Inserting the genuine exterior jets into the canonical weak Bianchi integral -/
noncomputable section
open Bundle Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators Matrix Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The canonical weak Bianchi integral with projection and Hessian constants
supplied by the actual exterior geometry. The displayed zeroth, denominator
and first scalar jet premises are segregated intermediate inputs. They contain
no Hessian or projection derivative estimate. Constants precede every support
and test; local principal patches can use independent signs. -/
theorem original_inner_canonical_bianchi_integral_of_scalar_bounds
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    (D W₀ B₀ W₁ B₁ : ℝ) (hD : 0 < D)
    (hW₀ : 0 ≤ W₀) (hB₀ : 0 ≤ B₀) (hW₁ : 0 ≤ W₁) (hB₁ : 0 ≤ B₁) :
    ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀,
      ∃ F : ℝ, 11 ≤ F ∧ ∀ (a : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (T : ℝ)
      (ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M))
      (w b α : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (μ : M → Fin 3 → ℝ),
      HasCompactSupport (a : M → ℝ) → (∀ x, 0 ≤ a x) →
      (∀ x ∈ tsupport (a : M → ℝ), F ≤ f x ∧ metricScalarAt g x ≤ 5 ∧
        let σ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
        (σ 1+σ 2)/σ 0 ≤ 4*δ) →
      (∀ x ∈ tsupport (a : M → ℝ), BianchiActualPrincipalGerm g f x ν n ∧
        ((w : M → ℝ) =ᶠ[𝓝 x] fun y =>
          signedPrincipalSpectrum g y (potentialUnitNormal g f y) 0)) →
      (∀ x ∈ tsupport (a : M → ℝ),
        ∃ basis : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x),
          (∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0) ∧
          basis 0 = ν x ∧ basis 1 = n x ∧
          pointwiseHorizontalHodgeMatrix g x (fun k => basis k.succ) = Matrix.diagonal (μ x) ∧
          w x = μ x 0 ∧ b x = μ x 1+μ x 2 ∧ μ x 1 ≤ μ x 2) →
      (∀ x ∈ tsupport (a : M → ℝ), D ≤ w x-b x/2) →
      (∀ x ∈ tsupport (a : M → ℝ), |w x| ≤ W₀) →
      (∀ x ∈ tsupport (a : M → ℝ), |b x| ≤ B₀) →
      (∀ x ∈ tsupport (a : M → ℝ), Real.sqrt (normGradSqFun g w x) ≤ W₁) →
      (∀ x ∈ tsupport (a : M → ℝ), Real.sqrt (normGradSqFun g b x) ≤ B₁) →
      (∀ x ∈ tsupport (a : M → ℝ),
        (α : M → ℝ) =ᶠ[𝓝 x] fun y => 8*w y/(w y-b y/2)) →
      let Z := bianchiHorizontalTestField g ν n w α
      let C₀ := bianchiCenteredLowerTensor g ν n w b
      |∫ x, a x * gaussianWeight (f : M → ℝ) T x * inner0S g x 1
        (covDiv0SField g C₀ x) (partialEval0SField (metricTensorField g) Z x)
        ∂(riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)| ≤
      C * ∫ x, gaussianWeight (f : M → ℝ) T x * (μ x 2-μ x 1) *
        (a x + Real.sqrt (normGradSqFun g a x)*Real.sqrt (normGradSqFun g w x))
        ∂(riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨P,H,δ₀,hP,hH,hδ₀,hjets⟩ := original_inner_bianchi_actual_principal_jets_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  let A₀ := 8*(W₀+1)/D
  let A₁ := 4*((W₀+1)*B₁+B₀*W₁)/D^2
  let C := A₀+4*(A₁*W₁+A₀*(P*W₁+H))
  have hC : 0 < C := by dsimp [C,A₀,A₁]; positivity
  refine ⟨C,δ₀,hC,hδ₀,?_⟩
  intro δ hδ
  obtain ⟨F,hF,hjet⟩ := hjets δ hδ
  refine ⟨F,hF,?_⟩
  intro a T ν n w b α μ ha hapos hband hpatch hprincipal hden hw hb hdw hdb hα
  have hregular (x : M) (hx : x ∈ tsupport (a : M → ℝ)) :
      0 < normGradSqFun g f x ∧ ν x = potentialUnitNormal g f x := by
    have hfx := hF.trans (hband x hx).1
    have he := hn.2.2 x
    constructor
    · linarith [(hband x hx).2.1]
    · exact ((hpatch x hx).1.self_of_nhds).1
  have hphysical (x : M) (hx : x ∈ tsupport (a : M → ℝ)) :=
    hjet x (hband x hx).1 (hband x hx).2.1 (hband x hx).2.2 ν n w (hpatch x hx).1 (hpatch x hx).2
  have hi := bianchi_horizontal_divergence_contribution_bound_canonical g f a T ν n w b α μ
    ha hapos hregular hprincipal D (W₀+1) B₀ W₁ B₁ P H hD (by positivity) hB₀ hW₁ hB₁ hP.le hH.le
    hden (fun x hx => (hw x hx).trans (by linarith)) hb hdw hdb (fun x hx => (hphysical x hx).1)
    (fun x hx => (hphysical x hx).2) hα
  exact hi

end RicciFlow.VolumeDichotomy
