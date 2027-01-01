/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsIntegral
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsScalar
import RicciFlow.VolumeDichotomy.SignedIntrinsicGradientBounds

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

/-- The actual canonical compact weak Bianchi integral on the sufficiently
remote inner ratio band. Every coefficient and physical first/second jet bound
is derived from the original geometry, with the constant before scale and test.
This local-field version will also be transferred to the unoriented global tensors. -/
theorem original_inner_canonical_bianchi_integral_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    :
    let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
    ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀,
      ∃ F : ℝ, 11 ≤ F ∧ ∀ (a : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (T : ℝ)
      (ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M))
      (w b α : C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
      HasCompactSupport (a : M → ℝ) → (∀ x, 0 ≤ a x) →
      (∀ x ∈ tsupport (a : M → ℝ), F ≤ f x ∧ metricScalarAt g x ≤ 5 ∧
        let σ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
        (σ 1 + σ 2) / σ 0 ≤ 4 * δ) →
      (∀ x ∈ tsupport (a : M → ℝ), BianchiActualPrincipalGerm g f x ν n ∧
        ((w : M → ℝ) =ᶠ[𝓝 x] fun y => μ y 0) ∧
        ((b : M → ℝ) =ᶠ[𝓝 x] fun y => μ y 1 + μ y 2)) →
      (∀ x ∈ tsupport (a : M → ℝ),
        (α : M → ℝ) =ᶠ[𝓝 x] fun y => 8 * w y / (w y - b y / 2)) →
      let Z := bianchiHorizontalTestField g ν n w α
      let C₀ := bianchiCenteredLowerTensor g ν n w b
      |∫ x, a x * gaussianWeight (f : M → ℝ) T x * inner0S g x 1
        (covDiv0SField g C₀ x) (partialEval0SField (metricTensorField g) Z x)
        ∂(riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)| ≤
      C * ∫ x, gaussianWeight (f : M → ℝ) T x * (μ x 2 - μ x 1) *
        (a x + Real.sqrt (normGradSqFun g a x) * Real.sqrt (normGradSqFun g w x))
        ∂(riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) := by
  intro μ
  obtain ⟨D,δS,hD,hδS,hscalar⟩ := original_inner_bianchi_scalar_bounds_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  obtain ⟨V,δG,hV,hδG,hgrad⟩ := original_signed_spectral_gradients_on_ratio_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  obtain ⟨C,δI,hC,hδI,hint⟩ := original_inner_canonical_bianchi_integral_of_scalar_bounds
    hn hdim hzero κ hcompare hreg hexclude hvol D 5 20 V V hD
      (by norm_num) (by norm_num) hV.le hV.le
  refine ⟨C,min δI (min δS δG),hC,lt_min hδI (lt_min hδS hδG),?_⟩
  intro δ hδ
  obtain ⟨FI,hFI,hI⟩ := hint δ ⟨hδ.1,hδ.2.trans (min_le_left _ _)⟩
  obtain ⟨FS,_,hS⟩ := hscalar δ
    ⟨hδ.1,(hδ.2.trans (min_le_right _ _)).trans (min_le_left _ _)⟩
  obtain ⟨FG,_,hG⟩ := hgrad δ
    ⟨hδ.1,(hδ.2.trans (min_le_right _ _)).trans (min_le_right _ _)⟩
  refine ⟨max FI (max FS FG),hFI.trans (le_max_left _ _),?_⟩
  intro a T ν n w b α ha hapos hband hpatch hα
  have hbandI (x : M) (hx : x ∈ tsupport (a : M → ℝ)) :
      FI ≤ f x ∧ metricScalarAt g x ≤ 5 ∧ (μ x 1 + μ x 2) / μ x 0 ≤ 4 * δ :=
    ⟨(le_max_left _ _).trans (hband x hx).1,(hband x hx).2⟩
  have hs (x : M) (hx : x ∈ tsupport (a : M → ℝ)) :
      |w x| ≤ 5 ∧ |b x| ≤ 20 ∧ D ≤ w x - b x / 2 := by
    have h := hS x ((le_max_left _ _).trans
      ((le_max_right _ _).trans (hband x hx).1)) (hband x hx).2.1 (hband x hx).2.2
    have hw : w x = μ x 0 := (hpatch x hx).2.1.self_of_nhds
    have hb : b x = μ x 1 + μ x 2 := (hpatch x hx).2.2.self_of_nhds
    simpa only [hw,hb] using h
  have hg (x : M) (hx : x ∈ tsupport (a : M → ℝ)) :
      Real.sqrt (normGradSqFun g w x) ≤ V ∧ Real.sqrt (normGradSqFun g b x) ≤ V := by
    have h := hG x ((le_max_right _ _).trans
      ((le_max_right _ _).trans (hband x hx).1)) (hband x hx).2.1 (hband x hx).2.2
      w b (hpatch x hx).2.1 (hpatch x hx).2.2
    constructor <;> nlinarith [Real.sqrt_nonneg (normGradSqFun g w x),
      Real.sqrt_nonneg (normGradSqFun g b x)]
  have hp (x : M) (hx : x ∈ tsupport (a : M → ℝ)) :
      ∃ basis : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x),
        (∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0) ∧
        basis 0 = ν x ∧ basis 1 = n x ∧
        pointwiseHorizontalHodgeMatrix g x (fun k => basis k.succ) = Matrix.diagonal (μ x) ∧
        w x = μ x 0 ∧ b x = μ x 1 + μ x 2 ∧ μ x 1 ≤ μ x 2 := by
    obtain ⟨_,e,ho,h0,h1,hd,hl,_⟩ := (hpatch x hx).1.self_of_nhds
    exact ⟨e,ho,h0,h1,hd,(hpatch x hx).2.1.self_of_nhds,(hpatch x hx).2.2.self_of_nhds,hl⟩
  exact hI a T ν n w b α μ ha hapos hbandI
    (fun x hx => ⟨(hpatch x hx).1,(hpatch x hx).2.1⟩) hp
    (fun x hx => (hs x hx).2.2) (fun x hx => (hs x hx).1)
    (fun x hx => (hs x hx).2.1) (fun x hx => (hg x hx).1)
    (fun x hx => (hg x hx).2) hα

end RicciFlow.VolumeDichotomy
