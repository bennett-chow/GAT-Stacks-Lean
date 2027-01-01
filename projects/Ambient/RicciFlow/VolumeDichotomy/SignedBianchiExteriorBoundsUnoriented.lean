/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsWeakIntegral
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsScalar
import RicciFlow.VolumeDichotomy.SignedIntrinsicGradientBounds

/-! # The actual global unoriented weak Bianchi exterior estimate -/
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

/-- The actual global canonical weak Bianchi integral, from the original
geometry and local principal germs of the supplied C0,Z. The same global fields
may be used by other identities from a common atlas. No orientability or supplied
scalar, projection, Hessian or test-derivative bound is assumed. -/
theorem original_inner_unoriented_bianchi_integral_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c) :
    let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
    ∃ K δ₀ : ℝ, 0 < K ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, ∃ F : ℝ, 11 ≤ F ∧
      ∀ (a : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (T : ℝ)
        (C₀ : Tensor0SField (I := 𝓘(ℝ, E)) (M := M) ∞ 2)
        (Z : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M))
        (w b α : C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
      HasCompactSupport (a : M → ℝ) → (∀ x, 0 ≤ a x) →
      (∀ x ∈ tsupport (a : M → ℝ), F ≤ f x ∧ metricScalarAt g x ≤ 5 ∧
        (μ x 1 + μ x 2) / μ x 0 ≤ 4 * δ) →
      (∀ x ∈ tsupport (a : M → ℝ),
        ∃ ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M),
          BianchiActualPrincipalGerm g f x ν n ∧
          (∀ᶠ y in 𝓝 x, C₀ y = bianchiCenteredLowerTensor g ν n w b y) ∧
          ((fun y => Z y) =ᶠ[𝓝 x] fun y => bianchiHorizontalTestField g ν n w α y)) →
      (∀ x ∈ tsupport (a : M → ℝ),
        ((w : M → ℝ) =ᶠ[𝓝 x] fun y => μ y 0) ∧
        ((b : M → ℝ) =ᶠ[𝓝 x] fun y => μ y 1 + μ y 2)) →
      (∀ x ∈ tsupport (a : M → ℝ),
        (α : M → ℝ) =ᶠ[𝓝 x] fun y => 8 * w y / (w y - b y / 2)) →
      |∫ x, a x * gaussianWeight (f : M → ℝ) T x * covDiv0SField g C₀ x ![Z x]
        ∂(riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)| ≤
      K * ∫ x, gaussianWeight (f : M → ℝ) T x * (μ x 2 - μ x 1) *
        (a x + Real.sqrt (normGradSqFun g a x) * Real.sqrt (normGradSqFun g w x))
        ∂(riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) := by
  intro μ
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨D,δS,hD,hδS,hscalar⟩ := original_inner_bianchi_scalar_bounds_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  obtain ⟨V,δG,hV,hδG,hgrad⟩ := original_signed_spectral_gradients_on_ratio_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  obtain ⟨P,H,δJ,hP,hH,hδJ,hjet⟩ := original_inner_bianchi_actual_principal_jets_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  let A₀ := 8 * 5 / D
  let A₁ := 4 * (5 * V + 20 * V) / D ^ 2
  let J := 4 * (A₁ * V + A₀ * (P * V + H))
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  have hJ : 0 ≤ J := by dsimp [J,A₀,A₁]; positivity
  refine ⟨A₀ + J,min δJ (min δS δG),by positivity,lt_min hδJ (lt_min hδS hδG),?_⟩
  intro δ hδ
  obtain ⟨FJ,hFJ,hJP⟩ := hjet δ ⟨hδ.1,hδ.2.trans (min_le_left _ _)⟩
  obtain ⟨FS,_,hS⟩ := hscalar δ
    ⟨hδ.1,(hδ.2.trans (min_le_right _ _)).trans (min_le_left _ _)⟩
  obtain ⟨FG,_,hG⟩ := hgrad δ
    ⟨hδ.1,(hδ.2.trans (min_le_right _ _)).trans (min_le_right _ _)⟩
  refine ⟨max FJ (max FS FG),hFJ.trans (le_max_left _ _),?_⟩
  intro a T C₀ Z w b α ha hapos hband hlocal hvalues hα
  have hs (x : M) (hx : x ∈ tsupport (a : M → ℝ)) :
      |w x| ≤ 5 ∧ |b x| ≤ 20 ∧ D ≤ w x - b x / 2 := by
    have h := hS x ((le_max_left _ _).trans
      ((le_max_right _ _).trans (hband x hx).1)) (hband x hx).2.1 (hband x hx).2.2
    have hw : w x = μ x 0 := (hvalues x hx).1.self_of_nhds
    have hb : b x = μ x 1 + μ x 2 := (hvalues x hx).2.self_of_nhds
    simpa only [hw,hb] using h
  have hg (x : M) (hx : x ∈ tsupport (a : M → ℝ)) :
      Real.sqrt (normGradSqFun g w x) ≤ V ∧ Real.sqrt (normGradSqFun g b x) ≤ V := by
    have h := hG x ((le_max_right _ _).trans
      ((le_max_right _ _).trans (hband x hx).1)) (hband x hx).2.1 (hband x hx).2.2
      w b (hvalues x hx).1 (hvalues x hx).2
    constructor <;> nlinarith [Real.sqrt_nonneg (normGradSqFun g w x),
      Real.sqrt_nonneg (normGradSqFun g b x)]
  have hnorms (x : M) (hx : x ∈ tsupport (a : M → ℝ)) :
      Real.sqrt (2 * normSq0S g x 2 (C₀ x)) = μ x 2 - μ x 1 ∧
      C₀ x ![gradFun g f x,Z x] = 0 ∧
      Real.sqrt (g.inner x (Z x) (Z x)) ≤ A₀ * Real.sqrt (normGradSqFun g w x) ∧
      Real.sqrt (normSq0S g x 2 (metricNabla0S g
        (partialEval0SField (metricTensorField g) Z) x)) ≤ J := by
    obtain ⟨ν,n,hprincipal,hC,hZ⟩ := hlocal x hx
    obtain ⟨hνactual,e,ho,h0,h1,hd,hl,_⟩ := hprincipal.self_of_nhds
    have hw : w x = μ x 0 := (hvalues x hx).1.self_of_nhds
    have hb : b x = μ x 1 + μ x 2 := (hvalues x hx).2.self_of_nhds
    have hνunit : g.inner x (ν x) (ν x) = 1 := by rw [← h0,ho]; simp
    have hnunit : g.inner x (n x) (n x) = 1 := by rw [← h1,ho]; simp
    have hnν : g.inner x (n x) (ν x) = 0 := by rw [← h0,← h1,ho]; simp
    have hνn : g.inner x (ν x) (n x) = 0 := by rw [g.symm]; exact hnν
    have hp : 0 < normGradSqFun g f x := by
      have hfx := hFJ.trans ((le_max_left _ _).trans (hband x hx).1)
      have he := hn.2.2 x
      linarith [(hband x hx).2.1]
    have hphysical := hJP x ((le_max_left _ _).trans (hband x hx).1)
      (hband x hx).2.1 (hband x hx).2.2 ν n w hprincipal (hvalues x hx).1
    refine ⟨bianchi_global_centered_gap_eq_of_local_principal g w b C₀ ν n x hC
      e ho h0 h1 (μ x) hd hw hb hl,
      bianchi_global_centered_potential_first_of_local g f w b C₀ ν n x hC
        hp hνactual hνunit hnν (Z x),
      bianchi_global_test_norm_le_of_local g ν n Z w b α x hνunit hnunit hνn hZ
        D 5 hD (by norm_num) (hs x hx).2.2 (hs x hx).1 (hα x hx),?_⟩
    exact bianchi_global_test_derivative_bound_of_local_principal g ν n Z w b α x e ho h0 h1 hZ
      D 5 20 V V P H hD (by norm_num) (by norm_num) (hs x hx).2.2 (hs x hx).1
      (hs x hx).2.1 (hg x hx).1 (hg x hx).2 hphysical.1 hphysical.2 (hα x hx)
  exact bianchi_global_canonical_integral_of_physical_test_bounds g f a w T C₀ Z
    (fun x => μ x 2 - μ x 1) ha hapos
    (fun x hax => (hnorms x (subset_tsupport (a : M → ℝ) hax)).2.1)
    (fun x hx => (hnorms x hx).1) A₀ J hA₀.le hJ
    (fun x hx => (hnorms x hx).2.2.1) (fun x hx => (hnorms x hx).2.2.2)

end RicciFlow.VolumeDichotomy
