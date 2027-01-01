/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeCharacteristic
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeMaps

/-! # Tangent space and metric of the actual fixed-time chart inclusion -/
noncomputable section
open Set TopologicalSpace DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.SpacetimeChart
universe u
variable {I : Set ℝ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {A : Set (SpacetimeChart I X time)} {n : ℕ}

/-- The differential of the spatial inclusion at any point of any open chart patch
has image precisely the clock-vertical space. The time-product metric induces the
original slice metric on this image. -/
theorem fixed_time_chart_tangent_isometry
    (hc : ∀ φ ∈ A, ∀ ψ ∈ A, φ.Compatible ψ)
    (φ : SpacetimeChart I X time) (hφ : φ ∈ A) (hn : φ.dim = n) :
    let C := coveredSpacetimeModel n
    letI := CoveredSpacetime.isManifold_of_compatible (n := n) hc
    ∀ (G : SmoothRiemannianMetric C (CoveredSpacetime A n)),
      CoveredSpacetime.HasTimeProductMetric G →
      ∀ (V : Opens φ.Carrier) (s : φ.interiorTimeDomain) (x : V),
        let e (y : V) := φ.toCoveredSpacetime hφ hn (s,y.val)
        let L := mfderiv (𝓡 φ.dim) C e x
        (∀ v : TangentSpace C (e x), mvfderiv C CoveredSpacetime.clock (e x) v = 0 ↔
          ∃ w : TangentSpace (𝓡 φ.dim) x, L w = v) ∧
        ∀ v w : TangentSpace (𝓡 φ.dim) x,
          G.inner (e x) (L v) (L w) = ((φ.metric s).restrictOpen V).inner x v w := by
  intro C G metric V s x e L
  let := CoveredSpacetime.isManifold_of_compatible (n := n) hc
  let J := (𝓘(ℝ)).prod (𝓡 φ.dim)
  let χ := φ.toCoveredSpacetime hφ hn
  let p := (s,x.val)
  let inc (y : V) := (s,y.val)
  let : Nonempty (φ.interiorTimeDomain × φ.Carrier) := ⟨p⟩
  have chart := (φ.coveredPartialDiffeomorph hc hφ hn).isLocalDiffeomorphAt J C ∞
    (show p ∈ (φ.coveredPartialDiffeomorph hc hφ hn).source from mem_univ _)
  change IsLocalDiffeomorphAt J C ∞ χ p at chart
  have smooth : ContMDiff (𝓡 φ.dim) J ∞ inc := contMDiff_const.prodMk contMDiff_subtype_val
  have deriv (w : TangentSpace (𝓡 φ.dim) x) : L w = mfderiv J C χ p (0,w) := by
    change mfderiv (𝓡 φ.dim) C (χ ∘ inc) x w = _
    rw [mfderiv_comp x (chart.contMDiffAt.mdifferentiableAt (by simp))
      (smooth.mdifferentiableAt (by simp))]
    have inclusion : mfderiv (𝓡 φ.dim) J inc x w = (0,w) := by
      dsimp only [inc]
      rw [mfderiv_prodMk mdifferentiableAt_const
          (DifferentialGeometry.hasMFDerivAt_subtype_val V x).mdifferentiableAt,
        mfderiv_const,mfderiv_subtype_val]
      rfl
    exact congrArg (mfderiv J C χ p) inclusion
  let equiv := chart.mfderivToContinuousLinearEquiv (by simp)
  constructor
  · intro v
    constructor
    · intro vertical
      obtain ⟨z, atV⟩ := equiv.surjective v
      change mfderiv J C χ p z = v at atV
      have timeZero := φ.clock_derivative_toCoveredSpacetime hc hφ hn p z
      have zt : z.1 = 0 := timeZero.symm.trans ((congrArg (mvfderiv C CoveredSpacetime.clock
        (e x)) atV).trans vertical)
      refine ⟨z.2,(deriv _).trans ?_⟩
      have split : ((0,z.2) : TangentSpace J p) = z := Prod.ext zt.symm rfl
      exact (congrArg (mfderiv J C χ p) split).trans atV
    · rintro ⟨w,rfl⟩
      rw [deriv]
      exact φ.clock_derivative_toCoveredSpacetime hc hφ hn p (0,w)
  · intro v w
    rw [deriv,deriv]
    simpa only [zero_mul,zero_add,SmoothRiemannianMetric.restrictOpen_inner] using
      metric φ hφ hn p (0,v) (0,w)

end RicciFlow.Geometry.SpacetimeChart
