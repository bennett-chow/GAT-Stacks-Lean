/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalHermitianMetric
import RicciFlow.Analysis.Complex.CanonicalRealTangentJMap
import RicciFlow.Analysis.Complex.PositiveReal11VolumeDensity
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Defs

/-!
# Chart volume of a smooth Hermitian metric

The original metric determines its canonical fundamental form. The volume
identity retains the actual native frame, including singular chart derivatives.
-/

set_option autoImplicit false
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."

noncomputable section
open Bundle
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.AnalyticMMP

namespace ComplexManifold

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

private theorem canonical_wedge_sq_gram (n : ℕ) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Fin n → ℂ) M)
    (hg : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, Fin n → ℂ) x),
      g.inner x (canonicalRealTangentJ x v) (canonicalRealTangentJ x w) = g.inner x v w)
    (x : M) (v : Fin (2 * n) → TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :
    (ContinuousAlternatingMap.twoFormWedgePower (canonicalFundamentalForm g x) n v /
      (Nat.factorial n : ℝ)) ^ 2 = (Matrix.of (fun i j => g.inner x (v i) (v j))).det := by
  let a := canonicalFundamentalForm g x
  let J := canonicalRealTangentJ (E := Fin n → ℂ) (M := M) x
  let b : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :=
    ordinaryComplexBasis n
  have hbase := ContinuousAlternatingMap.twoFormWedgePower_sq_eq_gram n a J b
    (canonicalRealTangentJ_sq x)
    (g.fundamentalForm_invariant canonicalRealTangentJ canonicalRealTangentJ_sq hg x)
    (g.fundamentalForm_positive canonicalRealTangentJ canonicalRealTangentJ_sq hg x)
  have hvalue (w y : TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :
      a ![w, J y] = g.inner x w y := by
    change canonicalFundamentalForm g x ![w, canonicalRealTangentJ x y] = _
    rw [canonicalFundamentalForm_apply g hg]
    exact hg x w y
  change (ContinuousAlternatingMap.twoFormWedgePower a n v / (Nat.factorial n : ℝ)) ^ 2 = _
  rw [ContinuousAlternatingMap.normalized_twoFormWedgePower_apply_eq_det_mul a n b v,
    mul_pow, hbase]
  exact (ContinuousAlternatingMap.det_twoFormGram_eq_sq_mul a J n b v).symm.trans
    (congrArg Matrix.det (Matrix.ext fun i j => hvalue (v i) (v j)))

/-- Native density equals the absolute canonical top wedge for every parametrization,
including one with a singular derivative. -/
theorem paramDensity_canonicalFundamentalForm (n : ℕ) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Fin n → ℂ) M)
    (hg : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, Fin n → ℂ) x),
      g.inner x (canonicalRealTangentJ x v) (canonicalRealTangentJ x w) = g.inner x v w)
    (φ : (Fin n → ℂ) → M) (z : Fin n → ℂ) :
    Integral.Measure.paramDensity g φ z =
      |ContinuousAlternatingMap.twoFormWedgePower (canonicalFundamentalForm g (φ z)) n
        (fun k => mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ z
          (nativeComplexFrame n k))| / (Nat.factorial n : ℝ) := by
  let D := mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ z
  have hw := canonical_wedge_sq_gram n g hg (φ z) (fun k => D (nativeComplexFrame n k))
  rw [Integral.Measure.paramDensity_apply]
  have hm : (Integral.Measure.paramGramMatrix g φ z).det =
      (Matrix.of (fun i j => g.inner (φ z) (D (nativeComplexFrame n i))
        (D (nativeComplexFrame n j)))).det := by
    rw [← Matrix.det_submatrix_equiv_self (finCongr (complexModelRealDimension n)).symm
      (Integral.Measure.paramGramMatrix g φ z)]
    rfl
  rw [hm, ← hw, Real.sqrt_sq_eq_abs, abs_div,
    abs_of_nonneg (show 0 ≤ (Nat.factorial n : ℝ) from Nat.cast_nonneg _)]

private theorem canonicalJ_model (n : ℕ) (x : Fin n → ℂ)
    (v : TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x (canonicalRealTangentJ x v) =
      Complex.I • NormedSpace.fromTangentSpace (𝕜 := ℝ) x v := by
  have h := chartDerivative_canonicalRealTangentJ
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, Fin n → ℂ)) (n := ∞) x)
    (mem_chart_source (Fin n → ℂ) x) v
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
      (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) id x (canonicalRealTangentJ x v)) =
      Complex.I • (NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) id x v) at h
  simpa only [mfderiv_id, ContinuousLinearMap.id_apply] using h

private theorem wedge_mfderiv_eq_zero_of_not_injective (n : ℕ) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
    (φ : (Fin n → ℂ) → M) (z : Fin n → ℂ)
    (a : TangentSpace 𝓘(ℝ, Fin n → ℂ) (φ z) [⋀^Fin 2]→L[ℝ] ℝ)
    (hD : ¬ Function.Injective (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ z)) :
    ContinuousAlternatingMap.twoFormWedgePower a n
      (fun k => mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ z
        (ordinaryComplexFrame n k)) / (Nat.factorial n : ℝ) = 0 := by
  let D : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ z
  have hd : LinearMap.det D.toLinearMap = 0 :=
    LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
      (fun h => hD (LinearMap.ker_eq_bot.mp h))
  have hb : (ordinaryComplexBasis n).det (D ∘ ordinaryComplexFrame n) = 0 := by
    rw [← ordinaryComplexBasis_coe n]
    change (ordinaryComplexBasis n).det (D.toLinearMap ∘ ordinaryComplexBasis n) = 0
    rw [Module.Basis.det_comp, hd, zero_mul]
  rw [ContinuousAlternatingMap.normalized_twoFormWedgePower_apply_eq_det_mul
    a n (ordinaryComplexBasis n)]
  change (ordinaryComplexBasis n).det (D ∘ ordinaryComplexFrame n) * _ = 0
  rw [hb, zero_mul]

private theorem wedge_mfderiv_pos_of_intertwining (n : ℕ) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Fin n → ℂ) M)
    (hg : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, Fin n → ℂ) x),
      g.inner x (canonicalRealTangentJ x v) (canonicalRealTangentJ x w) = g.inner x v w)
    (φ : (Fin n → ℂ) → M) (z : Fin n → ℂ)
    (hD : ∀ v : TangentSpace 𝓘(ℝ, Fin n → ℂ) z,
      mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ z (canonicalRealTangentJ z v) =
        canonicalRealTangentJ (φ z) (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ z v))
    (hi : Function.Injective (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ z)) :
    0 < ContinuousAlternatingMap.twoFormWedgePower (canonicalFundamentalForm g (φ z)) n
      (fun k => mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ z
        (ordinaryComplexFrame n k)) / (Nat.factorial n : ℝ) := by
  let D := mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ z
  let a : TangentSpace 𝓘(ℝ, Fin n → ℂ) z [⋀^Fin 2]→L[ℝ] ℝ :=
    (canonicalFundamentalForm g (φ z)).compContinuousLinearMap D
  have heval (v w : TangentSpace 𝓘(ℝ, Fin n → ℂ) z) :
      a ![v, w] = canonicalFundamentalForm g (φ z) ![D v, D w] := by
    simp only [a, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    ext i
    fin_cases i <;> rfl
  have hinv (v w : TangentSpace 𝓘(ℝ, Fin n → ℂ) z) :
      a ![canonicalRealTangentJ z v, canonicalRealTangentJ z w] = a ![v, w] := by
    rw [heval, heval, hD, hD]
    exact g.fundamentalForm_invariant canonicalRealTangentJ canonicalRealTangentJ_sq
      hg (φ z) (D v) (D w)
  have hpos (v : TangentSpace 𝓘(ℝ, Fin n → ℂ) z) (hv : v ≠ 0) :
      0 < a ![v, canonicalRealTangentJ z v] := by
    rw [heval, hD]
    exact g.fundamentalForm_positive canonicalRealTangentJ canonicalRealTangentJ_sq
      hg (φ z) (D v) (fun h => hv (hi (h.trans D.map_zero.symm)))
  have h := positiveReal11_wedge_ordinary_pos n z a
    (canonicalRealTangentJ (E := Fin n → ℂ) (M := Fin n → ℂ) z)
    (canonicalRealTangentJ_sq z) (canonicalJ_model n z) hinv hpos
  exact lt_of_lt_of_eq h (congrArg (fun r : ℝ => r / (Nat.factorial n : ℝ))
    (ContinuousAlternatingMap.twoFormWedgePower_compContinuousLinearMap_apply
      (canonicalFundamentalForm g (φ z)) D n (ordinaryComplexFrame n)))

universe u v

/-- The entire original-manifold chart-volume family. Holomorphic regularity
produces orientation nonnegativity, with strict positivity for injective derivatives.
The density uses the original metric and the actual native chart frame. -/
theorem canonicalHermitianChartVolume
    (n : ℕ) (Time : Type v) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ M]
    (g : Time → SmoothRiemannianMetric 𝓘(ℝ, Fin n → ℂ) M)
    (hg : ∀ (t : Time) (x : M) (v w : TangentSpace 𝓘(ℝ, Fin n → ℂ) x),
      (g t).inner x (canonicalRealTangentJ x v) (canonicalRealTangentJ x w) =
        (g t).inner x v w)
    (φ : (Fin n → ℂ) → M) (z : Fin n → ℂ)
    (hφ : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ φ z) (t : Time) :
    let dφ := mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ z
    let «ω» := canonicalFundamentalForm (g t)
    Integral.Measure.paramDensity (g t) φ z =
      |ContinuousAlternatingMap.twoFormWedgePower («ω» (φ z)) n
        (fun k => dφ (nativeComplexFrame n k))| / (Nat.factorial n : ℝ) ∧
    0 ≤ ContinuousAlternatingMap.twoFormWedgePower («ω» (φ z)) n
      (fun k => dφ (ordinaryComplexFrame n k)) / (Nat.factorial n : ℝ) ∧
    (Function.Injective dφ →
      0 < ContinuousAlternatingMap.twoFormWedgePower («ω» (φ z)) n
        (fun k => dφ (ordinaryComplexFrame n k)) / (Nat.factorial n : ℝ)) := by
  dsimp only
  have hpos := wedge_mfderiv_pos_of_intertwining n (g t) (hg t) φ z
    (fun w => canonicalRealTangentJ_mfderiv (hφ.mdifferentiableAt (by simp)) w)
  refine ⟨paramDensity_canonicalFundamentalForm n (g t) (hg t) φ z, ?_, hpos⟩
  by_cases hi : Function.Injective (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) φ z)
  · exact (hpos hi).le
  · rw [wedge_mfderiv_eq_zero_of_not_injective n φ z _ hi]

end ComplexManifold
