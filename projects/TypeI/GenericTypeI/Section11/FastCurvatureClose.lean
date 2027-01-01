module

public import GenericTypeI.Statements.Section11
public import GenericTypeI.Statements.Section05Early
public import GenericTypeI.Section10.FastCharts
public import GenericTypeI.Defs.Marking

/-!
# Section 11: decoupled closure of the fast-curvature chain on the repaired `s19` layer

This file formalizes the logical assembly of the two Section 11 main-chain results
`prop:weighted-fast-curvature` (manuscript lines 10804--10842) and
`cor:fast-center-balls` (lines 11360--11388) against the repaired statements of
`GenericTypeI.Statements.Section11` in snapshot `s19-7dbfce7`.

The repaired statement layer differs from the previous snapshot in three ways that this
file respects definitionally: the exponent of `PropWeightedFastCurvatureStatement` is
quantified *before* `m`, `Cc`, the chart family and the velocity; the corollary fixes the
universal rate `1/9216`; and the corollary takes the smooth density of the terminal kernel
as an explicit hypothesis (it is the conclusion of `lem:br-terminal-measures`).  The model
potential is quotient-dependent (`modelPotential q`), as required by the repaired
`Statements.Section10`.

The analytic content is isolated in explicit `def ... : Prop` hypotheses, never in
assumed constants, and each hypothesis is strictly smaller than the final theorem:

* `Sec11GaussianEstimateUniform` is the centered Gaussian `L^2` estimate of
  `J = ∇Ric` on `|x| <= c sqrt s` (lines 10915--11180: differentiated Ricci equation,
  model spectral gap, Gaussian energy estimate);
* `Sec11BarrierEstimateUniform` is the expanding-interval/maximum-principle estimate of
  lines 11200--11340; it takes the centered `L^2` bound and returns pointwise bounds for
  `J` and `∇J` on `|x| <= a' s^m`, not the final curvature bound;
* the curvature step is itself split into two smaller hypotheses:
  `Sec11ScalarODEBound` (scalar ODE `q' = q(q-1) + E` and the `ΔR` commutator,
  lines 11210--11220) and `Sec11RicciCommutatorBound` (the three-dimensional identity
  `2 max sec = R + O(e^{-β s})` from the Ricci commutator, lines 11180--11205);
  `sec11CurvatureFromGradientRicciUniform_of` proves the composition by the triangle
  inequality, so the old monolithic curvature bridge is no longer assumed.

`sec11PropWeightedFastCurvatureAt_of` composes the Gaussian, barrier and
scalar/Ricci layers at the explicit rate `β = d/8` and `propWeightedFastCurvature_of`
turns this into the repaired universal statement.  `corFastCenterBalls_of` proves the
repaired corollary from the Section 10 chart theorem `thm:survivor-fast-charts`, the three
analytic layers at `γ = 1/2` and `d = 1/1152`, the ball-inclusion bridge, the
scaling/time-derivative bridge and the three-dimensional curvature comparison.

All remaining bookkeeping steps are proved.  In particular the sup-to-pointwise transfer,
the construction and velocity-order reduction of the coherent chart from
`thm:survivor-fast-charts`, the ball/center logic, the sequential divergence argument and
the fixed-rate composition are complete Lean proofs.  The smooth-density lemma
`sec11HasSmoothDensity_of_terminalMeasures` is kept as the bridge from
`lem:br-terminal-measures`; the repaired corollary already receives density as a
hypothesis.

The manuscript's explicit numerical constants and spectral signs are checked by
`sec11BarrierRate`, `sec11BarrierBeta`, `sec11TranslatedBeta` and the spectrum lemmas:
the barrier route gives `d0 = min (1/5) (1/1152) = 1/1152` and `beta = d0/8 = 1/9216`;
the translated Gaussian route gives `(1/10)/2 = 1/20`.  Both are positive and the
smaller (`1/9216`) is the conservative universal rate used in Section 15.

Compatibility with `GenericTypeI.Defs.Marking`: the marking condition
`IntrinsicCurvatureBounds` uses `maxSectionalCurvatureAt`, the supremum over `g`-orthonormal
pairs, while `GenericTypeI.Statements.Section11.maxSectionalAtG` uses linearly independent
pairs.  In dimension three the two suprema agree by Gram--Schmidt (normalizing an
independent pair preserves the sectional curvature of its plane), and the corollary's
normalized quantities `(T-t)R`, `2(T-t) max sec`, `(T-t)^{3/2}|∇Ric|`, `(T-t)^2|∇²Ric|`
are exactly the four curvature terms of `IntrinsicCurvatureBounds`.  The formal equality of
the two suprema is recorded as a compatibility obligation in `the project notes`; the present file
uses the same `maxSectionalAtG` as the repaired statement layer.  The scalar counterpart
`sec11IntrinsicScalarBounds_of_rescaled_bound` keeps the unrescaled metric for `R` and the
rescaled metric for its gradient, matching `IntrinsicScalarBounds`.
-/
@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped Manifold ContDiff ENNReal Topology BigOperators

open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

namespace GenericTypeI

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
variable [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M]
variable {T : ℝ} {hT : 0 < T}
variable {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
variable {K : M → ℝ → M → ℝ → ℝ}

local instance sec11CloseMeasurableSpace : MeasurableSpace M := borel M
local instance sec11CloseBorelSpace : BorelSpace M := ⟨rfl⟩

/-! ## 1. Elementary order and tube lemmas -/

/-- A smaller axial tube is contained in a larger one. -/
theorem sec11Tube_mono {r R : ℝ} (h : r ≤ R) : tube r ⊆ tube R := by
  intro z hz
  exact le_trans hz h

/-- The tube of radius `B` is eventually contained in `tube (s ^ m)` for `m > 0`. -/
theorem sec11Eventually_tube_subset_rpow {B m : ℝ} (hm : 0 < m) :
    ∀ᶠ s in atTop, tube B ⊆ tube (s ^ m) := by
  have htend : Tendsto (fun s : ℝ => s ^ m) atTop atTop :=
    tendsto_rpow_atTop (by linarith : (0 : ℝ) < m)
  filter_upwards [htend.eventually (Filter.eventually_ge_atTop B)] with s hs
  exact sec11Tube_mono hs

/-- The tube of radius `4 * s ^ m` is eventually contained in `tube (s ^ (m + 1))`. -/
theorem sec11Eventually_four_mul_rpow_subset {m : ℝ} :
    ∀ᶠ s in atTop, tube (4 * s ^ m) ⊆ tube (s ^ (m + 1)) := by
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ), Filter.eventually_gt_atTop (0 : ℝ)]
    with s hs hs0
  apply sec11Tube_mono
  have hpow : 0 ≤ s ^ m := Real.rpow_nonneg hs0.le m
  calc
    4 * s ^ m ≤ s * s ^ m := by nlinarith
    _ = s ^ (m + 1) := by
      rw [Real.rpow_add hs0, Real.rpow_one]
      ring_nf

/-- `metricCkError` is monotone in the derivative order. -/
theorem sec11MetricCkError_mono_order
    {Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl} {k k' : ℕ} (h : k ≤ k')
    (K : Set Sec10Cyl) :
    metricCkError Q k K ≤ metricCkError Q k' K := by
  unfold metricCkError
  refine iSup_le ?_
  intro a
  refine iSup_le ?_
  intro ha
  refine iSup_le ?_
  intro x
  refine iSup_le ?_
  intro hx
  have ha' : a ∈ Finset.range (k' + 1) := by
    rw [Finset.mem_range] at ha ⊢
    omega
  exact le_iSup_of_le a (le_iSup_of_le ha' (le_iSup_of_le x (le_iSup_of_le hx le_rfl)))

/-- `velocityCkError` is monotone in the derivative order. -/
theorem sec11VelocityCkError_mono_order
    {Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl}
    {form : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
      (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 1}
    {k k' : ℕ} (h : k ≤ k') (K : Set Sec10Cyl) :
    velocityCkError Q form k K ≤ velocityCkError Q form k' K := by
  unfold velocityCkError
  refine iSup_le ?_
  intro a
  refine iSup_le ?_
  intro ha
  refine iSup_le ?_
  intro x
  refine iSup_le ?_
  intro hx
  have ha' : a ∈ Finset.range (k' + 1) := by
    rw [Finset.mem_range] at ha ⊢
    omega
  exact le_iSup_of_le a (le_iSup_of_le ha' (le_iSup_of_le x (le_iSup_of_le hx le_rfl)))

/-- `velocityCkError` is monotone in the axial tube. -/
theorem sec11VelocityCkError_mono_tube
    {Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl}
    {form : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
      (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 1}
    {k : ℕ} {K K' : Set Sec10Cyl} (hK : K ⊆ K') :
    velocityCkError Q form k K ≤ velocityCkError Q form k K' := by
  unfold velocityCkError
  refine iSup_le ?_
  intro a
  refine iSup_le ?_
  intro ha
  refine iSup_le ?_
  intro x
  refine iSup_le ?_
  intro hx
  exact le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le x (le_iSup_of_le (hK hx) le_rfl)))

/-- The curvature error is nonnegative. -/
theorem sec11CurvatureErrorAt_nonneg
    (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) (x : Sec10Cyl) :
    0 ≤ curvatureErrorAt Q x := by
  unfold curvatureErrorAt
  have h1 : 0 ≤ |metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl) Q x - 1| :=
    abs_nonneg _
  have h2 : 0 ≤ |2 * maxSectionalAt Q x - 1| := abs_nonneg _
  have h3 : 0 ≤ ricciGradNorm Q x := Real.sqrt_nonneg _
  have h4 : 0 ≤ ricciHessNorm Q x := Real.sqrt_nonneg _
  linarith

/-- A pointwise bound at a point of the tube follows from a bound on the supremum. -/
theorem sec11CurvatureErrorAt_le_of_sup_le
    (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) (K : Set Sec10Cyl) {B : ℝ}
    (hB : 0 ≤ B) (h : curvatureErrorSup Q K ≤ ENNReal.ofReal B) {y : Sec10Cyl}
    (hy : y ∈ K) :
    curvatureErrorAt Q y ≤ B := by
  have h1 : ENNReal.ofReal (curvatureErrorAt Q y) ≤ ENNReal.ofReal B := by
    calc
      ENNReal.ofReal (curvatureErrorAt Q y) ≤ curvatureErrorSup Q K := by
        unfold curvatureErrorSup
        exact le_iSup₂_of_le y hy le_rfl
      _ ≤ ENNReal.ofReal B := h
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp h1

/-- The scalar error is one summand of the curvature error. -/
theorem sec11ScalarErrorAt_le_curvatureErrorAt
    (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) (x : Sec10Cyl) :
    |metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl) Q x - 1| ≤
      curvatureErrorAt Q x := by
  unfold curvatureErrorAt
  have h2 : 0 ≤ |2 * maxSectionalAt Q x - 1| := abs_nonneg _
  have h3 : 0 ≤ ricciGradNorm Q x := Real.sqrt_nonneg _
  have h4 : 0 ≤ ricciHessNorm Q x := Real.sqrt_nonneg _
  linarith

/-- The sectional error is one summand of the curvature error. -/
theorem sec11SectionalErrorAt_le_curvatureErrorAt
    (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) (x : Sec10Cyl) :
    |2 * maxSectionalAt Q x - 1| ≤ curvatureErrorAt Q x := by
  unfold curvatureErrorAt
  have h1 : 0 ≤ |metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl) Q x - 1| :=
    abs_nonneg _
  have h3 : 0 ≤ ricciGradNorm Q x := Real.sqrt_nonneg _
  have h4 : 0 ≤ ricciHessNorm Q x := Real.sqrt_nonneg _
  linarith

/-- The `|∇Ric|` term is one summand of the curvature error. -/
theorem sec11RicciGradNorm_le_curvatureErrorAt
    (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) (x : Sec10Cyl) :
    ricciGradNorm Q x ≤ curvatureErrorAt Q x := by
  unfold curvatureErrorAt
  have h1 : 0 ≤ |metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl) Q x - 1| :=
    abs_nonneg _
  have h2 : 0 ≤ |2 * maxSectionalAt Q x - 1| := abs_nonneg _
  have h4 : 0 ≤ ricciHessNorm Q x := Real.sqrt_nonneg _
  linarith

/-- The `|∇²Ric|` term is one summand of the curvature error. -/
theorem sec11RicciHessNorm_le_curvatureErrorAt
    (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) (x : Sec10Cyl) :
    ricciHessNorm Q x ≤ curvatureErrorAt Q x := by
  unfold curvatureErrorAt
  have h1 : 0 ≤ |metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl) Q x - 1| :=
    abs_nonneg _
  have h2 : 0 ≤ |2 * maxSectionalAt Q x - 1| := abs_nonneg _
  have h3 : 0 ≤ ricciGradNorm Q x := Real.sqrt_nonneg _
  linarith

/-- The scalar error supremum is bounded by the curvature error supremum. -/
theorem sec11ScalarErrorSup_le_curvatureErrorSup
    (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) (K : Set Sec10Cyl) :
    scalarErrorSup Q K ≤ curvatureErrorSup Q K := by
  unfold scalarErrorSup curvatureErrorSup
  refine iSup_le ?_
  intro x
  refine iSup_le ?_
  intro hx
  exact le_iSup_of_le x (le_iSup_of_le hx
    (ENNReal.ofReal_le_ofReal (sec11ScalarErrorAt_le_curvatureErrorAt Q x)))

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] in
/-- **Pointwise compatibility with `IntrinsicCurvatureBounds`.**  The curvature part of the
marking condition (`Defs/Marking.lean:642`) is the sum of the sectional term and the two
curvature-jet terms, with `maxSectionalCurvatureAt` (orthonormal pairs) and DG's
`curvDerivNorm`.  A corollary-style bound uses `maxSectionalAtG` (independent pairs) and
`ricciGradNormG`/`ricciHessNormG`.  This lemma converts the latter into the former under
the two domination hypotheses; in dimension three they hold with a constant because `Rm`
is algebraically determined by `Ric`. -/
theorem sec11IntrinsicCurvature_pointwise
    (g : SmoothRiemannianMetric I3 M) (x : M) (τ B K : ℝ)
    (hτ : 0 ≤ τ) (hK : 0 ≤ K)
    (hMax : maxSectionalAtG g x = maxSectionalCurvatureAt g x)
    (h1 : CheegerGromovCompactness.curvDerivNorm (I := I3) (M := M) 1 g x ≤
      K * ricciGradNormG g x)
    (h2 : CheegerGromovCompactness.curvDerivNorm (I := I3) (M := M) 2 g x ≤
      K * ricciHessNormG g x)
    (h : |τ * metricScalarAt (I := I3) (M := M) g x - 1| +
        |2 * τ * maxSectionalAtG g x - 1| +
        τ ^ (3 / 2 : ℝ) * ricciGradNormG g x +
        τ ^ 2 * ricciHessNormG g x ≤ B) :
    |2 * τ * maxSectionalCurvatureAt g x - 1| +
        τ ^ (3 / 2 : ℝ) *
          CheegerGromovCompactness.curvDerivNorm (I := I3) (M := M) 1 g x +
        τ ^ 2 * CheegerGromovCompactness.curvDerivNorm (I := I3) (M := M) 2 g x ≤
      B + 2 * K * B := by
  have hR : |τ * metricScalarAt (I := I3) (M := M) g x - 1| ≤ B := by
    have h0 : 0 ≤ |2 * τ * maxSectionalAtG g x - 1| := abs_nonneg _
    have h3 : 0 ≤ τ ^ (3 / 2 : ℝ) * ricciGradNormG g x :=
      mul_nonneg (Real.rpow_nonneg hτ _) (Real.sqrt_nonneg _)
    have h4 : 0 ≤ τ ^ 2 * ricciHessNormG g x :=
      mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have hsec : |2 * τ * maxSectionalAtG g x - 1| ≤ B := by
    have h0 : 0 ≤ |τ * metricScalarAt (I := I3) (M := M) g x - 1| := abs_nonneg _
    have h3 : 0 ≤ τ ^ (3 / 2 : ℝ) * ricciGradNormG g x :=
      mul_nonneg (Real.rpow_nonneg hτ _) (Real.sqrt_nonneg _)
    have h4 : 0 ≤ τ ^ 2 * ricciHessNormG g x :=
      mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have hJ : τ ^ (3 / 2 : ℝ) * ricciGradNormG g x ≤ B := by
    have h0 : 0 ≤ |τ * metricScalarAt (I := I3) (M := M) g x - 1| := abs_nonneg _
    have h1 : 0 ≤ |2 * τ * maxSectionalAtG g x - 1| := abs_nonneg _
    have h4 : 0 ≤ τ ^ 2 * ricciHessNormG g x :=
      mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have hH : τ ^ 2 * ricciHessNormG g x ≤ B := by
    have h0 : 0 ≤ |τ * metricScalarAt (I := I3) (M := M) g x - 1| := abs_nonneg _
    have h1 : 0 ≤ |2 * τ * maxSectionalAtG g x - 1| := abs_nonneg _
    have h3 : 0 ≤ τ ^ (3 / 2 : ℝ) * ricciGradNormG g x :=
      mul_nonneg (Real.rpow_nonneg hτ _) (Real.sqrt_nonneg _)
    linarith
  have hJ' : τ ^ (3 / 2 : ℝ) *
      CheegerGromovCompactness.curvDerivNorm (I := I3) (M := M) 1 g x ≤ K * B := by
    calc
      τ ^ (3 / 2 : ℝ) * CheegerGromovCompactness.curvDerivNorm (I := I3) (M := M) 1 g x
          ≤ τ ^ (3 / 2 : ℝ) * (K * ricciGradNormG g x) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hτ _)
      _ = K * (τ ^ (3 / 2 : ℝ) * ricciGradNormG g x) := by ring
      _ ≤ K * B := mul_le_mul_of_nonneg_left hJ hK
  have hH' : τ ^ 2 *
      CheegerGromovCompactness.curvDerivNorm (I := I3) (M := M) 2 g x ≤ K * B := by
    calc
      τ ^ 2 * CheegerGromovCompactness.curvDerivNorm (I := I3) (M := M) 2 g x
          ≤ τ ^ 2 * (K * ricciHessNormG g x) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg τ)
      _ = K * (τ ^ 2 * ricciHessNormG g x) := by ring
      _ ≤ K * B := mul_le_mul_of_nonneg_left hH hK
  have hsecMark : |2 * τ * maxSectionalCurvatureAt g x - 1| =
      |2 * τ * maxSectionalAtG g x - 1| := by rw [hMax]
  rw [hsecMark]
  linarith

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] in
/-- **Pointwise compatibility with `IntrinsicScalarBounds`.**  A corollary-style scalar
bound, together with a domination of the rescaled scalar gradient by `|∇Ric|`, gives the
scalar part of the marking condition (`Defs/Marking.lean:626`).  The value `dR` is the
time derivative `∂_t R` at the point. -/
theorem sec11IntrinsicScalar_pointwise
    (gRes g : SmoothRiemannianMetric I3 M) (x : M) (τ B K dR : ℝ)
    (hτ : 0 ≤ τ) (hK : 0 ≤ K)
    (hgrad : Real.sqrt
        (gradNormSq gRes (fun y => τ * metricScalarAt (I := I3) (M := M) g y) x) ≤
      K * (τ ^ (3 / 2 : ℝ) * ricciGradNormG g x))
    (h : |τ * metricScalarAt (I := I3) (M := M) g x - 1| +
        τ ^ (3 / 2 : ℝ) * ricciGradNormG g x +
        |τ ^ 2 * dR - 1| ≤ B) :
    |τ * metricScalarAt (I := I3) (M := M) g x - 1| +
        Real.sqrt
          (gradNormSq gRes (fun y => τ * metricScalarAt (I := I3) (M := M) g y) x) +
        |τ ^ 2 * dR - 1| ≤
      B + K * B := by
  have hRT : |τ * metricScalarAt (I := I3) (M := M) g x - 1| +
      |τ ^ 2 * dR - 1| ≤ B := by
    have h1 : 0 ≤ τ ^ (3 / 2 : ℝ) * ricciGradNormG g x :=
      mul_nonneg (Real.rpow_nonneg hτ _) (Real.sqrt_nonneg _)
    linarith
  have hJ : τ ^ (3 / 2 : ℝ) * ricciGradNormG g x ≤ B := by
    have h0 : 0 ≤ |τ * metricScalarAt (I := I3) (M := M) g x - 1| := abs_nonneg _
    have h2 : 0 ≤ |τ ^ 2 * dR - 1| := abs_nonneg _
    linarith
  have hgrad' : Real.sqrt
      (gradNormSq gRes (fun y => τ * metricScalarAt (I := I3) (M := M) g y) x) ≤ K * B := by
    calc
      Real.sqrt (gradNormSq gRes (fun y => τ * metricScalarAt (I := I3) (M := M) g y) x)
          ≤ K * (τ ^ (3 / 2 : ℝ) * ricciGradNormG g x) := hgrad
      _ ≤ K * B := mul_le_mul_of_nonneg_left hJ hK
  linarith

/-- Flow-level form of the curvature compatibility: a corollary-shaped rescaled bound
implies `IntrinsicCurvatureBounds`, under the same two domination hypotheses. -/
theorem sec11IntrinsicCurvatureBounds_of_rescaled_bound
    (X : CylinderExponents)
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (J C Kdom : ℝ) (hKdom : 0 ≤ Kdom)
    (hMax : ∀ t : ℝ, ∀ x : M,
      maxSectionalAtG (S.base.metric t) x =
        maxSectionalCurvatureAt (S.base.metric t) x)
    (h1 : ∀ t : ℝ, ∀ x : M,
      CheegerGromovCompactness.curvDerivNorm (I := I3) (M := M) 1 (S.base.metric t) x ≤
        Kdom * ricciGradNormG (S.base.metric t) x)
    (h2 : ∀ t : ℝ, ∀ x : M,
      CheegerGromovCompactness.curvDerivNorm (I := I3) (M := M) 2 (S.base.metric t) x ≤
        Kdom * ricciHessNormG (S.base.metric t) x)
    (h : ∀ s : ℝ, J ≤ s → ∀ o : M, IsH3Center (S := S) (K := K) z (rescaledTime s) o →
      ∀ x ∈ rescaledBall (fun t => S.base.metric t) s o X.m,
        |Real.exp (-s) * metricScalarAt (I := I3) (M := M)
            (S.base.metric (rescaledTime s)) x - 1| +
          |2 * Real.exp (-s) * maxSectionalAtG (S.base.metric (rescaledTime s)) x - 1| +
          Real.exp (-(3 * s / 2)) * ricciGradNormG (S.base.metric (rescaledTime s)) x +
          Real.exp (-(2 * s)) * ricciHessNormG (S.base.metric (rescaledTime s)) x ≤
            C * Real.exp (-(X.beta * s))) :
    IntrinsicCurvatureBounds X S K z J ((1 + 2 * Kdom) * C) := by
  intro s hs o ho x hx
  have hb := h s hs o ho x hx
  have h3 : Real.exp (-(3 * s / 2)) = (Real.exp (-s)) ^ (3 / 2 : ℝ) := by
    rw [show -(3 * s / 2) = (-s) * (3 / 2 : ℝ) by ring, Real.exp_mul]
  have h4 : Real.exp (-(2 * s)) = (Real.exp (-s)) ^ 2 := by
    rw [show -(2 * s) = (-s) * (2 : ℝ) by ring, Real.exp_mul, Real.rpow_two]
  have hb' : |Real.exp (-s) * metricScalarAt (I := I3) (M := M)
        (S.base.metric (rescaledTime s)) x - 1| +
      |2 * Real.exp (-s) * maxSectionalAtG (S.base.metric (rescaledTime s)) x - 1| +
      (Real.exp (-s)) ^ (3 / 2 : ℝ) *
        ricciGradNormG (S.base.metric (rescaledTime s)) x +
      (Real.exp (-s)) ^ 2 * ricciHessNormG (S.base.metric (rescaledTime s)) x ≤
        C * Real.exp (-(X.beta * s)) := by
    simpa [h3, h4] using hb
  have hpoint := sec11IntrinsicCurvature_pointwise (S.base.metric (rescaledTime s)) x
    (Real.exp (-s)) (C * Real.exp (-(X.beta * s))) Kdom (Real.exp_nonneg _) hKdom
    (hMax (rescaledTime s) x) (h1 (rescaledTime s) x) (h2 (rescaledTime s) x) hb'
  calc
    |2 * Real.exp (-s) * maxSectionalCurvatureAt (S.base.metric (rescaledTime s)) x - 1| +
        Real.exp (-(3 * s / 2)) *
          CheegerGromovCompactness.curvDerivNorm (I := I3) (M := M) 1
            (S.base.metric (rescaledTime s)) x +
        Real.exp (-(2 * s)) *
          CheegerGromovCompactness.curvDerivNorm (I := I3) (M := M) 2
            (S.base.metric (rescaledTime s)) x
        = |2 * Real.exp (-s) * maxSectionalCurvatureAt (S.base.metric (rescaledTime s)) x - 1| +
            (Real.exp (-s)) ^ (3 / 2 : ℝ) *
              CheegerGromovCompactness.curvDerivNorm (I := I3) (M := M) 1
                (S.base.metric (rescaledTime s)) x +
            (Real.exp (-s)) ^ 2 *
              CheegerGromovCompactness.curvDerivNorm (I := I3) (M := M) 2
                (S.base.metric (rescaledTime s)) x := by rw [h3, h4]
    _ ≤ C * Real.exp (-(X.beta * s)) +
          2 * Kdom * (C * Real.exp (-(X.beta * s))) := hpoint
    _ = (1 + 2 * Kdom) * C * Real.exp (-(X.beta * s)) := by ring

/-- Flow-level form of the scalar compatibility: a corollary-shaped scalar bound plus a
domination of the rescaled scalar gradient by `|∇Ric|` implies `IntrinsicScalarBounds`.
This is the scalar counterpart of `sec11IntrinsicCurvatureBounds_of_rescaled_bound`; the
two metrics are kept separate because the marking condition measures the scalar `R` in
the unrescaled metric and its gradient in the rescaled metric. -/
theorem sec11IntrinsicScalarBounds_of_rescaled_bound
    (X : CylinderExponents)
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (J C Kdom : ℝ) (hKdom : 0 ≤ Kdom)
    (hgrad : ∀ s : ℝ, ∀ x : M,
      Real.sqrt (gradNormSq (rescaledMetric (fun t => S.base.metric t) s)
        (fun y => Real.exp (-s) * metricScalarAt (I := I3) (M := M)
          (S.base.metric (rescaledTime s)) y) x) ≤
        Kdom * (Real.exp (-(3 * s / 2)) *
          ricciGradNormG (S.base.metric (rescaledTime s)) x))
    (h : ∀ s : ℝ, J ≤ s → ∀ o : M, IsH3Center (S := S) (K := K) z (rescaledTime s) o →
      ∀ x ∈ rescaledBall (fun t => S.base.metric t) s o X.m,
        |Real.exp (-s) * metricScalarAt (I := I3) (M := M)
            (S.base.metric (rescaledTime s)) x - 1| +
          Real.exp (-(3 * s / 2)) * ricciGradNormG (S.base.metric (rescaledTime s)) x +
          |Real.exp (-2 * s) *
            deriv (fun u : ℝ => metricScalarAt (I := I3) (M := M) (S.base.metric u) x)
              (rescaledTime s) - 1| ≤
            C * Real.exp (-(X.beta * s))) :
    IntrinsicScalarBounds X S K z J ((1 + Kdom) * C) := by
  intro s hs o ho x hx
  have h3 : Real.exp (-(3 * s / 2)) = (Real.exp (-s)) ^ (3 / 2 : ℝ) := by
    rw [show -(3 * s / 2) = (-s) * (3 / 2 : ℝ) by ring, Real.exp_mul]
  have h4a : Real.exp (-(2 * s)) = (Real.exp (-s)) ^ 2 := by
    rw [show -(2 * s) = (-s) * (2 : ℝ) by ring, Real.exp_mul, Real.rpow_two]
  have h4 : Real.exp (-2 * s) = (Real.exp (-s)) ^ 2 := by
    rw [show -2 * s = -(2 * s) by ring, h4a]
  let dR : ℝ := deriv (fun u : ℝ => metricScalarAt (I := I3) (M := M) (S.base.metric u) x)
    (rescaledTime s)
  have hgrad' : Real.sqrt
      (gradNormSq (rescaledMetric (fun t => S.base.metric t) s)
        (fun y => Real.exp (-s) * metricScalarAt (I := I3) (M := M)
          (S.base.metric (rescaledTime s)) y) x) ≤
      Kdom * ((Real.exp (-s)) ^ (3 / 2 : ℝ) *
        ricciGradNormG (S.base.metric (rescaledTime s)) x) := by
    simpa [h3] using hgrad s x
  have hb := h s hs o ho x hx
  have hb' : |Real.exp (-s) * metricScalarAt (I := I3) (M := M)
        (S.base.metric (rescaledTime s)) x - 1| +
      (Real.exp (-s)) ^ (3 / 2 : ℝ) *
        ricciGradNormG (S.base.metric (rescaledTime s)) x +
      |(Real.exp (-s)) ^ 2 * dR - 1| ≤
        C * Real.exp (-(X.beta * s)) := by
    simpa [h3, h4a, dR] using hb
  have hpoint := sec11IntrinsicScalar_pointwise
    (rescaledMetric (fun t => S.base.metric t) s) (S.base.metric (rescaledTime s)) x
    (Real.exp (-s)) (C * Real.exp (-(X.beta * s))) Kdom dR
    (Real.exp_nonneg _) hKdom hgrad' hb'
  calc
    |Real.exp (-s) * metricScalarAt (I := I3) (M := M)
          (S.base.metric (rescaledTime s)) x - 1| +
        Real.sqrt (gradNormSq (rescaledMetric (fun t => S.base.metric t) s)
          (fun y => Real.exp (-s) * metricScalarAt (I := I3) (M := M)
            (S.base.metric (rescaledTime s)) y) x) +
        |Real.exp (-2 * s) *
          deriv (fun u : ℝ => metricScalarAt (I := I3) (M := M) (S.base.metric u) x)
            (rescaledTime s) - 1|
        = |Real.exp (-s) * metricScalarAt (I := I3) (M := M)
              (S.base.metric (rescaledTime s)) x - 1| +
            Real.sqrt (gradNormSq (rescaledMetric (fun t => S.base.metric t) s)
              (fun y => Real.exp (-s) * metricScalarAt (I := I3) (M := M)
                (S.base.metric (rescaledTime s)) y) x) +
            |(Real.exp (-s)) ^ 2 * dR - 1| := by rw [h4]
    _ ≤ C * Real.exp (-(X.beta * s)) +
          Kdom * (C * Real.exp (-(X.beta * s))) := hpoint
    _ = (1 + Kdom) * C * Real.exp (-(X.beta * s)) := by ring

/-- `(exp (-s)) ^ beta = exp (-(beta * s))`. -/
theorem sec11ExpNegRpow (β s : ℝ) :
    (Real.exp (-s)) ^ β = Real.exp (-(β * s)) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  ring_nf

/-! ## 2. Logarithmic-time filters -/

/-- If `t` tends to `T` from below, then `s = -log (T - t)` tends to `atTop`. -/
theorem sec11Tendsto_neg_log_sub_atTop {α : Type*} {l : Filter α} {t : α → ℝ} {T : ℝ}
    (h : Tendsto t l (𝓝 T)) (hlt : ∀ᶠ i in l, t i < T) :
    Tendsto (fun i => -Real.log (T - t i)) l atTop := by
  have hsub : Tendsto (fun i => T - t i) l (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun i => T - t i) l (𝓝 (T - T)) :=
        tendsto_const_nhds.sub h
      rw [sub_self] at h0
      exact h0
    · filter_upwards [hlt] with i hi
      exact sub_pos.mpr hi
  have hlog : Tendsto (fun i => Real.log (T - t i)) l atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hsub
  exact tendsto_neg_atBot_iff.mp (by simpa using hlog)

/-- Eventual statements in `s = -log (T - t)` transfer to `t` tending to `T` from below. -/
theorem sec11Eventually_nhdsLT_of_eventually_atTop_logTime
    {T : ℝ} {P : ℝ → Prop}
    (h : ∀ᶠ s in atTop, P (T - Real.exp (-s))) :
    ∀ᶠ t in 𝓝[<] T, P t := by
  have htend : Tendsto (fun t : ℝ => -Real.log (T - t)) (𝓝[<] T) atTop := by
    refine sec11Tendsto_neg_log_sub_atTop ?_ ?_
    · exact (tendsto_nhdsWithin_iff.mp tendsto_id).1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ht
  have hcomp : ∀ᶠ t in 𝓝[<] T, P (T - Real.exp (-(-Real.log (T - t)))) :=
    htend.eventually h
  filter_upwards [hcomp, self_mem_nhdsWithin] with t ht hlt
  convert ht using 2
  have hpos : 0 < T - t := sub_pos.mpr hlt
  rw [neg_neg, Real.exp_log hpos]
  ring_nf

/-! ## 3. The smooth-density input of Section 5 -/

/-- `lem:br-terminal-measures` supplies the smooth positive density of every terminal kernel.
This is the missing hypothesis of the statement layer's `cor:fast-center-balls`: `IsFastEndpoint`
does not include density, and `TerminalKernel` deliberately omits it. -/
theorem sec11HasSmoothDensity_of_terminalMeasures
    (hTM : LemBrTerminalMeasuresStatement (E := M3) (H := M3) (I := I3) (S := S) (K := K))
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (z : TerminalKernel (S := S) (K := K)) :
    HasSmoothDensity (S := S) (K := K) z := by
  obtain ⟨-, hconv, -⟩ := hTM (by simp [M3] : Module.finrank ℝ M3 = 3) h
  obtain ⟨x, t, _ht, _hlim, ρ, hρ, _hdens⟩ := hconv z
  intro s hs
  refine ⟨ρ s, hρ.1 s hs, hρ.2.1 s hs, ?_⟩
  rw [TerminalKernel.measureVal_of_mem z hs]
  exact hρ.2.2 s hs

/-! ## 4. Chart data, the Gaussian energy functional and the spectral checks -/

/-- A velocity field represented by a covariant one-form, as in the statement layer. -/
abbrev Sec11VelocityField :=
  ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
    (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 1

/-- The hypotheses of `prop:weighted-fast-curvature`, bundled. -/
structure Sec11WeightedFastCurvatureHyp
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (a m Cc : ℝ) (F : ℝ → Sec10CylChart M)
    (V : ℝ → (z : Sec10Cyl) → TangentSpace Sec10CylModel z)
    (Vf : Sec11VelocityField) : Prop where
  solution : IsSolutionOn (I := I3) S
  smooth : SmoothChartFamily F
  material : IsMaterialVelocity (fun v => (F v).toFun) V
  velocityForm : ∀ (s : ℝ) (y : Sec10Cyl) (w : TangentSpace Sec10CylModel y),
    Vf s y (fun _ => w) =
      (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s).inner y
        (V s y - modelVelocity y) w
  a_pos : 0 < a
  m_gt : 1 / 2 < m
  Cc_nonneg : 0 ≤ Cc
  errors : ∀ᶠ s in atTop,
    metricCkError
      (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) 5
      (tube (4 * a * s ^ m)) ≤ ENNReal.ofReal (Cc * s ^ (-(30 : ℝ))) ∧
    velocityCkError
      (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) (Vf s) 1
      (tube (4 * a * s ^ m)) ≤ ENNReal.ofReal (Cc * s ^ (-(30 : ℝ)))

/-- The squared `L^2` norm of `∇Ric` on an axial tube, in the Riemannian volume of `Q`.
This is the Gaussian `L^2` quantity of manuscript lines 11100--11180. -/
noncomputable def Sec11GradientRicciL2
    (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) (r : ℝ) : ℝ :=
  ∫ y in tube r, (ricciGradNorm Q y) ^ 2 ∂(modelGaussianMeasure : Measure Sec10Cyl)
theorem sec11SphericalSpectrumSigns :
    (∀ l : ℕ, 1 ≤ l → (1 / 2 : ℝ) - ((l : ℝ) * ((l : ℝ) + 1)) / 2 ≤ 0) ∧
      (∀ l : ℕ, -((l : ℝ) * ((l : ℝ) + 1)) / 2 ≤ 0) := by
  constructor
  · intro l hl
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    nlinarith
  · intro l
    have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    nlinarith

/-- The `(u,y)` trace block of the model endomorphism at paper lines 10903--10908,
written before the change to `z = y - u/2`.  Its action is `(u,y) ↦ (-u/2, -u/2 + y/2)`;
in the `(u,z)` coordinates the table entries are `-1/2` and `+1/2`.  These are arithmetic
checks of the displayed table, not a proof of the spectral theorem. -/
def sec11TraceBlockMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-1 / 2 : ℝ), 0], ![-1 / 2, 1 / 2]]

theorem sec11TraceBlockMatrix_apply (u y : ℝ) :
    sec11TraceBlockMatrix.mulVec ![u, y] =
      ![-(1 / 2) * u, -(1 / 2) * u + (1 / 2) * y] := by
  ext i
  fin_cases i <;> simp [sec11TraceBlockMatrix, Matrix.mulVec] <;> norm_num

theorem sec11TraceBlockMatrix_u (u y : ℝ) :
    (sec11TraceBlockMatrix.mulVec ![u, y]) 0 = -(1 / 2) * u := by
  rw [sec11TraceBlockMatrix_apply]
  norm_num

theorem sec11TraceBlockMatrix_z_action (u y : ℝ) :
    (sec11TraceBlockMatrix.mulVec ![u, y]) 1 -
        (sec11TraceBlockMatrix.mulVec ![u, y]) 0 / 2 =
      (1 / 2) * (y - u / 2) := by
  rw [sec11TraceBlockMatrix_apply]
  norm_num
  ring

theorem sec11TraceBlockMatrix_table (u y : ℝ) :
    (sec11TraceBlockMatrix.mulVec ![u, y]) 0 = -(1 / 2) * u ∧
      (sec11TraceBlockMatrix.mulVec ![u, y]) 1 -
          (sec11TraceBlockMatrix.mulVec ![u, y]) 0 / 2 =
        (1 / 2) * (y - u / 2) :=
  ⟨sec11TraceBlockMatrix_u u y, sec11TraceBlockMatrix_z_action u y⟩

theorem sec11TraceBlockMatrix_eigen_neg_half :
    (sec11TraceBlockMatrix - (-1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  simp [sec11TraceBlockMatrix, Matrix.det_fin_two]

theorem sec11TraceBlockMatrix_eigen_pos_half :
    (sec11TraceBlockMatrix - (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  simp [sec11TraceBlockMatrix, Matrix.det_fin_two]

/-- **The centered Gaussian `L^2` estimate** of `prop:weighted-fast-curvature`
(manuscript lines 10915--11180): the differentiated Ricci equation, the model spectral
gap on the round cylinder, and the Gaussian energy estimate give exponential decay of the
`L^2` norm of `J = ∇Ric` on a fixed central tube `|x| <= c sqrt s`.  This is an
intermediate estimate: it is not pointwise, it does not mention the scalar or sectional
curvature, and its tube is only `c sqrt s`.  The `C^5` chart hypothesis alone gives only
the polynomial bound `O(s^-30)`; the exponential `L^2` bound is the nontrivial content.
This definition is a target-level analytic hypothesis, not a proved lemma and not a
separate named manuscript result. -/
theorem sec11BarrierRate : min (1 / 5 : ℝ) (1 / 1152) = 1 / 1152 := by
  norm_num

/-- The conservative universal rate `beta = d0 / 8 = 1/9216`. -/
theorem sec11BarrierBeta : (1 / 1152 : ℝ) / 8 = 1 / 9216 := by
  norm_num

/-- The translated-Gaussian route gives `(1/10)/2 = 1/20`; it is the larger of the
two positive rates, so `1/9216` is the conservative choice. -/
theorem sec11TranslatedBeta : (1 / 10 : ℝ) / 2 = 1 / 20 := by
  norm_num

/-- `1/9216` is positive. -/
theorem sec11BarrierBeta_pos : (0 : ℝ) < 1 / 9216 := by
  norm_num

/-- `1/9216 < 1/20`, so the two explicit rates are not contradictory. -/
theorem sec11BarrierBeta_lt_translated : (1 / 9216 : ℝ) < 1 / 20 := by
  norm_num

/-- The barrier constants of paper line 11413 give
`d0 = min{2ν, (1-η)^2 c_*^2/(16κ)} = min{1/5, 1/1152} = 1/1152` for
`ν = 1/10`, `η = 5/6`, `c_* = 1`, `κ = 2`.  This is an arithmetic derivation
of `d0`, not merely the identity `min (1/5) (1/1152) = 1/1152`. -/
theorem sec11BarrierD0FromConstants :
    min (2 * (1 / 10 : ℝ)) ((1 - 5 / 6) ^ 2 * 1 ^ 2 / (16 * 2)) = 1 / 1152 := by
  norm_num

/-- Consequently `β = d0/8 = 1/9216` for the same constants. -/
theorem sec11BarrierBetaFromConstants :
    min (2 * (1 / 10 : ℝ)) ((1 - 5 / 6) ^ 2 * 1 ^ 2 / (16 * 2)) / 8 = 1 / 9216 := by
  norm_num

/-- Presentation gap N1 of the barrier proof: the optional pointwise-barrier comparison
uses `r = (1/2) c sqrt s`, while the displayed central estimate
`eq:fast-central-curvature` at time `s0 = s - L` is stated only on
`(1/2) c sqrt (s0)`.  For `L > 0` the barrier radius is strictly larger.  This is a
presentation inconsistency, not a failure of the proposition: the translated-Gaussian
argument supplies the needed stronger bound. -/
theorem sec11BarrierRadius_exceeds_central (c s L : ℝ) (hc : 0 < c) (hL : 0 < L)
    (hs : L < s) :
    (c / 2 * Real.sqrt (s - L)) ^ 2 < (c / 2 * Real.sqrt s) ^ 2 := by
  have hs0 : 0 < s - L := by linarith
  have hsqrt : Real.sqrt (s - L) < Real.sqrt s :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hcpos : 0 < c / 2 := by positivity
  have hlt : c / 2 * Real.sqrt (s - L) < c / 2 * Real.sqrt s :=
    mul_lt_mul_of_pos_left hsqrt hcpos
  have hnonneg : 0 ≤ c / 2 * Real.sqrt (s - L) := by positivity
  nlinarith

/-- Spherical scalar rough-Laplacian eigenvalues `-l(l+1)/2` are nonpositive. -/
theorem sec11SphericalScalarRough_nonpos (l : ℕ) :
    -((l : ℝ) * ((l : ℝ) + 1)) / 2 ≤ 0 := by
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  nlinarith

/-- Spherical one-form rough-Laplacian eigenvalues `1/2 - l(l+1)/2` are nonpositive
for `l >= 1`. -/
theorem sec11SphericalOneFormRough_nonpos (l : ℕ) (hl : 1 ≤ l) :
    (1 / 2 : ℝ) - ((l : ℝ) * ((l : ℝ) + 1)) / 2 ≤ 0 := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  nlinarith

/-- After adding the exceptional `+1/2` of `B`, the negative spherical one-form
eigenvalues are at most `-1/2` (the `l = 1` mode is zero and belongs to `H_+`). -/
theorem sec11SphericalOneFormTotal_le (l : ℕ) (hl : 2 ≤ l) :
    (1 : ℝ) - ((l : ℝ) * ((l : ℝ) + 1)) / 2 ≤ -1 / 2 := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  nlinarith

/-- Axial eigenvalues `-n/2` are at most `-1/2` for `n >= 1`. -/
theorem sec11AxialEigenvalue_le (n : ℕ) (hn : 1 ≤ n) :
    -((n : ℝ) / 2) ≤ -1 / 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith



/-! ## 4. The four analytic layers of `prop:weighted-fast-curvature`

The proposition is proved in the manuscript in three paragraphs, and the four definitions
below isolate those paragraphs plus the two halves of the curvature step.  The rate of the
barrier/curvature layers is a *schedule* `δ : ℝ → ℝ` of the observation radius `a'`:
the manuscript's `d_0` depends on the fraction `a'/(4a)` and may tend to zero as
`a' → 4a`, so it cannot be a single positive constant.  Fixing a schedule before the
chart data is exactly the repaired statement's quantifier order (`∀ a', ∃ β, ∀ m Cc F V
Vf`). -/

/-- **Centered Gaussian energy estimate** (manuscript lines 10915--11180), with the rate
fixed before the chart data.  For every chart family satisfying the `C^5` closeness of
`prop:weighted-fast-curvature`, the squared Gaussian `L^2` norm of `J = ∇Ric` on a fixed
central tube `|x| <= sqrt s` is `O(e^{-2 γ s})`.  The constant `C` may depend on the
chart data and on the hypothesis onset, but `γ` does not.  This is an intermediate
estimate: it is not pointwise, it does not mention the scalar or sectional curvature, and
its tube is only `sqrt s`.  The paper states the estimate on `|x| <= c sqrt s` for every
fixed `c > 0`; the value `c = 1` is the one used by the corollary (`c_* = 1` for
`γ = 1/2`). -/
def Sec11GaussianEstimateUniform
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (a γ : ℝ) : Prop :=
  ∀ (m Cc : ℝ) (F : ℝ → Sec10CylChart M)
    (V : ℝ → (z : Sec10Cyl) → TangentSpace Sec10CylModel z)
    (Vf : Sec11VelocityField),
    Sec11WeightedFastCurvatureHyp S a m Cc F V Vf →
      0 < γ →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ᶠ s in atTop,
            Sec11GradientRicciL2
              (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s)
              (Real.sqrt s) ≤ C * Real.exp (-(2 * γ) * s)

/-- **Expanding-tube maximum principle** (manuscript lines 11200--11340), stated for
`J = ∇Ric` rather than for the final curvature.  For every observation radius `a' < 4a`
it takes the centered `L^2` estimate of `J` and returns pointwise exponential bounds for
`J` and `∇J` on `|x| <= a' s^m`, with rate `δ a'` from the schedule.  The
maximum-principle argument uses the subsolution inequality
`(∂_s + (x/2)∂_x - A^{ij}∇_i∇_j)|J|^2 <= C|J|^2`, the translated Gaussian initial bound
and the explicit barriers `b_±` of the proof; the scalar and sectional curvatures are
*not* concluded here. -/
def Sec11BarrierEstimateUniform
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (a γ : ℝ) (δ : ℝ → ℝ) : Prop :=
  ∀ a' : ℝ, 0 < a' → a' < 4 * a → 0 < δ a' →
    ∀ (m Cc : ℝ) (F : ℝ → Sec10CylChart M)
      (V : ℝ → (z : Sec10Cyl) → TangentSpace Sec10CylModel z)
      (Vf : Sec11VelocityField),
      Sec11WeightedFastCurvatureHyp S a m Cc F V Vf →
        0 < γ →
          ∀ C : ℝ, 0 ≤ C →
            (∀ᶠ s in atTop,
              Sec11GradientRicciL2
                (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s)
                (Real.sqrt s) ≤ C * Real.exp (-(2 * γ) * s)) →
            ∃ C' : ℝ, 0 ≤ C' ∧
              ∀ᶠ s in atTop, ∀ y ∈ tube (a' * s ^ m),
                ricciGradNorm
                  (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) y ≤
                  C' * Real.exp (-(δ a') * s) ∧
                ricciHessNorm
                  (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) y ≤
                  C' * Real.exp (-(δ a') * s)

/-- **Scalar-ODE layer** (manuscript lines 11210--11220 and the proof of
`prop:weighted-fast-curvature`): for each observation radius `a'`, pointwise exponential
bounds for `J = ∇Ric` and `∇J` at rate `δ a'` imply the exponential decay of the
normalized scalar curvature error `|R(Q_s) - 1|` at the smaller rate `δ a' / 8`.  The
proof integrates the normalized scalar equation `q' = q(q-1) + E` from infinity, using
`|E| <= C e^{-δ a' s}` from the `J` bounds and the commutator estimate for `ΔR`; this is
strictly weaker than the full curvature conclusion, which also contains the sectional and
Ricci-jet terms. -/
def Sec11ScalarODEBound
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (a : ℝ) (δ : ℝ → ℝ) : Prop :=
  ∀ a' : ℝ, 0 < a' → a' < 4 * a → 0 < δ a' →
    ∀ (m Cc : ℝ) (F : ℝ → Sec10CylChart M)
      (V : ℝ → (z : Sec10Cyl) → TangentSpace Sec10CylModel z)
      (Vf : Sec11VelocityField),
      Sec11WeightedFastCurvatureHyp S a m Cc F V Vf →
        ∀ C : ℝ, 0 ≤ C →
          (∀ᶠ s in atTop, ∀ y ∈ tube (a' * s ^ m),
            ricciGradNorm
              (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) y ≤
              C * Real.exp (-(δ a') * s) ∧
            ricciHessNorm
              (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) y ≤
              C * Real.exp (-(δ a') * s)) →
          ∃ C' : ℝ, 0 ≤ C' ∧
            ∀ᶠ s in atTop, ∀ y ∈ tube (a' * s ^ m),
              |metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl)
                (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) y - 1| ≤
                C' * Real.exp (-((δ a') / 8) * s)

/-- **Ricci-commutator layer** (manuscript lines 11180--11205 and the proof of
`prop:weighted-fast-curvature`): for each `a'`, pointwise exponential bounds for
`J = ∇Ric` and `∇J` at rate `δ a'` imply `2 max sec(Q_s) = R(Q_s) + O(e^{-(δ a'/8) s})`.
The proof uses the three-dimensional identity `2|Ric|^2 = R^2 + O(e^{-(δ a'/8) s})`, the
commutator `[(∇)^2, Ric] = Rm * Ric`, and the algebraic determination of the curvature
operator by `Ric` in dimension three.  It does not use or conclude any bound on `R - 1`;
the scalar error is supplied separately by `Sec11ScalarODEBound`. -/
def Sec11RicciCommutatorBound
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (a : ℝ) (δ : ℝ → ℝ) : Prop :=
  ∀ a' : ℝ, 0 < a' → a' < 4 * a → 0 < δ a' →
    ∀ (m Cc : ℝ) (F : ℝ → Sec10CylChart M)
      (V : ℝ → (z : Sec10Cyl) → TangentSpace Sec10CylModel z)
      (Vf : Sec11VelocityField),
      Sec11WeightedFastCurvatureHyp S a m Cc F V Vf →
        ∀ C : ℝ, 0 ≤ C →
          (∀ᶠ s in atTop, ∀ y ∈ tube (a' * s ^ m),
            ricciGradNorm
              (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) y ≤
              C * Real.exp (-(δ a') * s) ∧
            ricciHessNorm
              (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) y ≤
              C * Real.exp (-(δ a') * s)) →
          ∃ C' : ℝ, 0 ≤ C' ∧
            ∀ᶠ s in atTop, ∀ y ∈ tube (a' * s ^ m),
              |2 * maxSectionalAt
                  (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) y -
                metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl)
                  (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) y| ≤
                C' * Real.exp (-((δ a') / 8) * s)

/-- **From `J = ∇Ric` to curvature** (manuscript lines 11180--11355), with the rate
schedule `δ` fixed before the chart data.  For each `a'`, pointwise exponential bounds for
`J` and `∇J` at rate `δ a'` imply the full `curvatureErrorAt` bound at rate `δ a' / 8`.
This predicate is proved from the scalar-ODE and Ricci-commutator layers by
`sec11CurvatureFromGradientRicciUniform_of`; it is not assumed. -/
def Sec11CurvatureFromGradientRicciUniform
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (a : ℝ) (δ : ℝ → ℝ) : Prop :=
  ∀ a' : ℝ, 0 < a' → a' < 4 * a → 0 < δ a' →
    ∀ (m Cc : ℝ) (F : ℝ → Sec10CylChart M)
      (V : ℝ → (z : Sec10Cyl) → TangentSpace Sec10CylModel z)
      (Vf : Sec11VelocityField),
      Sec11WeightedFastCurvatureHyp S a m Cc F V Vf →
        ∀ C : ℝ, 0 ≤ C →
          (∀ᶠ s in atTop, ∀ y ∈ tube (a' * s ^ m),
            ricciGradNorm
              (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) y ≤
              C * Real.exp (-(δ a') * s) ∧
            ricciHessNorm
              (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) y ≤
              C * Real.exp (-(δ a') * s)) →
          ∃ C' : ℝ, 0 ≤ C' ∧
            ∀ᶠ s in atTop, ∀ y ∈ tube (a' * s ^ m),
              curvatureErrorAt
                (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) y ≤
                C' * Real.exp (-((δ a') / 8) * s)

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] in
/-- The scalar-ODE and Ricci-commutator layers compose to the curvature-from-`J` layer.
This is the elementary triangle-inequality step: the scalar error controls `|R-1|`, the
commutator controls `|2 max sec - R|`, and the `J` bounds control the two Ricci jets.  The
rate of the jet terms is `δ a'`, stronger than `δ a' / 8`. -/
theorem sec11CurvatureFromGradientRicciUniform_of
    {a : ℝ} {δ : ℝ → ℝ}
    (hScalar : Sec11ScalarODEBound S a δ)
    (hRicci : Sec11RicciCommutatorBound S a δ) :
    Sec11CurvatureFromGradientRicciUniform S a δ := by
  intro a' ha' ha'four hδ m Cc F V Vf h C hC hJ
  have hβpos : 0 < δ a' / 8 := by positivity
  have hβd : δ a' / 8 ≤ δ a' := by nlinarith
  obtain ⟨C₁, hC₁, hR⟩ :=
    hScalar a' ha' ha'four hδ m Cc F V Vf h C hC hJ
  obtain ⟨C₂, hC₂, hsec⟩ :=
    hRicci a' ha' ha'four hδ m Cc F V Vf h C hC hJ
  refine ⟨2 * C₁ + C₂ + 2 * C, by positivity, ?_⟩
  filter_upwards [hR, hsec, hJ, Filter.eventually_ge_atTop (0 : ℝ)] with s hRs hsecs hJs hs
  intro y hy
  let Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl :=
    scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s
  have hR1 : |metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl) Q y - 1| ≤
      C₁ * Real.exp (-((δ a') / 8) * s) := hRs y hy
  have hsec1 : |2 * maxSectionalAt Q y -
        metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl) Q y| ≤
      C₂ * Real.exp (-((δ a') / 8) * s) := hsecs y hy
  have hJ1 : ricciGradNorm Q y ≤ C * Real.exp (-(δ a') * s) := (hJs y hy).1
  have hJ2 : ricciHessNorm Q y ≤ C * Real.exp (-(δ a') * s) := (hJs y hy).2
  have hexp : Real.exp (-(δ a') * s) ≤ Real.exp (-((δ a') / 8) * s) := by
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hJ1' : ricciGradNorm Q y ≤ C * Real.exp (-((δ a') / 8) * s) :=
    le_trans hJ1 (mul_le_mul_of_nonneg_left hexp hC)
  have hJ2' : ricciHessNorm Q y ≤ C * Real.exp (-((δ a') / 8) * s) :=
    le_trans hJ2 (mul_le_mul_of_nonneg_left hexp hC)
  have htri : |2 * maxSectionalAt Q y - 1| ≤
      |2 * maxSectionalAt Q y - metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl) Q y| +
        |metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl) Q y - 1| := by
    calc
      |2 * maxSectionalAt Q y - 1| =
          |(2 * maxSectionalAt Q y - metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl) Q y) +
            (metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl) Q y - 1)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  unfold curvatureErrorAt
  have htarget : |metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl) Q y - 1| +
      |2 * maxSectionalAt Q y - 1| + ricciGradNorm Q y + ricciHessNorm Q y ≤
      (2 * C₁ + C₂ + 2 * C) * Real.exp (-((δ a') / 8) * s) := by
    nlinarith [abs_nonneg (2 * maxSectionalAt Q y -
      metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl) Q y),
      abs_nonneg (metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl) Q y - 1)]
  simpa [Q] using htarget

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] in
/-- A Gaussian estimate at rate `γ` gives one at every smaller positive rate. -/
theorem sec11GaussianEstimateUniform_mono
    {a γ γ' : ℝ} (hγγ' : γ' ≤ γ)
    (h : Sec11GaussianEstimateUniform S a γ) :
    Sec11GaussianEstimateUniform S a γ' := by
  intro m Cc F V Vf hyp hγ'
  obtain ⟨C, hC, hbound⟩ :=
    h m Cc F V Vf hyp (lt_of_lt_of_le hγ' hγγ')
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, Filter.eventually_ge_atTop (0 : ℝ)] with s hs hs0
  refine le_trans hs (mul_le_mul_of_nonneg_left ?_ hC)
  exact Real.exp_le_exp.mpr (by nlinarith)

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] in
/-- A barrier estimate at schedule `δ` gives one at every pointwise smaller positive
schedule `δ'`. -/
theorem sec11BarrierEstimateUniform_mono
    {a γ : ℝ} {δ δ' : ℝ → ℝ}
    (hpos : ∀ a' : ℝ, 0 < a' → a' < 4 * a → 0 < δ' a')
    (hle : ∀ a' : ℝ, δ' a' ≤ δ a')
    (h : Sec11BarrierEstimateUniform S a γ δ) :
    Sec11BarrierEstimateUniform S a γ δ' := by
  intro a' ha' ha'four hδ'
  have hδ : 0 < δ a' := lt_of_lt_of_le (hpos a' ha' ha'four) (hle a')
  intro m Cc F V Vf hyp hγ C hC hL2
  obtain ⟨C', hC', hJ⟩ :=
    h a' ha' ha'four hδ m Cc F V Vf hyp hγ C hC hL2
  refine ⟨C', hC', ?_⟩
  filter_upwards [hJ, Filter.eventually_ge_atTop (0 : ℝ)] with s hs hs0 y hy
  have hexp : Real.exp (-(δ a') * s) ≤ Real.exp (-(δ' a') * s) :=
    Real.exp_le_exp.mpr (by
      have hdiff : 0 ≤ (δ a' - δ' a') * s :=
        mul_nonneg (sub_nonneg.mpr (hle a')) hs0
      nlinarith)
  exact ⟨le_trans (hs y hy).1 (mul_le_mul_of_nonneg_left hexp hC'),
    le_trans (hs y hy).2 (mul_le_mul_of_nonneg_left hexp hC')⟩

/-- The fixed-schedule form of `prop:weighted-fast-curvature`: for every `a'` the rate is
`δ a' / 8`, chosen before `m`, `Cc`, the chart family and the velocity. -/
abbrev Sec11PropWeightedFastCurvatureAt
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (a : ℝ) (δ : ℝ → ℝ) : Prop :=
  ∀ a' : ℝ, 0 < a' → a' < 4 * a → 0 < δ a' →
    ∀ (m Cc : ℝ) (F : ℝ → Sec10CylChart M)
      (V : ℝ → (z : Sec10Cyl) → TangentSpace Sec10CylModel z)
      (Vf : Sec11VelocityField),
      Sec11WeightedFastCurvatureHyp S a m Cc F V Vf →
        ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ s in atTop,
          curvatureErrorSup
            (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s)
            (tube (a' * s ^ m)) ≤
            ENNReal.ofReal (C' * Real.exp (-((δ a') / 8) * s))

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] in
/-- The four analytic layers compose to the fixed-schedule form of
`prop:weighted-fast-curvature`.  No step assumes the final pointwise curvature bound. -/
theorem sec11PropWeightedFastCurvatureAt_of
    {a γ : ℝ} {δ : ℝ → ℝ} (hγ : 0 < γ)
    (hGaussian : Sec11GaussianEstimateUniform S a γ)
    (hBarrier : Sec11BarrierEstimateUniform S a γ δ)
    (hScalar : Sec11ScalarODEBound S a δ)
    (hRicci : Sec11RicciCommutatorBound S a δ) :
    Sec11PropWeightedFastCurvatureAt S a δ := by
  have hCurvature : Sec11CurvatureFromGradientRicciUniform S a δ :=
    sec11CurvatureFromGradientRicciUniform_of hScalar hRicci
  intro a' ha' ha'four hδ m Cc F V Vf h
  obtain ⟨C₀, hC₀, hL2⟩ := hGaussian m Cc F V Vf h hγ
  obtain ⟨C₁, hC₁, hJ⟩ :=
    hBarrier a' ha' ha'four hδ m Cc F V Vf h hγ C₀ hC₀ hL2
  obtain ⟨C₂, hC₂, hcurv⟩ :=
    hCurvature a' ha' ha'four hδ m Cc F V Vf h C₁ hC₁ hJ
  refine ⟨C₂, hC₂, ?_⟩
  filter_upwards [hcurv] with s hs
  unfold curvatureErrorSup
  refine iSup_le ?_
  intro y
  refine iSup_le ?_
  intro hy
  exact ENNReal.ofReal_le_ofReal (hs y hy)

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] in
/-- **Decoupled closure of `prop:weighted-fast-curvature`** in the repaired `s19` form:
for each `a'` the existential rate is `δ a' / 8`, so it is chosen before `m`, `Cc`, the
chart family and the velocity. -/
theorem propWeightedFastCurvature_of
    {a : ℝ} {δ : ℝ → ℝ}
    (hδ : ∀ a' : ℝ, 0 < a' → a' < 4 * a → 0 < δ a')
    (h : Sec11PropWeightedFastCurvatureAt S a δ) :
    PropWeightedFastCurvatureStatement (S := S) a := by
  intro a' ha' ha'four
  refine ⟨δ a' / 8, ?_, ?_⟩
  · have := hδ a' ha' ha'four
    positivity
  · intro m Cc F V Vf hSol hSmooth hMaterial hVelocityForm ha hm hCc hErrors
    exact h a' ha' ha'four (hδ a' ha' ha'four) m Cc F V Vf
      ⟨hSol, hSmooth, hMaterial, hVelocityForm, ha, hm, hCc, hErrors⟩

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] in
/-- **Direct closure of `prop:weighted-fast-curvature` from the four analytic layers.**
This is the form a reviewer can replay without going through the intermediate
`Sec11PropWeightedFastCurvatureAt` abbreviation: the four estimates and a positive rate
schedule are the only hypotheses, and the conclusion is the repaired universal statement. -/
theorem propWeightedFastCurvature_of_layers
    {a γ : ℝ} {δ : ℝ → ℝ} (hγ : 0 < γ)
    (hδ : ∀ a' : ℝ, 0 < a' → a' < 4 * a → 0 < δ a')
    (hGaussian : Sec11GaussianEstimateUniform S a γ)
    (hBarrier : Sec11BarrierEstimateUniform S a γ δ)
    (hScalar : Sec11ScalarODEBound S a δ)
    (hRicci : Sec11RicciCommutatorBound S a δ) :
    PropWeightedFastCurvatureStatement (S := S) a :=
  propWeightedFastCurvature_of hδ
    (sec11PropWeightedFastCurvatureAt_of hγ hGaussian hBarrier hScalar hRicci)


/-! ## 6. Bridges for `cor:fast-center-balls` and its closure -/

/-- **Ball inclusion / first exit** (manuscript lines 11390--11405).  A point at
`g(t)`-distance at most `sqrt tau * s ^ m` from an `H_3`-center has a chart preimage in
the tube `|x| <= 2 s ^ m'` when `m' > max (m, 1/2)`.  This is the geometric step that
uses the `(1+o(1))`-Lipschitzness of the axial coordinate and first exit from the
embedded subcylinder. -/
def Sec11BallTubeBridge
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (m m' : ℝ) (F : ℝ → Sec10CylChart M) : Prop :=
  CentralSectionBounded (S := S) (K := K) z F →
  (∀ᶠ s in atTop,
    metricCkError
      (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) 0
      (tube (4 * s ^ m')) ≤ ENNReal.ofReal (1 / 2)) →
  ∀ᶠ s in atTop, ∀ (o p : M),
    Sec10IsH3CenterAt (S := S) (K := K) z (T - Real.exp (-s)) o →
    riemannianEDistOf (I := I3) (S.base.metric (T - Real.exp (-s))) o p ≤
      ENNReal.ofReal (Real.sqrt (Real.exp (-s)) * s ^ m) →
    ∃ y : Sec10Cyl, (F s).toFun y = p ∧ |y.2| ≤ 2 * s ^ m'

/-- **The manuscript's scalar scaling estimate** (lines 11405--11420), taken as an
explicit input.  It says that a bound `curvatureErrorAt Q y <= B` on the rescaled pullback
implies the five `g(t)`-quantities of the corollary at `p = F_s(y)`, including
`|tau^2 d_t R - 1| <= K B`, with `K` independent of `m` and `B`.  The fifth term is part of
this assumed estimate; it is not derived here from a scalar-ODE hypothesis. -/
def Sec11ScalarScalingEstimate
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (F : ℝ → Sec10CylChart M) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ s in atTop, ∀ (y : Sec10Cyl) (B : ℝ), 0 < B →
    curvatureErrorAt
      (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) y ≤ B →
    |(T - (T - Real.exp (-s))) *
          S.scalar (T - Real.exp (-s)) ((F s).toFun y) - 1| +
      |2 * (T - (T - Real.exp (-s))) *
          maxSectionalAtG (S.base.metric (T - Real.exp (-s))) ((F s).toFun y) - 1| +
      (T - (T - Real.exp (-s))) ^ (3 / 2 : ℝ) *
          ricciGradNormG (S.base.metric (T - Real.exp (-s))) ((F s).toFun y) +
      (T - (T - Real.exp (-s))) ^ 2 *
          ricciHessNormG (S.base.metric (T - Real.exp (-s))) ((F s).toFun y) +
      |(T - (T - Real.exp (-s))) ^ 2 *
          deriv (fun u => S.scalar u ((F s).toFun y)) (T - Real.exp (-s)) - 1| ≤
      K * B

/-- **Three-dimensional curvature comparison** used for the second conclusion:
`tau |Rm|` is controlled by `|tau R - 1|`, `|2 tau max sec - 1|` and the constant one.
In dimension three `Rm` is algebraically determined by `Ric` and `R`, and `Ric` is
controlled by `R` and the sectional curvatures.  This is an assumed manuscript/external
input, not proved in this packet. -/
def Sec11RmBoundBridge
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (z : TerminalKernel (S := S) (K := K)) : Prop :=
  IsFastEndpoint (S := S) (K := K) z →
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[<] T, ∀ p : M,
    (T - t) * rmNormAt (S.base.metric t) p ≤
      K * (|(T - t) * S.scalar t p - 1| +
        |2 * (T - t) * maxSectionalAtG (S.base.metric t) p - 1| + 1)

/-- `cor:fast-center-balls` with a prescribed positive rate `β`.  This is the form needed
for a cross-flow statement (fix `β` before `S,K,z`) and for Section 15's countable marking.
-/
def CorFastCenterBallsBetaStatement
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K)) (β : ℝ) : Prop :=
  IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    IsSolutionOn (I := I3) S →
    HasSmoothDensity (S := S) (K := K) z →
    IsFastEndpoint (S := S) (K := K) z →
    0 < β →
    ∀ m : ℝ, 0 < m →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[<] T,
        (∀ (o : M), Sec10IsH3CenterAt (S := S) (K := K) z t o →
          ∀ p : M,
            riemannianEDistOf (I := I3) (S.base.metric t) o p ≤
              ENNReal.ofReal (Real.sqrt (T - t) * (-Real.log (T - t)) ^ m) →
              |(T - t) * S.scalar t p - 1| +
                |2 * (T - t) * maxSectionalAtG (S.base.metric t) p - 1| +
                (T - t) ^ (3 / 2 : ℝ) * ricciGradNormG (S.base.metric t) p +
                (T - t) ^ 2 * ricciHessNormG (S.base.metric t) p +
                |(T - t) ^ 2 * deriv (fun u => S.scalar u p) t - 1| ≤
                  C * (T - t) ^ β) ∧
        (∀ (p : ℕ → M) (tseq : ℕ → ℝ), (∀ i, tseq i < T) →
          Tendsto tseq atTop (𝓝 T) →
          Tendsto (fun i => (T - tseq i) * rmNormAt (S.base.metric (tseq i)) (p i))
            atTop atTop →
          ∀ (o : ℝ → M), (∀ i, Sec10IsH3CenterAt (S := S) (K := K) z (tseq i) (o i)) →
            Tendsto (fun i =>
                (riemannianEDistOf (I := I3) (S.base.metric (tseq i)) (p i) (o i)).toReal /
                  (Real.sqrt (T - tseq i) * (-Real.log (T - tseq i)) ^ m)) atTop atTop)

/-- The corrected cross-flow form: the rate `1/9216` is fixed before the flow, kernel and
endpoint.  This is the form Section 15's countable marking needs.  It is not proved in this
packet; only the per-flow fixed-rate theorem `corFastCenterBalls_beta_of` is proved. -/
def CorFastCenterBallsUniformStatement : Prop :=
  ∀ {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K)),
    CorFastCenterBallsBetaStatement (S := S) (K := K) z (1 / 9216)

/-- All-flow versions of the corollary inputs.  This is the explicit hypothesis needed
for a cross-flow uniform theorem; each field is the same input as in
`corFastCenterBalls_beta_of`, quantified over every flow/kernel/endpoint. -/
structure Sec11AllFlowsCorollaryInputs
    (M : Type u) [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
    [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M] : Prop where
  hSurvivor : ∀ {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ),
    ThmSurvivorFastChartsStatement (S := S) (K := K)
  hGaussian : ∀ {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)),
    Sec11GaussianEstimateUniform (S := S) 1 (1 / 2)
  hBarrier : ∀ {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)),
    Sec11BarrierEstimateUniform (S := S) 1 (1 / 2) (fun a' => (1 / 1152) * ((4 - a') / 2) ^ 2)
  hScalar : ∀ {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)),
    Sec11ScalarODEBound (S := S) 1 (fun a' => (1 / 1152) * ((4 - a') / 2) ^ 2)
  hRicci : ∀ {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)),
    Sec11RicciCommutatorBound (S := S) 1 (fun a' => (1 / 1152) * ((4 - a') / 2) ^ 2)
  hBall : ∀ {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (F : ℝ → Sec10CylChart M) (m m' : ℝ),
    0 < m → 1 / 2 < m' → m < m' →
      Sec11BallTubeBridge (S := S) (K := K) z m m' F
  hTransfer : ∀ {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (F : ℝ → Sec10CylChart M),
    Sec11ScalarScalingEstimate (S := S) F
  hRm : ∀ {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K)),
    Sec11RmBoundBridge (S := S) z

/-- **Decoupled closure of `cor:fast-center-balls`.**  The inputs are the Section 10
chart theorem `thm:survivor-fast-charts`, the density conclusion of
`lem:br-terminal-measures`, the four fixed-rate analytic layers (which yield the
`1/9216` specialization of `prop:weighted-fast-curvature`), the ball-inclusion bridge, the
scaling/time-derivative bridge and the three-dimensional curvature comparison. -/
theorem corFastCenterBalls_beta_of
    (z : TerminalKernel (S := S) (K := K))
    (hSurvivor : ThmSurvivorFastChartsStatement (S := S) (K := K))
    (hGaussian : Sec11GaussianEstimateUniform S 1 (1 / 2))
    (hBarrier : Sec11BarrierEstimateUniform S 1 (1 / 2) (fun a' => (1 / 1152) * ((4 - a') / 2) ^ 2))
    (hScalar : Sec11ScalarODEBound S 1 (fun a' => (1 / 1152) * ((4 - a') / 2) ^ 2))
    (hRicci : Sec11RicciCommutatorBound S 1 (fun a' => (1 / 1152) * ((4 - a') / 2) ^ 2))
    (hBall : ∀ (F : ℝ → Sec10CylChart M) (m m' : ℝ), 0 < m → 1 / 2 < m' → m < m' →
      Sec11BallTubeBridge (S := S) (K := K) z m m' F)
    (hTransfer : ∀ (F : ℝ → Sec10CylChart M),
      Sec11ScalarScalingEstimate (S := S) F)
    (hRm : Sec11RmBoundBridge (S := S) z) :
    CorFastCenterBallsBetaStatement (S := S) (K := K) z (1 / 9216) := by
  intro hClosed hSol hDens hFast _hβ
  have hSurv := hSurvivor hClosed
  obtain ⟨-, hSecond⟩ := hSurv
  have hProp : Sec11PropWeightedFastCurvatureAt S 1 (fun a' => (1 / 1152) * ((4 - a') / 2) ^ 2) :=
    sec11PropWeightedFastCurvatureAt_of (by norm_num : (0 : ℝ) < 1 / 2)
      hGaussian hBarrier hScalar hRicci
  let β : ℝ := 1 / 9216
  have hβ : 0 < β := by norm_num [β]
  have hFirstFor : ∀ m : ℝ, 0 < m → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ t in 𝓝[<] T, ∀ (o : M), Sec10IsH3CenterAt (S := S) (K := K) z t o →
        ∀ p : M,
          riemannianEDistOf (I := I3) (S.base.metric t) o p ≤
            ENNReal.ofReal (Real.sqrt (T - t) * (-Real.log (T - t)) ^ m) →
          |(T - t) * S.scalar t p - 1| +
            |2 * (T - t) * maxSectionalAtG (S.base.metric t) p - 1| +
            (T - t) ^ (3 / 2 : ℝ) * ricciGradNormG (S.base.metric t) p +
            (T - t) ^ 2 * ricciHessNormG (S.base.metric t) p +
            |(T - t) ^ 2 * deriv (fun u => S.scalar u p) t - 1| ≤
              C * (T - t) ^ β := by
    intro m hm
    let m0 : ℝ := m + 1
    have hm0 : 1 / 2 < m0 := by dsimp [m0]; linarith
    obtain ⟨_q, F, V, Vf, _hTan, _hq, hSmooth, hMat, hVf, hBounds⟩ :=
      hSecond z hDens hFast
    obtain ⟨s0, Cb, hCb0, _hLoc, hb⟩ :=
      hBounds (m0 + 1) 30 5 (by dsimp [m0]; linarith) (by norm_num) (by norm_num)
    have hCentral : CentralSectionBounded (S := S) (K := K) z F := by
      refine ⟨Cb, hCb0, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop s0] with s hs p hp
      exact hb.2 s hs p hp
    have hClose0 : ∀ᶠ s in atTop,
        metricCkError
          (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) 0
          (tube (4 * s ^ m0)) ≤ ENNReal.ofReal (1 / 2) := by
      have htend : Tendsto (fun s : ℝ => Cb * s ^ (-(30 : ℝ))) atTop (𝓝 0) := by
        simpa using
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 30)).const_mul Cb
      have hsmall : ∀ᶠ s in atTop, Cb * s ^ (-(30 : ℝ)) ≤ (1 / 2 : ℝ) :=
        htend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [Filter.eventually_ge_atTop s0,
        sec11Eventually_four_mul_rpow_subset (m := m0), hsmall] with s hs0 hsub hsmall
      have hsub' : tube (4 * s ^ m0) ⊆ tube (s ^ (m0 + 1)) := by
        simpa [one_mul] using hsub
      have h0 : metricCkError
          (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) 0
          (tube (4 * s ^ m0)) ≤
          metricCkError
            (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) 5
            (tube (s ^ (m0 + 1))) :=
        le_trans (sec11MetricCkError_mono_order (by norm_num : 0 ≤ 5) _)
          (metricCkError_mono_tube hsub')
      exact le_trans h0 (le_trans (by simpa [one_mul] using (hb.1 s hs0).2.1)
        (ENNReal.ofReal_le_ofReal hsmall))
    have hErr : ∀ᶠ s in atTop,
        metricCkError
          (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) 5
          (tube (4 * 1 * s ^ m0)) ≤ ENNReal.ofReal (Cb * s ^ (-(30 : ℝ))) ∧
        velocityCkError
          (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) (Vf s) 1
          (tube (4 * 1 * s ^ m0)) ≤ ENNReal.ofReal (Cb * s ^ (-(30 : ℝ))) := by
      filter_upwards [Filter.eventually_ge_atTop s0,
        sec11Eventually_four_mul_rpow_subset (m := m0)] with s hs0 hsub
      have h1 := (hb.1 s hs0).2.1
      have h2 := (hb.1 s hs0).2.2
      have hsub' : tube (4 * s ^ m0) ⊆ tube (s ^ (m0 + 1)) := by
        simpa [one_mul] using hsub
      have hsub'' : tube (4 * 1 * s ^ m0) ⊆ tube (s ^ (m0 + 1)) := by
        simpa [one_mul] using hsub
      have h2' : velocityCkError
          (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) (Vf s) 4
          (tube (4 * s ^ m0)) ≤ ENNReal.ofReal (Cb * s ^ (-(30 : ℝ))) :=
        le_trans (sec11VelocityCkError_mono_tube hsub') h2
      refine ⟨le_trans (metricCkError_mono_tube hsub'') ?_,
        le_trans (sec11VelocityCkError_mono_order (by norm_num : 1 ≤ 4) _) ?_⟩
      · simpa [one_mul] using h1
      · simpa [one_mul] using h2'
    let hyp : Sec11WeightedFastCurvatureHyp S 1 m0 Cb F V Vf :=
      { solution := hSol
        smooth := hSmooth
        material := hMat
        velocityForm := hVf
        a_pos := by norm_num
        m_gt := hm0
        Cc_nonneg := hCb0
        errors := by simpa [one_mul] using hErr }
    obtain ⟨C1, hC10, hQ⟩ :=
      hProp 2 (by norm_num) (by norm_num) (by norm_num) m0 Cb F V Vf hyp
    have hβeq : (1152⁻¹ * ((4 - 2) / 2) ^ 2 / 8 : ℝ) = 9216⁻¹ := by norm_num
    have hQβ : ∀ᶠ s in atTop,
        curvatureErrorSup
          (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s)
          (tube (2 * s ^ m0)) ≤
          ENNReal.ofReal (C1 * Real.exp (-β * s)) := by
      simpa [β, hβeq] using hQ
    obtain ⟨Kc, hKc0, hTr⟩ := hTransfer F
    refine ⟨Kc * (C1 + 1), mul_nonneg hKc0 (by linarith), ?_⟩
    refine sec11Eventually_nhdsLT_of_eventually_atTop_logTime ?_
    filter_upwards [hQβ, hTr,
      hBall F m m0 hm hm0 (by dsimp [m0]; linarith) hCentral hClose0,
      Filter.eventually_gt_atTop (0 : ℝ)] with s hQ hTr hBall hs0
    intro o ho p hd
    have hd' : riemannianEDistOf (I := I3) (S.base.metric (T - Real.exp (-s))) o p ≤
        ENNReal.ofReal (Real.sqrt (Real.exp (-s)) * s ^ m) := by
      simpa [Real.log_exp] using hd
    obtain ⟨y, hFy, hy⟩ := hBall o p ho hd'
    have hB0 : 0 ≤ C1 * Real.exp (-β * s) :=
      mul_nonneg hC10 (Real.exp_nonneg _)
    have hB := sec11CurvatureErrorAt_le_of_sup_le _ _ hB0 hQ hy
    have hBpos : 0 < (C1 + 1) * Real.exp (-β * s) :=
      mul_pos (by linarith) (Real.exp_pos _)
    have hBle : curvatureErrorAt
        (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) y ≤
        (C1 + 1) * Real.exp (-β * s) := by
      calc
        curvatureErrorAt
            (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) y
            ≤ C1 * Real.exp (-β * s) := hB
        _ ≤ (C1 + 1) * Real.exp (-β * s) := by
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    have hFive := hTr y ((C1 + 1) * Real.exp (-β * s)) hBpos hBle
    have hFive' :
        |(T - (T - Real.exp (-s))) *
              S.scalar (T - Real.exp (-s)) ((F s).toFun y) - 1| +
          |2 * (T - (T - Real.exp (-s))) *
              maxSectionalAtG (S.base.metric (T - Real.exp (-s)))
                ((F s).toFun y) - 1| +
          (T - (T - Real.exp (-s))) ^ (3 / 2 : ℝ) *
              ricciGradNormG (S.base.metric (T - Real.exp (-s))) ((F s).toFun y) +
          (T - (T - Real.exp (-s))) ^ 2 *
              ricciHessNormG (S.base.metric (T - Real.exp (-s))) ((F s).toFun y) +
          |(T - (T - Real.exp (-s))) ^ 2 *
              deriv (fun u => S.scalar u ((F s).toFun y)) (T - Real.exp (-s)) - 1| ≤
          (Kc * (C1 + 1)) * (Real.exp (-s)) ^ β := by
      calc
        _ ≤ Kc * ((C1 + 1) * Real.exp (-β * s)) := by simpa [hFy] using hFive
        _ = (Kc * (C1 + 1)) * (Real.exp (-s)) ^ β := by
          rw [sec11ExpNegRpow]
          ring_nf
    simpa [hFy] using hFive'
  intro m hm
  obtain ⟨C, hC0, hFirst⟩ := hFirstFor m hm
  obtain ⟨Csucc, hCsucc0, hFirstSucc⟩ := hFirstFor (m + 1) (by linarith)
  have hSecondConc : ∀ (pseq : ℕ → M) (tseq : ℕ → ℝ), (∀ i, tseq i < T) →
      Tendsto tseq atTop (𝓝 T) →
      Tendsto (fun i => (T - tseq i) * rmNormAt (S.base.metric (tseq i)) (pseq i))
        atTop atTop →
      ∀ (o : ℝ → M), (∀ i, Sec10IsH3CenterAt (S := S) (K := K) z (tseq i) (o i)) →
        Tendsto (fun i =>
            (riemannianEDistOf (I := I3) (S.base.metric (tseq i))
              (pseq i) (o i)).toReal /
              (Real.sqrt (T - tseq i) * (-Real.log (T - tseq i)) ^ m)) atTop atTop := by
    intro pseq tseq htseq htend hcurv o ho
    let s : ℕ → ℝ := fun i => -Real.log (T - tseq i)
    let ratio : ℕ → ℝ := fun i =>
      (riemannianEDistOf (I := I3) (S.base.metric (tseq i))
        (pseq i) (o i)).toReal /
        (Real.sqrt (T - tseq i) * (-Real.log (T - tseq i)) ^ m)
    change Tendsto ratio atTop atTop
    have htendLT : Tendsto tseq atTop (𝓝[<] T) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨htend, Filter.eventually_atTop.mpr ⟨0, fun i _ => htseq i⟩⟩
    have hsTend : Tendsto s atTop atTop := by
      simpa [s] using sec11Tendsto_neg_log_sub_atTop htend
        (Filter.eventually_atTop.mpr ⟨0, fun i _ => htseq i⟩)
    by_contra hnot
    rw [tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨B, hBfreq⟩ := hnot
    have hBpos : 0 < B := by
      obtain ⟨i, hi, hsi⟩ := (hBfreq.and_eventually
        (hsTend.eventually (Filter.eventually_gt_atTop (0 : ℝ)))).exists
      have hnonneg : 0 ≤ ratio i := by
        dsimp [ratio]
        apply div_nonneg
        · exact ENNReal.toReal_nonneg
        · exact mul_nonneg (Real.sqrt_nonneg _)
            (Real.rpow_nonneg (le_of_lt hsi) m)
      linarith
    have hEventually : ∀ᶠ i in atTop,
        (∀ (o : M) (p : M),
          Sec10IsH3CenterAt (S := S) (K := K) z (tseq i) o →
          riemannianEDistOf (I := I3) (S.base.metric (tseq i)) o p ≤
            ENNReal.ofReal (Real.sqrt (T - tseq i) * s i ^ (m + 1)) →
          |(T - tseq i) * S.scalar (tseq i) p - 1| +
            |2 * (T - tseq i) * maxSectionalAtG (S.base.metric (tseq i)) p - 1| +
            (T - tseq i) ^ (3 / 2 : ℝ) *
              ricciGradNormG (S.base.metric (tseq i)) p +
            (T - tseq i) ^ 2 * ricciHessNormG (S.base.metric (tseq i)) p +
            |(T - tseq i) ^ 2 * deriv (fun u => S.scalar u p) (tseq i) - 1| ≤
              Csucc * (T - tseq i) ^ β) ∧ B ≤ s i ∧ T - tseq i ≤ 1 := by
      filter_upwards [htendLT.eventually hFirstSucc,
        hsTend.eventually (Filter.eventually_ge_atTop B),
        htend.eventually (eventually_ge_nhds (by linarith : T - 1 < T))] with i hi hBi hτi
      refine ⟨?_, hBi, by linarith⟩
      intro o p ho hd
      exact hi o ho p (by simpa [s] using hd)
    obtain ⟨Krm, hKrm0, hRmEval⟩ := hRm hFast
    have hRmAt : ∀ᶠ i in atTop, ∀ p : M,
        (T - tseq i) * rmNormAt (S.base.metric (tseq i)) p ≤
          Krm * (|(T - tseq i) * S.scalar (tseq i) p - 1| +
            |2 * (T - tseq i) *
              maxSectionalAtG (S.base.metric (tseq i)) p - 1| + 1) :=
      htendLT.eventually hRmEval
    have hBigEvent : ∀ᶠ i in atTop,
        Krm * (2 * Csucc + 1) + 1 ≤
          (T - tseq i) * rmNormAt (S.base.metric (tseq i)) (pseq i) :=
      hcurv.eventually
        (Filter.eventually_ge_atTop (Krm * (2 * Csucc + 1) + 1))
    obtain ⟨i, hratio, hrest⟩ := (hBfreq.and_eventually
      (hEventually.and (hBigEvent.and hRmAt))).exists
    obtain ⟨⟨hFirstI, hBle, hτle_i⟩, hbig_i, hRmAll⟩ := hrest
    have hτ : 0 < T - tseq i := sub_pos.mpr (htseq i)
    have hsPos : 0 < s i := lt_of_lt_of_le hBpos hBle
    have hden : 0 < Real.sqrt (T - tseq i) * s i ^ m :=
      mul_pos (Real.sqrt_pos.mpr hτ) (Real.rpow_pos_of_pos hsPos m)
    have hratio' : ratio i < s i := by
      exact lt_of_lt_of_le (by simpa [ratio, s] using hratio) hBle
    have hdlt :
        (riemannianEDistOf (I := I3) (S.base.metric (tseq i))
          (pseq i) (o i)).toReal < Real.sqrt (T - tseq i) * s i ^ (m + 1) := by
      have hdiv := (div_lt_iff₀ hden).mp (by simpa [ratio, s] using hratio')
      calc
        (riemannianEDistOf (I := I3) (S.base.metric (tseq i))
          (pseq i) (o i)).toReal < s i * (Real.sqrt (T - tseq i) * s i ^ m) := hdiv
        _ = Real.sqrt (T - tseq i) * s i ^ (m + 1) := by
          rw [Real.rpow_add hsPos, Real.rpow_one]
          ring_nf
    have hd : riemannianEDistOf (I := I3) (S.base.metric (tseq i))
        (pseq i) (o i) ≤
        ENNReal.ofReal (Real.sqrt (T - tseq i) * s i ^ (m + 1)) := by
      rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top
        (I := I3) (S.base.metric (tseq i)) (pseq i) (o i))]
      exact ENNReal.ofReal_le_ofReal hdlt.le
    have hfive := hFirstI (o i) (pseq i) (ho i)
      (by simpa only [riemannianEDistOf_comm] using hd)
    have hterm1 : |(T - tseq i) * S.scalar (tseq i) (pseq i) - 1| ≤
        Csucc * (T - tseq i) ^ β := by
      have h1 : 0 ≤ |(T - tseq i) * S.scalar (tseq i) (pseq i) - 1| := abs_nonneg _
      have h2 : 0 ≤ |2 * (T - tseq i) *
          maxSectionalAtG (S.base.metric (tseq i)) (pseq i) - 1| := abs_nonneg _
      have h3 : 0 ≤ (T - tseq i) ^ (3 / 2 : ℝ) *
          ricciGradNormG (S.base.metric (tseq i)) (pseq i) :=
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (htseq i).le) _)
          (Real.sqrt_nonneg _)
      have h4 : 0 ≤ (T - tseq i) ^ 2 *
          ricciHessNormG (S.base.metric (tseq i)) (pseq i) :=
        mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
      have h5 : 0 ≤ |(T - tseq i) ^ 2 *
          deriv (fun u => S.scalar u (pseq i)) (tseq i) - 1| := abs_nonneg _
      linarith
    have hterm2 : |2 * (T - tseq i) *
        maxSectionalAtG (S.base.metric (tseq i)) (pseq i) - 1| ≤
        Csucc * (T - tseq i) ^ β := by
      have h1 : 0 ≤ |(T - tseq i) * S.scalar (tseq i) (pseq i) - 1| := abs_nonneg _
      have h2 : 0 ≤ |2 * (T - tseq i) *
          maxSectionalAtG (S.base.metric (tseq i)) (pseq i) - 1| := abs_nonneg _
      have h3 : 0 ≤ (T - tseq i) ^ (3 / 2 : ℝ) *
          ricciGradNormG (S.base.metric (tseq i)) (pseq i) :=
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (htseq i).le) _)
          (Real.sqrt_nonneg _)
      have h4 : 0 ≤ (T - tseq i) ^ 2 *
          ricciHessNormG (S.base.metric (tseq i)) (pseq i) :=
        mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
      have h5 : 0 ≤ |(T - tseq i) ^ 2 *
          deriv (fun u => S.scalar u (pseq i)) (tseq i) - 1| := abs_nonneg _
      linarith
    have hRmI := hRmAll (pseq i)
    have hRmBounded : (T - tseq i) *
        rmNormAt (S.base.metric (tseq i)) (pseq i) ≤
        Krm * (2 * (Csucc * (T - tseq i) ^ β) + 1) := by
      calc
        (T - tseq i) * rmNormAt (S.base.metric (tseq i)) (pseq i)
            ≤ Krm * (|(T - tseq i) * S.scalar (tseq i) (pseq i) - 1| +
                |2 * (T - tseq i) *
                  maxSectionalAtG (S.base.metric (tseq i)) (pseq i) - 1| + 1) := hRmI
        _ ≤ Krm * (2 * (Csucc * (T - tseq i) ^ β) + 1) := by
          apply mul_le_mul_of_nonneg_left _ hKrm0
          nlinarith [hterm1, hterm2]
    have hpowle : (T - tseq i) ^ β ≤ 1 :=
      Real.rpow_le_one (sub_nonneg.mpr (htseq i).le) hτle_i hβ.le
    have hsmall : (T - tseq i) *
        rmNormAt (S.base.metric (tseq i)) (pseq i) ≤
        Krm * (2 * Csucc + 1) := by
      calc
        (T - tseq i) * rmNormAt (S.base.metric (tseq i)) (pseq i)
            ≤ Krm * (2 * (Csucc * (T - tseq i) ^ β) + 1) := hRmBounded
        _ ≤ Krm * (2 * Csucc + 1) := by
          apply mul_le_mul_of_nonneg_left _ hKrm0
          nlinarith
    linarith
  refine ⟨max C Csucc, le_trans hC0 (le_max_left C Csucc), ?_⟩
  filter_upwards [hFirst, self_mem_nhdsWithin] with t ht hlt
  constructor
  · intro o ho p hp
    have hpow : 0 ≤ (T - t) ^ β := Real.rpow_nonneg (sub_nonneg.mpr hlt.le) β
    exact le_trans (ht o ho p hp)
      (mul_le_mul_of_nonneg_right (le_max_left C Csucc) hpow)
  · exact hSecondConc


/-- The cross-flow fixed-rate corollary, conditional on all-flow versions of the same
inputs used by `corFastCenterBalls_beta_of`.  This is a real theorem producing
`CorFastCenterBallsUniformStatement`; the all-flow inputs themselves are not proved. -/
theorem corFastCenterBalls_uniform_of (h : Sec11AllFlowsCorollaryInputs M) :
    CorFastCenterBallsUniformStatement (M := M) := by
  intro T hT S K z
  exact corFastCenterBalls_beta_of (S := S) (K := K) z
    (h.hSurvivor (S := S) (K := K))
    (h.hGaussian (S := S)) (h.hBarrier (S := S))
    (h.hScalar (S := S)) (h.hRicci (S := S))
    (fun F m m' hm hm' hmm => h.hBall (S := S) (K := K) z F m m' hm hm' hmm)
    (fun F => h.hTransfer (S := S) F) (h.hRm (S := S) (K := K) z)

/-- **Decoupled closure of the repaired `cor:fast-center-balls`.**  The statement fixes the
universal rate `1/9216` and includes the smooth-density hypothesis; the theorem takes the
Section 10 chart theorem `thm:survivor-fast-charts`, the four fixed-rate analytic layers,
the ball-inclusion bridge, the scaling/time-derivative bridge and the three-dimensional
curvature comparison. -/
theorem corFastCenterBalls_of
    (z : TerminalKernel (S := S) (K := K))
    (hSurvivor : ThmSurvivorFastChartsStatement (S := S) (K := K))
    (hGaussian : Sec11GaussianEstimateUniform S 1 (1 / 2))
    (hBarrier : Sec11BarrierEstimateUniform S 1 (1 / 2) (fun a' => (1 / 1152) * ((4 - a') / 2) ^ 2))
    (hScalar : Sec11ScalarODEBound S 1 (fun a' => (1 / 1152) * ((4 - a') / 2) ^ 2))
    (hRicci : Sec11RicciCommutatorBound S 1 (fun a' => (1 / 1152) * ((4 - a') / 2) ^ 2))
    (hBall : ∀ (F : ℝ → Sec10CylChart M) (m m' : ℝ), 0 < m → 1 / 2 < m' → m < m' →
      Sec11BallTubeBridge (S := S) (K := K) z m m' F)
    (hTransfer : ∀ (F : ℝ → Sec10CylChart M),
      Sec11ScalarScalingEstimate (S := S) F)
    (hRm : Sec11RmBoundBridge (S := S) z) :
    CorFastCenterBallsStatement (S := S) (K := K) z := by
  intro hClosed hSol hDens hFast
  exact corFastCenterBalls_beta_of (S := S) (K := K) z hSurvivor hGaussian hBarrier
    hScalar hRicci hBall hTransfer hRm hClosed hSol hDens hFast (by norm_num)

end GenericTypeI
