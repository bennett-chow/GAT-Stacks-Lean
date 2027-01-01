/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSurfaceRoundFlow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The two poles of a surface shrinker and the round surface at a scalar-one mark

The exponential comparison is the one in the picture: normalize the arithmetic
mean of the endpoint curvatures to one. The first variation gives the two entropy squares
at a mean-one metric. The final theorem fixes the scale of an actual ancient κ-solution
by the scalar curvature of its marked terminal point.
-/

noncomputable section

open Set Real DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff

namespace RicciFlow.SurfaceEntropy

/-- The integral average is strictly below the arithmetic mean at the two endpoints. -/
theorem exponential_pole_means {d : ℝ} (hd : 0 < d) :
    let R := fun v => exp v / cosh d
    (R (-d) + R d) / 2 = 1 ∧
      (∫ v in (-d)..d, R v) / (2 * d) = sinh d / (d * cosh d) ∧
      sinh d / (d * cosh d) < 1 := by
  let F := fun x : ℝ => x * cosh x - sinh x
  have hder (x : ℝ) : HasDerivAt F (x * sinh x) x := by
    convert (((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)) using 1 <;>
      first | rfl | simp
  have hmono : StrictMonoOn F (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt).continuousOn
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      rw [(hder x).deriv]
      exact mul_pos hx (sinh_pos_iff.mpr hx)
  have hgap : 0 < F d := by simpa [F] using hmono (mem_Ici.mpr le_rfl) hd.le hd
  dsimp only
  constructor
  · rw [cosh_eq]
    have hden : 0 < exp d + exp (-d) := by positivity
    field_simp
    ring
  constructor
  · rw [intervalIntegral.integral_div, integral_exp, sinh_eq]
    field_simp
  · apply (div_lt_one (mul_pos hd (cosh_pos d))).mpr
    simpa [F] using sub_pos.mp hgap

section EntropyVariation

open MeasureTheory
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] {D : RealTimeInterval}

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

/-- The derivative of entropy minus its topological constant at a mean-one surface metric.
The same negative gradient and Hessian squares occur in the book's fixed-area clock. -/
theorem mean_one_entropy_two_squares
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 2) (hpositive : ∀ s ∈ D.regular, ∀ x : M, 0 < S.scalar s x)
    {t : ℝ} (ht : t ∈ D.regular) (hmean : meanScalarCurvature (S.family.metric t) = 1) :
    let g := S.family.metric t
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    let R := S.scalar t
    let C := totalScalarCurvature g
    ∃ f : C^∞⟮I, M; ℝ⟯,
      (∫ x, f x ∂μ) = 0 ∧ (∀ x : M, ΔG (I := I) g f x = 1 - R x) ∧
      HasDerivAt (fun s => surfaceEntropy (S.family.metric s) - C * log C)
        (-(∫ x, R x * g.inner x
            (gradFun (I := I) g (fun y => log (R y)) x - gradFun (I := I) g f x)
            (gradFun (I := I) g (fun y => log (R y)) x - gradFun (I := I) g f x) ∂μ) -
          2 * ∫ x, normSq0S (I := I) g x 2
            (hessTensorAt (I := I) g f x -
              (ΔG (I := I) g f x / 2) • metricTensor0S (I := I) g x) ∂μ) t := by
  obtain ⟨f, hzero, hpoisson, hderiv⟩ :=
    surfaceEntropy_hasDerivAt_two_squares S hS hdim hpositive ht
  refine ⟨f, hzero, ?_, hderiv.sub_const _⟩
  intro x
  simpa only [hmean] using hpoisson x

end EntropyVariation

section Ancient

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance flowTopology : TopologicalSpace F.M := F.topology
local instance flowCharted : ChartedSpace H F.M := F.charted
local instance flowSmooth : IsManifold I ∞ F.M := F.smooth
local instance flowC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance flowT2 : T2Space F.M := F.t2
local instance flowSigma : SigmaCompactSpace F.M := F.sigmaCompact

/-- At every ancient time the entropy excess is zero and any two scalar values agree. -/
theorem entropy_zero_at_every_time {κ : ℝ} (hF : IsAncientKappaSolution κ F)
    (hdim : Module.finrank ℝ E = 2) {t : ℝ} (ht : t ≤ 0) :
    let _ : CompactSpace F.M := ancientKappaSurface_compact F hF hdim
    let g := F.S.family.metric t
    surfaceEntropy g - totalScalarCurvature g * log (totalScalarCurvature g) = 0 ∧
      ∀ p q : F.M, F.S.scalar t p = F.S.scalar t q := by
  let _ : CompactSpace F.M := ancientKappaSurface_compact F hF hdim
  let _ : Nonempty F.M := ⟨F.basepoint⟩
  obtain ⟨hminimum, _, hconstant⟩ := ancientKappaSurface_entropy_minimum_and_scalar_constant
    F hF hdim t ht
  have hC := ancientSurfaceFlow_totalScalar_eq_terminal F.S F.isSolution hdim ht
  refine ⟨?_, fun p q => (hconstant p).trans (hconstant q).symm⟩
  exact sub_eq_zero.mpr (by simpa only [hC] using hminimum)

/-- A terminal mark of scalar one fixes the scale of the whole ancient surface flow. -/
theorem scalar_one_surface_history {κ : ℝ} (hF : IsAncientKappaSolution κ F)
    (hdim : Module.finrank ℝ E = 2) (hmark : F.S.scalar 0 F.basepoint = 1) :
    ∀ t : ℝ, ∀ ht : t ≤ 0, (∀ z : F.M, F.S.scalar t z = 1 / (1 - t)) ∧
      F.S.family.metric t = scaleMetric (1 - t) (by linarith) (F.S.family.metric 0) := by
  let _ : CompactSpace F.M := ancientKappaSurface_compact F hF hdim
  let T := surfaceArea (F.S.family.metric 0) / totalScalarCurvature (F.S.family.metric 0)
  obtain ⟨hT, _, _, hscalar, hmetric⟩ := ancientKappaSurface_roundScaling F hF hdim
  change 0 < T at hT
  have hunit : T = 1 := by
    have h := hscalar 0 le_rfl F.basepoint
    change F.S.scalar 0 F.basepoint = 1 / (T - 0) at h
    rw [hmark, sub_zero] at h
    linarith [(eq_div_iff hT.ne').mp h]
  intro t ht
  constructor
  · intro z
    have h := hscalar t ht z
    change F.S.scalar t z = 1 / (T - t) at h
    simpa [hunit] using h
  · have h := hmetric t ht
    change F.S.family.metric t = scaleMetric ((T - t) / T) _ (F.S.family.metric 0) at h
    simpa [hunit] using h

end Ancient

end RicciFlow.SurfaceEntropy
