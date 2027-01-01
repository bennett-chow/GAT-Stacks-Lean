/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalHarnack
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Hamilton's two clocks, the traced matrix test, and equality on the cigar

The finite left endpoint need not belong to the regular times of the flow.
At the right endpoint we only use that the solution and its scalar curvature
extend there. The worked example uses fixed Cartesian coordinates on the cigar.
-/

noncomputable section

open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.HamiltonTraceBridge

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M]
  {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
  (hcomplete : ∀ t ∈ D.regular, RiemannianMetricComplete (I := I) (S.base.metric t))
  (hcurv : ∀ a b : ℝ, Set.Icc a b ⊆ D.regular →
    ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : M,
      normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C)
  (hR : ∀ t ∈ D.regular, ∀ x : M,
    metricAlgebraicCurvatureTensorAt (I := I) (M := M) (S.base.metric t) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))

include hS hcomplete hcurv hR in
/-- At one finite clock Hamilton gives both the full matrix form and its
scalar trace, with the spatial gradient paired against any tangent vector. -/
theorem finite_matrix_and_trace (clock : HarnackClock)
    (hclock : Set.Icc clock.origin clock.time ⊆ D.regular) (x : M) :
    (∀ (U : HamiltonHarnackTwoForm (TangentSpace I x)) (W : Tensor0SSpace 1 I x),
      0 ≤ hamiltonHarnackQuadraticAt (I := I) S clock x U W) ∧
    ∀ V : TangentSpace I x,
      0 ≤ deriv (fun s : ℝ ↦ S.scalar s x) clock.time + S.scalar clock.time x / clock.elapsed +
        2 * (S.base.metric clock.time).inner x
          (gradientAt (I := I) (flowG (I := I) S) clock.time (S.scalar clock.time) x) V +
        2 * metricRicci (I := I) (M := M) (S.base.metric clock.time) x (vec2 V V) := by
  exact ⟨hamilton_matrix_harnack (I := I) S hS hcomplete hcurv hR clock hclock x,
    hamilton_trace_harnack (I := I) S hS hcomplete hcurv hR clock hclock x⟩

include hS hcomplete hcurv hR in
/-- When the entire past is regular, the pointwise scalar time derivative is
nonnegative, and arbitrary test vectors give the ancient trace inequality. -/
theorem ancient_fixed_and_moving (t : ℝ) (hregular : Set.Iic t ⊆ D.regular) (x : M) :
    0 ≤ deriv (fun s : ℝ ↦ S.scalar s x) t ∧
      ∀ V : TangentSpace I x,
        0 ≤ deriv (fun s : ℝ ↦ S.scalar s x) t +
          2 * (S.base.metric t).inner x
            (gradientAt (I := I) (flowG (I := I) S) t (S.scalar t) x) V +
          2 * metricRicci (I := I) (M := M) (S.base.metric t) x (vec2 V V) := by
  exact ⟨hamilton_ancient_scalar_deriv_nonneg (I := I) S hS hcomplete hcurv hR hregular x,
    hamilton_ancient_trace_harnack (I := I) S hS hcomplete hcurv hR hregular x⟩

include hS hcomplete hcurv hR in
/-- An open initial time and a possibly terminal later time give the weighted
two-time bound. No curvature bound is required up to the excluded initial time. -/
theorem finite_open_origin_two_time {a s u : ℝ} (has : a < s) (hsu : s < u)
    (hregular : Set.Ioo a u ⊆ D.regular) (hu : u ∈ D.carrier) (x : M) :
    (s - a) * S.scalar s x ≤ (u - a) * S.scalar u x := by
  have inward (v : ℝ) (hv : v ∈ Set.Ioo s u) :
      (s - a) * S.scalar s x ≤ (v - a) * S.scalar v x := by
    have hbound (b : ℝ) (hb : b ∈ Set.Ioo a s) :
        (s - b) * S.scalar s x ≤ (v - b) * S.scalar v x := by
      have hslab : Set.Icc b v ⊆ D.regular :=
        fun r hr ↦ hregular ⟨hb.1.trans_le hr.1, hr.2.trans_lt hv.2⟩
      have h := hamilton_scalar_two_time (I := I) S hS hcomplete hcurv hR
        hb.2 hv.1.le hslab x
      have hvb : 0 < v - b := sub_pos.mpr (hb.2.trans hv.1)
      rw [div_mul_eq_mul_div] at h
      exact ((div_le_iff₀ hvb).mp h).trans_eq (mul_comm _ _)
    exact le_on_closure hbound (by fun_prop) (by fun_prop)
      (by rw [closure_Ioo has.ne]; exact ⟨le_rfl, has.le⟩)
  have hdomain : Set.Icc s u ⊆ D.carrier := by
    intro r hr
    rcases hr.2.eq_or_lt with h | h
    · simpa only [h] using hu
    · exact D.regular_subset (hregular ⟨has.trans_le hr.1, h⟩)
  have hscalar : ContinuousOn (fun r : ℝ ↦ S.scalar r x) (Set.Icc s u) := by
    have hmap : Continuous (fun r : ℝ ↦ (r, x)) := continuous_id.prodMk continuous_const
    have hcomp := hS.scalarCont.comp hmap.continuousOn
      (fun (r : ℝ) (hr : r ∈ Set.Icc s u) ↦ ⟨hdomain hr, Set.mem_univ x⟩)
    simpa only [Function.comp_def] using hcomp
  apply le_on_closure inward continuousOn_const
  · rw [closure_Ioo hsu.ne]
    exact (continuous_id.sub continuous_const).continuousOn.mul hscalar
  · rw [closure_Ioo hsu.ne]
    exact ⟨hsu.le, le_rfl⟩

end Flow

/-- Trace the positive matrix tests in an orthonormal frame. The two contracted
Bianchi identities and the trace of the Hamilton M tensor account for every
factor of two in the scalar inequality. The curvature array uses library order. -/
theorem trace_three_contractions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → ι → ι → ℝ) (P : ι → ι → ι → ℝ) (M : ι → ι → ℝ)
    (v dR : ι → ℝ) (dtR scal elapsed : ℝ)
    (hBlock : ∀ r, 0 ≤ hamiltonBlockPolarized (fun a b c d ↦ R a b d c) P M
      (hamiltonTraceWedge v r) (hamiltonTraceWedge v r)
      (hamiltonTraceWeight r) (hamiltonTraceWeight r))
    (hPFirst : ∀ a, (∑ c, P c a c) = -(1 / 2 : ℝ) * dR a)
    (hPSecond : ∀ a, (∑ c, P a c c) = (1 / 2 : ℝ) * dR a)
    (hRFirst : ∀ a b c d, R a b c d = -R b a c d)
    (hRLast : ∀ a b c d, R a b c d = -R a b d c)
    (hRPair : ∀ a b c d, R a b c d = R c d a b)
    (hM : (∑ a, M a a) = (dtR + scal / elapsed) / 2) :
    0 ≤ dtR + scal / elapsed + 2 * (∑ a, dR a * v a) +
      2 * ∑ a, ∑ b, hamiltonRicciContraction R a b * v a * v b := by
  have h := hamilton_trace_from_block_nonneg R P M v dR
    hBlock hPFirst hPSecond hRFirst hRLast hRPair
  rw [hM] at h
  linarith

/-- The actual scalar curvature in fixed Cartesian coordinates for
the cigar times a Euclidean line. -/
def cigarScalar (t x y : ℝ) : ℝ :=
  4 * Real.exp (4 * t) / (Real.exp (4 * t) + x ^ 2 + y ^ 2)

/-- Differentiate the actual scalar formula in time and in the test direction
with Cartesian components (u,v) on the surface factor. -/
theorem cigar_scalar_derivatives (t x y u v : ℝ) :
    let A := Real.exp (4 * t)
    let D := A + x ^ 2 + y ^ 2
    HasDerivAt (fun s ↦ cigarScalar s x y) (16 * A * (x ^ 2 + y ^ 2) / D ^ 2) t ∧
      HasDerivAt (fun h ↦ cigarScalar t (x + h * u) (y + h * v))
        (-8 * A * (x * u + y * v) / D ^ 2) 0 := by
  let A := Real.exp (4 * t)
  let D := A + x ^ 2 + y ^ 2
  have hD : 0 < D := by dsimp [D, A]; positivity
  have he := ((hasDerivAt_id t).const_mul 4).exp
  have ht := (he.const_mul 4).div ((he.add_const (x ^ 2)).add_const (y ^ 2)) hD.ne'
  have hu := ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add x
  have hv := ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add y
  have hd := ((hu.pow 2).const_add A).add (hv.pow 2)
  have h0 : A + (x + 0 * u) ^ 2 + (y + 0 * v) ^ 2 ≠ 0 := by
    simpa only [zero_mul, add_zero] using hD.ne'
  have hs := (hasDerivAt_const (0 : ℝ) (4 * A)).div hd h0
  constructor
  · apply ht.congr_deriv
    dsimp [A, D, cigarScalar]
    ring
  · apply hs.congr_deriv
    dsimp [A, D, cigarScalar]
    ring

/-- After the two derivatives and the Ricci term are combined, the Harnack
quantity is a square. It vanishes precisely for outward surface vector 2(x,y). -/
theorem cigar_trace_square {A : ℝ} (hA : 0 < A) (x y u v : ℝ) :
    let D := A + x ^ 2 + y ^ 2
    let Q := 16 * A * (x ^ 2 + y ^ 2) / D ^ 2 +
      2 * (-8 * A * (x * u + y * v) / D ^ 2) +
      2 * (2 * A * (u ^ 2 + v ^ 2) / D ^ 2)
    Q = 4 * A / D ^ 2 * ((u - 2 * x) ^ 2 + (v - 2 * y) ^ 2) ∧
      0 ≤ Q ∧ (Q = 0 ↔ u = 2 * x ∧ v = 2 * y) := by
  let D := A + x ^ 2 + y ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hc : 0 < 4 * A / D ^ 2 := by positivity
  dsimp only
  have hq : 16 * A * (x ^ 2 + y ^ 2) / D ^ 2 +
      2 * (-8 * A * (x * u + y * v) / D ^ 2) +
      2 * (2 * A * (u ^ 2 + v ^ 2) / D ^ 2) =
      4 * A / D ^ 2 * ((u - 2 * x) ^ 2 + (v - 2 * y) ^ 2) := by ring
  refine ⟨hq, ?_, ?_⟩
  · exact hq.ge.trans' (mul_nonneg hc.le (by positivity))
  · rw [hq, mul_eq_zero, or_iff_right hc.ne']
    constructor
    · intro h
      constructor <;> nlinarith [sq_nonneg (u - 2 * x), sq_nonneg (v - 2 * y)]
    · rintro ⟨rfl, rfl⟩
      simp

end RicciFlow.HamiltonTraceBridge

end
