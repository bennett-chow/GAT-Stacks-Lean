module

public import DGExt.Geometry.Flow.RicciFlow.Soliton.Steady
public import DifferentialGeometry.Geometry.Metric.Euclidean
public import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature
public import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Operations
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

/-!
# The Bryant soliton on `R^3`: definitions and statement layer

This file defines the three-dimensional Bryant steady gradient Ricci soliton on
`R^3 = EuclideanSpace Real (Fin 3)`, following the manuscript `generic-type-i.tex`:

* line 77 calls it "the three-dimensional Bryant steady soliton";
* lines 107-108 say that `g_B` is "a fixed positive rescaling of the steady soliton constructed
  by Robert Bryant" and that "its rotationally symmetric metric on `R^3` has positive sectional
  curvature";
* lines 865-869 use the sign convention `nabla^2 f = Ric` and the identity
  `dR = -2 Ric(nabla f, .)`;
* line 404 uses that the tip is the unique point of maximal scalar curvature and that every
  isometry fixes it.

The main definition is `IsBryantSoliton h f`: `h` is complete, `Ric_h = Hess_h f`, `h` and `f`
are rotationally symmetric, and `h` is not flat.  This is a definition only: Bryant's theorem
(existence and uniqueness up to scaling, with `f` unique up to an additive constant), positive
sectional curvature and the unique tip are *not* part of the definition and are recorded below
as `Prop`-valued statements for later proof.

Brendle, *Ancient solutions to the Ricci flow in dimension 3* (arXiv:1811.02559v3), uses the
same object: Theorem 1.1 (`main.thm.a`) says that a noncompact rotationally symmetric ancient
`kappa`-solution with positive sectional curvature is isometric to "the Bryant soliton up to
scaling", and Theorem 1.3 (`main.thm.c`) lists "the Bryant soliton" as the non-cylinder
alternative.  The underlying steady soliton is exactly `IsBryantSoliton`; its time slices are
the metrics `h`, and the potential is the function `f` of the soliton equation.

The statements below are `def ... : Prop`, not assumptions and not proved in this packet: they are
the targets of the later construction of the Bryant soliton.  The sanity lemmas at the end
prove that the flat Euclidean metric is not a Bryant soliton and that `IsBryantSoliton` is
invariant under positive scaling `h |-> c * h` with `f` unchanged, and under adding a constant
to `f`.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Soliton

open DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

/-- The model manifold `R^3`. -/
abbrev BryantSpace : Type := EuclideanSpace Real (Fin 3)

/-- Rotational symmetry of a metric on `R^3`: every linear isometry of `R^3` (the full
orthogonal group `O(3)`, including reflections) is an isometry of `h`.

Manuscript lines 107-108 and 404 speak of the rotationally symmetric metric and of isometries
fixing the tip.  Using `O(3)` rather than `SO(3)` does not change the notion here: if
`A : R^3 -> R^3` is a linear isometry with `det A = -1`, then `-A` has determinant `+1`, hence
lies in `SO(3)`, and bilinearity gives
`h((-A)x, (-A)v, (-A)w) = h(Ax, Av, Aw)`.  Thus `SO(3)`-invariance implies `O(3)`-invariance
for a metric.  For a smooth potential the same equivalence holds because `SO(3)`-invariance
makes the potential radial, hence invariant under reflections as well. -/
def IsRotationallySymmetric
    (h : SmoothRiemannianMetric 𝓘(Real, BryantSpace) BryantSpace) : Prop :=
  ∀ (A : BryantSpace ≃ₗᵢ[Real] BryantSpace) (x : BryantSpace)
    (v w : TangentSpace 𝓘(Real, BryantSpace) x),
    h.inner (A x) (A v) (A w) = h.inner x v w

/-- Rotational symmetry of a potential on `R^3`: invariance under every linear isometry.
For a smooth function this is equivalent to invariance under `SO(3)` (a smooth `SO(3)`-invariant
function is radial); see the docstring of `IsRotationallySymmetric`. -/
def IsRotationallySymmetricFunction (f : BryantSpace → Real) : Prop :=
  ∀ (A : BryantSpace ≃ₗᵢ[Real] BryantSpace) (x : BryantSpace), f (A x) = f x

/-- Flatness of a metric on `R^3`: the Riemann curvature tensor vanishes identically.
This is the negation of the "not flat" conjunct of `IsBryantSoliton`. -/
def IsFlatMetric (h : SmoothRiemannianMetric 𝓘(Real, BryantSpace) BryantSpace) : Prop :=
  ∀ x : BryantSpace, metricRm04At (I := 𝓘(Real, BryantSpace)) h x = 0

/-- The Bryant steady gradient Ricci soliton on `R^3`.

`h` is a complete Riemannian metric, `f` is a smooth potential with `Ric_h = Hess_h f` (the
manuscript's sign, line 865), both `h` and `f` are rotationally symmetric, and `h` is not flat.
This is exactly the object described in lines 107-108 as "the steady soliton constructed by
Robert Bryant" and used by Brendle under the name "the Bryant soliton".  Bryant's theorem
supplies existence and uniqueness up to scaling, and the potential is unique up to an additive
constant; those facts are recorded as the `Prop`-valued statements below and are not built into
the definition.

Normalization is deliberately *not* part of this predicate, so that it is invariant under
positive scaling of `h` (proved below).  The normalized predicate
`IsNormalizedBryantSoliton` adds `R_h(0) = 1` at the tip.  Positive sectional curvature and the
unique tip are consequences of Bryant's theorem, not part of the definition; they are recorded
as `BryantSolitonPositiveCurvatureStatement` and `BryantSolitonTipStatement`. -/
def IsBryantSoliton
    (h : SmoothRiemannianMetric 𝓘(Real, BryantSpace) BryantSpace)
    (f : C^∞⟮𝓘(Real, BryantSpace), BryantSpace; Real⟯) : Prop :=
  IsSteadyGradientRicciSoliton (I := 𝓘(Real, BryantSpace)) h f ∧
    IsRotationallySymmetric h ∧
    IsRotationallySymmetricFunction (f : BryantSpace → Real) ∧
    ¬ IsFlatMetric h

/-- The normalization used for the tip statements: the scalar curvature at the origin (the tip)
is `1`.  This is the normalization used in Brendle, Proposition `convergence.to.Bryant.soliton`
and Lemma `property.of.bryant.soliton`, and in the manuscript's tip discussion (lines 865-869).
Since `IsBryantSoliton` is scaling-invariant, this selects a representative of the scaling
class; it does not assert that the origin is the tip (that is the content of
`BryantSolitonTipStatement`). -/
def IsNormalizedBryantSoliton
    (h : SmoothRiemannianMetric 𝓘(Real, BryantSpace) BryantSpace)
    (f : C^∞⟮𝓘(Real, BryantSpace), BryantSpace; Real⟯) : Prop :=
  IsBryantSoliton h f ∧ metricScalarAt (I := 𝓘(Real, BryantSpace)) h 0 = 1

/-- A critical point of the scalar curvature `R` on `R^3`. -/
def IsScalarCriticalPoint
    (h : SmoothRiemannianMetric 𝓘(Real, BryantSpace) BryantSpace) (x : BryantSpace) : Prop :=
  ∀ v : TangentSpace 𝓘(Real, BryantSpace) x,
    mvfderiv (I := 𝓘(Real, BryantSpace))
      (fun y : BryantSpace => metricScalarAt (I := 𝓘(Real, BryantSpace)) h y) x v = 0

/-- `x` is a point where the scalar curvature attains its global maximum. -/
def IsScalarMaxAt
    (h : SmoothRiemannianMetric 𝓘(Real, BryantSpace) BryantSpace) (x : BryantSpace) : Prop :=
  ∀ y : BryantSpace, metricScalarAt (I := 𝓘(Real, BryantSpace)) h y ≤
    metricScalarAt (I := 𝓘(Real, BryantSpace)) h x

/-- The origin is the tip of the Bryant soliton: it is a global maximum of the scalar curvature,
it is a critical point of `R`, and it is the only critical point of `R` on `R^3`.  This is the
precise reading of manuscript line 404 ("the tip is the unique point of maximal scalar
curvature") and lines 865-869 ("`nabla R = 0` only at the tip"). -/
def IsTipAtOrigin
    (h : SmoothRiemannianMetric 𝓘(Real, BryantSpace) BryantSpace) : Prop :=
  IsScalarMaxAt h 0 ∧ IsScalarCriticalPoint h 0 ∧
    ∀ x : BryantSpace, IsScalarCriticalPoint h x → x = 0

/-- Positive sectional curvature of a metric on `R^3`: the sectional curvature of every
two-dimensional tangent plane is positive.  `LinearIndependent Real ![v, w]` says that `v` and
`w` span a genuine plane; the DG sectional curvature is the usual numerator divided by the
positive area squared, so this is the standard pointwise positivity. -/
def HasPositiveSectionalCurvature
    (h : SmoothRiemannianMetric 𝓘(Real, BryantSpace) BryantSpace) : Prop :=
  ∀ (x : BryantSpace) (v w : TangentSpace 𝓘(Real, BryantSpace) x),
    LinearIndependent Real ![v, w] →
    0 < DifferentialGeometry.Geometry.Riemannian.sectionalCurvature h x v w

/-- Two metrics on `R^3` are isometric up to a positive scaling factor: there is a smooth
diffeomorphism `Phi` and a constant `c > 0` such that `Phi` pulls `h'` back to `c * h`.
Equivalently, `Phi` is a homothety from `h` to `h'` with distance scale `sqrt c`.  This is the
relation in `BryantSolitonUniqueStatement` ("isometric after scaling the metric by a positive
constant"). -/
def IsIsometricUpToScale
    (h h' : SmoothRiemannianMetric 𝓘(Real, BryantSpace) BryantSpace) : Prop :=
  ∃ c : Real, 0 < c ∧
    ∃ Φ : BryantSpace ≃ₘ⟮𝓘(Real, BryantSpace), 𝓘(Real, BryantSpace)⟯ BryantSpace,
      ∀ (x : BryantSpace) (v w : TangentSpace 𝓘(Real, BryantSpace) x),
        h'.inner (Φ x) (mfderiv 𝓘(Real, BryantSpace) 𝓘(Real, BryantSpace)
          (Φ : BryantSpace → BryantSpace) x v)
          (mfderiv 𝓘(Real, BryantSpace) 𝓘(Real, BryantSpace)
            (Φ : BryantSpace → BryantSpace) x w) = c * h.inner x v w

/-- Bryant's existence theorem, recorded as a target for the later construction: there is a
Bryant steady gradient Ricci soliton on `R^3`. -/
def BryantSolitonExistsStatement : Prop :=
  ∃ h : SmoothRiemannianMetric 𝓘(Real, BryantSpace) BryantSpace,
    ∃ f : C^∞⟮𝓘(Real, BryantSpace), BryantSpace; Real⟯, IsBryantSoliton h f

/-- Bryant's uniqueness theorem, recorded as a target: any two Bryant solitons are isometric
after a positive scaling of the metric.  The potential is not part of the conclusion; it is
unique up to an additive constant once the metric is fixed. -/
def BryantSolitonUniqueStatement : Prop :=
  ∀ (h : SmoothRiemannianMetric 𝓘(Real, BryantSpace) BryantSpace)
    (f : C^∞⟮𝓘(Real, BryantSpace), BryantSpace; Real⟯)
    (h' : SmoothRiemannianMetric 𝓘(Real, BryantSpace) BryantSpace)
    (f' : C^∞⟮𝓘(Real, BryantSpace), BryantSpace; Real⟯),
    IsBryantSoliton h f → IsBryantSoliton h' f' → IsIsometricUpToScale h h'

/-- The Bryant soliton has positive sectional curvature (manuscript lines 107-108; a
consequence of Bryant's construction, not part of the definition). -/
def BryantSolitonPositiveCurvatureStatement : Prop :=
  ∀ (h : SmoothRiemannianMetric 𝓘(Real, BryantSpace) BryantSpace)
    (f : C^∞⟮𝓘(Real, BryantSpace), BryantSpace; Real⟯),
    IsBryantSoliton h f → HasPositiveSectionalCurvature h

/-- Every Bryant soliton has its tip at the origin: the origin is the unique critical point of the
scalar curvature and the scalar curvature is maximal there (manuscript line 404, and lines 865-869
for the critical-point statement; scaling invariance implies this holds for any positive rescaling,
not only the `R_h(0) = 1` normalization). -/
def BryantSolitonTipStatement : Prop :=
  ∀ (h : SmoothRiemannianMetric 𝓘(Real, BryantSpace) BryantSpace)
    (f : C^∞⟮𝓘(Real, BryantSpace), BryantSpace; Real⟯),
    IsBryantSoliton h f → IsTipAtOrigin h

/-- Rotational symmetry is invariant under positive scaling of the metric. -/
theorem isRotationallySymmetric_scaleMetric_iff
    {h : SmoothRiemannianMetric 𝓘(Real, BryantSpace) BryantSpace}
    (c : Real) (hc : 0 < c) :
    IsRotationallySymmetric (scaleMetric (I := 𝓘(Real, BryantSpace)) c hc h) ↔
      IsRotationallySymmetric h := by
  constructor
  · intro hrot A x v w
    have hr := hrot A x v w
    rw [scaleMetric_inner c hc h (A x) (A v) (A w)] at hr
    rw [scaleMetric_inner c hc h x v w] at hr
    exact mul_left_cancel₀ (ne_of_gt hc) hr
  · intro hrot A x v w
    rw [scaleMetric_inner c hc h (A x) (A v) (A w)]
    rw [hrot A x v w]
    rw [scaleMetric_inner c hc h x v w]

/-- Flatness is invariant under positive scaling of the metric: the Riemann tensor scales by
the positive constant `c`. -/
theorem isFlatMetric_scaleMetric_iff
    {h : SmoothRiemannianMetric 𝓘(Real, BryantSpace) BryantSpace}
    (c : Real) (hc : 0 < c) :
    IsFlatMetric (scaleMetric (I := 𝓘(Real, BryantSpace)) c hc h) ↔ IsFlatMetric h := by
  let _ : IsManifold 𝓘(Real, BryantSpace) 1 BryantSpace :=
    IsManifold.of_le (I := 𝓘(Real, BryantSpace)) (M := BryantSpace) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  constructor
  · intro hf x
    have hx := hf x
    have hscale : metricRm04At (I := 𝓘(Real, BryantSpace))
        (scaleMetric (I := 𝓘(Real, BryantSpace)) c hc h) x =
        c • metricRm04At (I := 𝓘(Real, BryantSpace)) h x := by
      simpa only [metricRm04_apply] using
        metricRm_scale (I := 𝓘(Real, BryantSpace)) (M := BryantSpace) c hc h x
    rw [hscale] at hx
    exact (smul_eq_zero.mp hx).resolve_left (ne_of_gt hc)
  · intro hf x
    have hscale : metricRm04At (I := 𝓘(Real, BryantSpace))
        (scaleMetric (I := 𝓘(Real, BryantSpace)) c hc h) x =
        c • metricRm04At (I := 𝓘(Real, BryantSpace)) h x := by
      simpa only [metricRm04_apply] using
        metricRm_scale (I := 𝓘(Real, BryantSpace)) (M := BryantSpace) c hc h x
    rw [hscale, hf x, smul_zero]

/-- `IsBryantSoliton` is invariant under positive scaling `h |-> c * h` with `f` unchanged.
This is the main scaling sanity check of the packet. -/
theorem isBryantSoliton_scaleMetric_iff
    {h : SmoothRiemannianMetric 𝓘(Real, BryantSpace) BryantSpace}
    {f : C^∞⟮𝓘(Real, BryantSpace), BryantSpace; Real⟯}
    (c : Real) (hc : 0 < c) :
    IsBryantSoliton (scaleMetric (I := 𝓘(Real, BryantSpace)) c hc h) f ↔
      IsBryantSoliton h f := by
  constructor
  · rintro ⟨hs, hr, hf, hn⟩
    exact ⟨(isSteadyGradientRicciSoliton_scaleMetric_iff c hc).mp hs,
      (isRotationallySymmetric_scaleMetric_iff c hc).mp hr, hf,
      fun hfl => hn ((isFlatMetric_scaleMetric_iff c hc).mpr hfl)⟩
  · rintro ⟨hs, hr, hf, hn⟩
    exact ⟨(isSteadyGradientRicciSoliton_scaleMetric_iff c hc).mpr hs,
      (isRotationallySymmetric_scaleMetric_iff c hc).mpr hr, hf,
      fun hfl => hn ((isFlatMetric_scaleMetric_iff c hc).mp hfl)⟩

/-- Adding a constant to the potential preserves the Bryant soliton predicate.  This is the
"`f` up to a constant" part of Bryant's uniqueness statement: the soliton equation only sees
`Hess f`. -/
theorem isBryantSoliton_add_const
    {h : SmoothRiemannianMetric 𝓘(Real, BryantSpace) BryantSpace}
    {f : C^∞⟮𝓘(Real, BryantSpace), BryantSpace; Real⟯}
    (c : Real) (hB : IsBryantSoliton h f) :
    IsBryantSoliton h (f + ContMDiffMap.const c) := by
  rcases hB with ⟨hs, hr, hf, hn⟩
  refine ⟨⟨hs.1, ?_⟩, hr, ?_, hn⟩
  · intro x v w
    rw [hs.2 x v w]
    change ((hessFun h (⇑f) x) v) w =
      ((hessFun h (fun y : BryantSpace => f y + c) x) v) w
    rw [hessFun_add_const]
  · intro A x
    change f (A x) + c = f x + c
    rw [hf A x]

/-- The Euclidean metric on `R^3` is flat. -/
theorem isFlatMetric_euclideanMetric :
    IsFlatMetric (euclideanMetric (E := BryantSpace)) :=
  fun x => euclideanMetric_metricRm04At_eq_zero x

/-- The flat Euclidean metric is not a Bryant soliton, for any potential: `IsBryantSoliton`
requires the metric to be non-flat. -/
theorem euclideanMetric_not_isBryantSoliton
    (f : C^∞⟮𝓘(Real, BryantSpace), BryantSpace; Real⟯) :
    ¬ IsBryantSoliton (euclideanMetric (E := BryantSpace)) f := by
  intro h
  exact h.2.2.2 isFlatMetric_euclideanMetric

end DifferentialGeometry.RicciFlow.Soliton
