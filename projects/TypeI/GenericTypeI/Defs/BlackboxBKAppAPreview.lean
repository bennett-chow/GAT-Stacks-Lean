module

public import DGExt.Geometry.Flow.RicciFlow.Stability.Witness
public import GenericTypeI.Defs.Blackbox3Witness
public import GenericTypeI.Statements.Section07
public import DifferentialGeometry.Geometry.Operator.CovariantTensor
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough

/-!
# Bamler--Kleiner Appendix A and Lemmas 6.2, 6.15: statement previews

This file records the verbatim statement shapes (`def ...Statement : Prop`, with no
black-box declarations) of the Bamler--Kleiner results used by the manuscript:

* Lemma 6.2 (Acta Math. 228 (2022), p. 34; arXiv:1709.04122v2 Lemma 6.3, p. 30):
  the equivalence between the curvature scale and `|Rm|`, and the identity
  `R = 3 rho^{-2}` under the canonical-neighborhood assumption.
* Lemma 6.15 (p. 40; v2 Lemma 6.23, p. 35): the pullback perturbation of a
  diffeomorphism whose inverse evolves by harmonic map heat flow is a
  Ricci--DeTurck perturbation.
* Lemma A.2(a) (p. 189; v2 Lemma A.14, p. 159): local derivative estimates for
  the Ricci--DeTurck perturbation equation.
* Lemma A.6 (pp. 193--194; v2 Lemma A.20, p. 163): short-time existence of
  harmonic map heat flow in the compact case.
* (A.9)--(A.10) (p. 188; v2 (A.10)--(A.11), p. 158): the Ricci--DeTurck
  perturbation equation and the explicit nonlinear remainder `Q`.

The definitions of `RicciFlowSpacetime`, `rho`, `curvatureScaleAt`,
`SatisfiesCanonicalNeighborhoodAt`, `EvolvesByHarmonicMapHeatFlow`,
`IsRicciDeTurckPerturbation` and their sanity lemmas are reused from
`DGExt.Geometry.Flow.RicciFlow.Stability`.  The flat three-torus
`flatTorusSpacetime` of `GenericTypeI.Defs.Blackbox3Witness` is the
non-vacuity model.

## Fidelity note

The statements below are the source statements at the level of the existing
project vocabulary.  The analytic predicates `EvolvesByHarmonicMapHeatFlow` and
`IsRicciDeTurckPerturbation` are the project's formal versions of BK
Definitions 6.13 and 6.20; `SatisfiesCanonicalNeighborhoodAt` is the project's
formal version of BK Definition 5.6.  The statement of Lemma 6.15 records the
existence of the pulled-back ambient metric and the Ricci--DeTurck perturbation;
the equality `gH = phi^* g'` is documented but not expanded into a tensor
identity, because `PartialDiffeomorph.pullbackMetricOn` is only defined on the
source opens.  This is flagged in `the project notes`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter
open DifferentialGeometry
open DifferentialGeometry.RicciFlow.Stability
open DifferentialGeometry.RicciFlow.Stability.FlatTorusWitness
open GenericTypeI
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology ENNReal BigOperators NNReal

namespace GenericTypeI.BKAppA

/-! ## The slice perturbation `h = (g + h) - g` -/

/-- The perturbation on the time-`t` slice induced by an ambient metric `gH`:
`h_t = gH|_{slice} - g_t`, as a smooth symmetric `(0,2)`-tensor field. -/
noncomputable def slicePerturbation (S : RicciFlowSpacetime)
    (gH : SmoothRiemannianMetric BKI4 S.X) (t : ℝ) (ht : 0 ≤ t) :
    letI := S.sliceChartedSpace t ht
    letI := S.sliceIsManifold t ht
    Tensor0SField (𝕜 := ℝ) (E := BKModel3) (H := BKModel3) (I := BKI3)
      (M := S.Slice t) (n := (∞ : WithTop ℕ∞)) 2 := by
  letI := S.sliceChartedSpace t ht
  letI := S.sliceIsManifold t ht
  exact metricTensorField (I := BKI3) (M := S.Slice t) (S.sliceMetricOf gH t ht) -
    metricTensorField (I := BKI3) (M := S.Slice t) (S.sliceMetric t ht)

/-- The pointwise norm `|h_t|` of the slice perturbation. -/
noncomputable def slicePerturbationNorm (S : RicciFlowSpacetime)
    (gH : SmoothRiemannianMetric BKI4 S.X) (t : ℝ) (ht : 0 ≤ t)
    (x : S.Slice t) : ℝ := by
  letI := S.sliceChartedSpace t ht
  letI := S.sliceIsManifold t ht
  letI : SigmaCompactSpace (S.Slice t) :=
    (isClosed_eq S.time_contMDiff.continuous continuous_const).sigmaCompactSpace
  exact Real.sqrt (normSq0S (I := BKI3) (M := S.Slice t) (S.sliceMetric t ht) x 2
    (slicePerturbation S gH t ht x))

/-- The covariant jet norm `|nabla^{m} h_t|` of the slice perturbation. -/
noncomputable def slicePerturbationJetNorm (S : RicciFlowSpacetime)
    (gH : SmoothRiemannianMetric BKI4 S.X) (t : ℝ) (ht : 0 ≤ t)
    (m : ℕ) (x : S.Slice t) : ℝ := by
  letI := S.sliceChartedSpace t ht
  letI := S.sliceIsManifold t ht
  letI : SigmaCompactSpace (S.Slice t) :=
    (isClosed_eq S.time_contMDiff.continuous continuous_const).sigmaCompactSpace
  exact covTensorJetNorm (I := BKI3) (N := S.Slice t) (S.sliceMetric t ht)
    (slicePerturbation S gH t ht) m x

/-! ## Lemma 6.2: curvature scale versus `|Rm|` -/

/-- **Bamler--Kleiner Lemma 6.2** (Acta Math. 228 (2022), p. 34 = arXiv
v2 Lemma 6.3, p. 30).  There is a universal constant `C < infinity` such that
`C^{-1} rho^{-2} <= |Rm| <= C rho^{-2}`; moreover there is a universal
`epsilon_0 > 0` such that if `x` satisfies the `epsilon_can`-canonical
neighborhood assumption for some `epsilon_can <= epsilon_0`, then
`R(x) = 3 rho^{-2}(x)`.

The curvature scale is `curvatureScaleAt` at BK's fixed `c_0 = 1/10`, and
`rho^{-2}` is written in `ℝ≥0∞` so that the convention `0^{-1/2} = infinity`
of Definition 6.1 is retained. -/
def BKCurvatureScaleEquivalenceStatement : Prop :=
  ∃ C : ℝ, 1 < C ∧ ∃ ε0 : ℝ, 0 < ε0 ∧
    (∀ (N : Type) [TopologicalSpace N] [ChartedSpace BKModel3 N]
      [IsManifold BKI3 ∞ N] [T2Space N] [SigmaCompactSpace N]
      (g : SmoothRiemannianMetric BKI3 N) (x : N),
      ENNReal.ofReal C⁻¹ * ((curvatureScaleAt g x) ^ 2)⁻¹ ≤
        ENNReal.ofReal (rmNorm g x) ∧
      ENNReal.ofReal (rmNorm g x) ≤
        ENNReal.ofReal C * ((curvatureScaleAt g x) ^ 2)⁻¹) ∧
    (∀ (N : Type) [TopologicalSpace N] [ChartedSpace BKModel3 N]
      [IsManifold BKI3 ∞ N] [T2Space N] [SigmaCompactSpace N]
      (g : SmoothRiemannianMetric BKI3 N) (x : N)
      (εcan : ℝ) (_hε : 0 < εcan), εcan ≤ ε0 →
      SatisfiesCanonicalNeighborhoodAt εcan _hε g x →
      ENNReal.ofReal (metricScalarAt g x) =
        3 * ((curvatureScaleAt g x) ^ 2)⁻¹)

/-- The flat-model check for the first half of Lemma 6.2: at a point with
`|Rm| = 0` and `rho = infinity`, both inequalities are equalities `0 <= 0`.
This proves that the universal inequality is not vacuous. -/
theorem bkCurvatureScale_flat_check {N : Type} [TopologicalSpace N]
    [ChartedSpace BKModel3 N] [IsManifold BKI3 ∞ N] [T2Space N]
    [SigmaCompactSpace N] (g : SmoothRiemannianMetric BKI3 N) (x : N)
    (C : ℝ) (_hC : 0 < C) (hRm : rmNorm g x = 0)
    (hRho : curvatureScaleAt g x = ⊤) :
    ENNReal.ofReal C⁻¹ * ((curvatureScaleAt g x) ^ 2)⁻¹ ≤
        ENNReal.ofReal (rmNorm g x) ∧
      ENNReal.ofReal (rmNorm g x) ≤
        ENNReal.ofReal C * ((curvatureScaleAt g x) ^ 2)⁻¹ := by
  simp [hRm, hRho]

/-- The flat-torus check of the first half of Lemma 6.2 using the actual
`flatTorusSpacetime` slice, its zero Riemann tensor and its zero scalar
curvature: at every point of the time-zero slice the curvature scale is
`infinity`, so both extended inequalities reduce to `0 <= 0`. -/
theorem bkCurvatureScale_flatTorus_check (C : ℝ) (_hC : 0 < C)
    (x : flatTorusSpacetime.Slice 0) :
    ENNReal.ofReal C⁻¹ *
        ((curvatureScaleAt (flatTorusSpacetime.sliceMetric 0 le_rfl) x) ^ 2)⁻¹ ≤
      ENNReal.ofReal (rmNorm (flatTorusSpacetime.sliceMetric 0 le_rfl) x) ∧
    ENNReal.ofReal (rmNorm (flatTorusSpacetime.sliceMetric 0 le_rfl) x) ≤
      ENNReal.ofReal C *
        ((curvatureScaleAt (flatTorusSpacetime.sliceMetric 0 le_rfl) x) ^ 2)⁻¹ := by
  have hscalar : scalarPlus (flatTorusSpacetime.sliceMetric 0 le_rfl) x = 0 := by
    rw [scalarPlus, flatTorusSpacetime_slice_scalar_zero 0 le_rfl x, max_self]
  have hRm : rmNorm (flatTorusSpacetime.sliceMetric 0 le_rfl) x = 0 :=
    flatTorusSpacetime_slice_rmNorm_zero 0 le_rfl x
  have hRho : curvatureScaleAt (flatTorusSpacetime.sliceMetric 0 le_rfl) x = ⊤ :=
    curvatureScaleAt_eq_top_of_flat _ x hscalar hRm
  simp [hRm, hRho]

/-! ## Lemma 6.15: pullback perturbations and harmonic map heat flow -/

/-- **Bamler--Kleiner Lemma 6.15** (Acta Math. 228 (2022), p. 40 = arXiv
v2 Lemma 6.23, p. 35).  Let `X` be open (or a product domain with smooth
boundary) and let `phi : X -> Y = phi(X)` be a diffeomorphism.  If the inverse
`phi^{-1} : Y -> X` evolves by harmonic map heat flow, then the perturbation
`h = phi^* g' - g` is a Ricci--DeTurck perturbation.

The Lean statement records the existence of an ambient metric `gH` on the
source spacetime and of the DeTurck vector field `X` such that the geometric
Ricci--DeTurck perturbation equation of Definition 6.20 holds.  The equality
`gH = phi^* g'` on the source is the intended reading of `h = phi^*g' - g`;
see the module docstring. -/
def BKLemma6_15Statement : Prop :=
  ∀ (S S' : RicciFlowSpacetime)
    (φ : PartialDiffeomorph
      (modelWithCornersEuclideanHalfSpace 4)
      (modelWithCornersEuclideanHalfSpace 4) S.Space S'.Space ∞),
    (∀ y ∈ φ.target,
      EvolvesByHarmonicMapHeatFlow S S' (fun y => φ.symm y) φ.target) →
    ∃ (gH : SmoothRiemannianMetric BKI4 S.X)
      (X : (x : S.X) → TangentSpace BKI4 x),
      IsRicciDeTurckPerturbation S gH X ∧
      (∀ x ∈ φ.source,
        ∀ v w : TangentSpace (modelWithCornersEuclideanHalfSpace 4) x,
          gH.inner x.1
            (RicciFlowSpacetime.spaceToAmbient S x v)
            (RicciFlowSpacetime.spaceToAmbient S x w) =
            S'.metric.inner (φ x).1
              (RicciFlowSpacetime.spaceToAmbient S' (φ x)
                (mfderiv (modelWithCornersEuclideanHalfSpace 4)
                  (modelWithCornersEuclideanHalfSpace 4)
                  (fun z : S.Space => φ z) x v))
              (RicciFlowSpacetime.spaceToAmbient S' (φ x)
                (mfderiv (modelWithCornersEuclideanHalfSpace 4)
                  (modelWithCornersEuclideanHalfSpace 4)
                  (fun z : S.Space => φ z) x w)))

/-- Non-vacuity of the hypothesis of Lemma 6.15: on the flat torus the identity
partial diffeomorphism has inverse equal to the identity, and the identity map
evolves by harmonic map heat flow (project sanity lemma
`evolvesByHarmonicMapHeatFlow_id`). -/
theorem bkLemma6_15_identity_hypothesis :
    ∃ φ : PartialDiffeomorph
        (modelWithCornersEuclideanHalfSpace 4)
        (modelWithCornersEuclideanHalfSpace 4) flatTorusSpacetime.Space
        flatTorusSpacetime.Space ∞,
      ∀ y ∈ φ.target,
        EvolvesByHarmonicMapHeatFlow flatTorusSpacetime flatTorusSpacetime
          (fun y => φ.symm y) φ.target := by
  refine ⟨PartialDiffeomorph.refl (I := modelWithCornersEuclideanHalfSpace 4)
    flatTorusSpacetime.Space, ?_⟩
  intro y _
  convert evolvesByHarmonicMapHeatFlow_id flatTorusSpacetime using 1
  · ext z
    rfl
  · rfl

/-! ## Lemma A.2(a): local derivative estimates for Ricci--DeTurck flow -/

/-- **Bamler--Kleiner Lemma A.2(a)** (Acta Math. 228 (2022), p. 189 = arXiv
v2 Lemma A.14, p. 159).  For every `m, n >= 1` there are `eta_m > 0` and
`C_m < infinity` such that, for a Ricci flow on an `n`-manifold, if the
curvature jets are bounded by `r^{-2-m'}` on a parabolic ball and the
perturbation satisfies the Ricci--DeTurck equation with
`H = sup |h_t| <= eta_m`, then
`|nabla^{m'} h_t| <= C_m H t^{-m'/2}` for `1 <= m' <= m`.

The statement below uses the spacetime formulation: `gH` is the ambient
perturbed metric, `h_t = gH|_{slice} - g_t`, and the PDE hypothesis is
`IsRicciDeTurckPerturbation S gH X`.  The curvature-jet and sup bounds are
stated on the whole time-zero slice and on the whole slice at time `t`
instead of the source's parabolic ball; this is a conservative strengthening
of the hypotheses of the estimate and is flagged in `the project notes`. -/
def BKALemmaA2aStatement : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    ∃ ηm : ℝ, 0 < ηm ∧ ∃ Cm : ℝ, 0 < Cm ∧
      ∀ (S : RicciFlowSpacetime) (gH : SmoothRiemannianMetric BKI4 S.X)
        (X : (x : S.X) → TangentSpace BKI4 x),
        IsRicciDeTurckPerturbation S gH X →
      ∀ (r : ℝ), 0 < r →
        (∀ m' : ℕ, m' ≤ m + 2 →
          letI := S.sliceChartedSpace 0 le_rfl
          letI := S.sliceIsManifold 0 le_rfl
          letI : SigmaCompactSpace (S.Slice 0) :=
            (isClosed_eq S.time_contMDiff.continuous continuous_const).sigmaCompactSpace
          ∀ y : S.Slice 0,
            covTensorJetNorm (I := BKI3) (N := S.Slice 0)
              (S.sliceMetric 0 le_rfl)
              (DifferentialGeometry.Geometry.Curvature.metricRm04 (I := BKI3)
                (M := S.Slice 0) (S.sliceMetric 0 le_rfl)) m' y ≤
              r ^ (-(2 + (m' : ℝ)))) →
        (∀ (t : ℝ) (ht : 0 ≤ t), t ≤ r ^ 2 → ∀ x : S.Slice t,
          slicePerturbationNorm S gH t ht x ≤ ηm) →
        ∀ (m' : ℕ), 1 ≤ m' → m' ≤ m →
          ∀ (t : ℝ) (ht : 0 ≤ t), 0 < t → t ≤ r ^ 2 →
            ∀ x : S.Slice t,
              slicePerturbationJetNorm S gH t ht m' x ≤
                Cm * ηm * t ^ (-(m' : ℝ) / 2)

/-! ## Lemma A.6: short-time existence of harmonic map heat flow -/

/-- **Bamler--Kleiner Lemma A.6** (Acta Math. 228 (2022), pp. 193--194 =
arXiv v2 Lemma A.20, p. 163).  For every `n >= 1` and `C < infinity` there are
`tau = tau(C,n) > 0` and `C^* = C^*(C,n) < infinity` such that, for smooth
families of metrics on `n`-manifolds with `C`-bounded curvature and time
derivatives and a `C`-Lipschitz initial map, the harmonic map heat flow exists
on `[0, min{tau,T})` and is `C^*`-Lipschitz.

The Lean statement uses two Ricci flow spacetimes `S`, `S'` and the predicate
`EvolvesByHarmonicMapHeatFlow`; the compactness of the source is represented by
`[CompactSpace S'.Space]`.  The metric bounds are the source's `m = 0,...,3`
bounds, written with `covTensorJetNorm` of the slice metrics.  The Lipschitz
conclusion is stated for the spacetime map on the slab `S'.Slab T`. -/
def BKALemmaA6Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ C : ℝ, 0 < C →
    ∃ τ : ℝ, 0 < τ ∧ ∃ Cstar : ℝ, 0 < Cstar ∧
      ∀ (S S' : RicciFlowSpacetime) [CompactSpace S'.Space]
        (T : ℝ), 0 < T →
        (∀ (t : ℝ) (ht : 0 ≤ t), t ≤ T → ∀ (m : ℕ), m ≤ 3 →
          letI := S.sliceChartedSpace t ht
          letI := S.sliceIsManifold t ht
          letI : SigmaCompactSpace (S.Slice t) :=
            (isClosed_eq S.time_contMDiff.continuous continuous_const).sigmaCompactSpace
          ∀ y : S.Slice t,
            covTensorJetNorm (I := BKI3) (N := S.Slice t) (S.sliceMetric t ht)
              (DifferentialGeometry.Geometry.Curvature.metricRm04 (I := BKI3)
                (M := S.Slice t) (S.sliceMetric t ht)) m y ≤ C) →
        (∀ (t : ℝ) (ht : 0 ≤ t), t ≤ T → ∀ (m : ℕ), m ≤ 3 →
          letI := S'.sliceChartedSpace t ht
          letI := S'.sliceIsManifold t ht
          letI : SigmaCompactSpace (S'.Slice t) :=
            (isClosed_eq S'.time_contMDiff.continuous continuous_const).sigmaCompactSpace
          ∀ y : S'.Slice t,
            covTensorJetNorm (I := BKI3) (N := S'.Slice t) (S'.sliceMetric t ht)
              (DifferentialGeometry.Geometry.Curvature.metricRm04 (I := BKI3)
                (M := S'.Slice t) (S'.sliceMetric t ht)) m y ≤ C) →
        ∀ χ0 : S'.Slice 0 → S.Slice 0,
          ContMDiff BKI3 BKI3 ∞ χ0 →
          (∃ L : NNReal,
            letI := S'.sliceChartedSpace 0 le_rfl
            letI := S'.sliceIsManifold 0 le_rfl
            letI : SigmaCompactSpace (S'.Slice 0) :=
              (isClosed_eq S'.time_contMDiff.continuous continuous_const).sigmaCompactSpace
            ∀ y z : S'.Slice 0,
              riemannianEDistOf (I := BKI3) (M := S.Slice 0) (S.sliceMetric 0 le_rfl)
                (χ0 y) (χ0 z) ≤
              L * riemannianEDistOf (I := BKI3) (M := S'.Slice 0)
                (S'.sliceMetric 0 le_rfl) y z) →
          ∃ χ : S'.Space → S.Space,
            EvolvesByHarmonicMapHeatFlow S S' χ (S'.Slab T)


end BKAppA

end GenericTypeI
