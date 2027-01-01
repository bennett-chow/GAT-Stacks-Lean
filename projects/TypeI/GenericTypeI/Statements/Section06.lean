/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Statements.Section05Rest
public import DifferentialGeometry.Geometry.Operator.CovariantTensor
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Operator.Laplacian
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
public import DifferentialGeometry.Geometry.Geodesic.BallCollar
public import Mathlib.Topology.MetricSpace.HolderNorm

/-!
# Section 6 statements

This file states, as `def ... : Prop`, the five Section 6 results of
`paper/generic-type-i.tex` (lines 2131--2566):

* `LemKarcherSmoothingStatement` (lines 2131--2181);
* `PropOutwardDriftStatement` (lines 2182--2276);
* `LemLevelCollarMetricStatement` (lines 2277--2420);
* `PropNonlinearInteriorSliceStatement` (lines 2421--2506);
* `Sec06DivergenceGaugeFamilyStatement` (lines 2507--2566).

The cylinder conventions are those of `Section05Rest`: `g_S = 2 g_{S^2(1)}`,
`g_cyl = dx^2 + g_S`, and `bar f = x^2/4 + c`.  `C^{k,beta}` norms are the chart-wise
supremum of the Euclidean `C^k` jet norms plus the `beta`-Hölder seminorm of the top jet.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u uE uH

section Norms

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
  [IsManifold Sec05RestI3 ∞ M] [T2Space M]

local instance sec06LocalInst1 : IsManifold Sec05RestI3 1 M :=
  IsManifold.of_le (I := Sec05RestI3) (M := M) (n := (∞ : ℕ∞ω))
    (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))

/-- The norm `|Rm|` of the Riemann tensor. -/
noncomputable def normRm (g : SmoothRiemannianMetric Sec05RestI3 M) (x : M) : ℝ :=
  Real.sqrt (Tensor0SBundle.normSq0S (I := Sec05RestI3) g x 4
    (DifferentialGeometry.Geometry.Curvature.metricRm04At (I := Sec05RestI3) g x))

/-- The norm `|nabla Ric|` of the covariant derivative of the Ricci tensor. -/
noncomputable def normNablaRic (g : SmoothRiemannianMetric Sec05RestI3 M) (x : M) : ℝ :=
  Real.sqrt (Tensor0SBundle.normSq0S (I := Sec05RestI3) g x 3
    (DifferentialGeometry.Geometry.Curvature.metricNablaRic (I := Sec05RestI3) g x))

/-- The norm of the Ricci tensor. -/
noncomputable def normRicci (g : SmoothRiemannianMetric Sec05RestI3 M) (x : M) : ℝ :=
  Real.sqrt (Tensor0SBundle.normSq0S (I := Sec05RestI3) g x 2
    (DifferentialGeometry.Geometry.Curvature.metricRicciAt (I := Sec05RestI3) g x))

/-- The tensor `Phi = g/2 - Ric - Hess f`. -/
noncomputable def sec06SolitonDefectTensor
    (g : SmoothRiemannianMetric Sec05RestI3 M) (f : M → ℝ) (x : M) :
    Tensor0SBundle.Tensor0SSpace 2 Sec05RestI3 x :=
  (1 / 2 : ℝ) • DifferentialGeometry.Geometry.Operator.metricTensor0S (I := Sec05RestI3) g x -
    DifferentialGeometry.Geometry.Curvature.metricRicciAt (I := Sec05RestI3) g x -
    hessianTensorAt (I := Sec05RestI3) g f x

/-- The norm `|Phi|`. -/
noncomputable def normSolitonDefect
    (g : SmoothRiemannianMetric Sec05RestI3 M) (f : M → ℝ) (x : M) : ℝ :=
  Real.sqrt (Tensor0SBundle.normSq0S (I := Sec05RestI3) g x 2 (sec06SolitonDefectTensor g f x))

/-- The `C^k` jet norm of a scalar function on `M` at a point, in the Euclidean chart. -/
noncomputable def scalarJetNormAtM (k : ℕ) (f : M → ℝ) (x : M) : ℝ :=
  sSup { ‖iteratedFDeriv ℝ r (fun z => f ((extChartAt Sec05RestI3 x).symm z))
      (extChartAt Sec05RestI3 x x)‖ | (r : ℕ) (_hr : r ≤ k) }

/-- A component of a `(0,2)` tensor in the chart frame at `x0`. -/
noncomputable def tensor02Component (A : ∀ x : M, Tensor0SBundle.Tensor0SSpace 2 Sec05RestI3 x)
    (x0 : M) (i j : Fin (Module.finrank ℝ E3)) (x : M) : ℝ :=
  A x (fun a : Fin 2 => if a = 0 then frameVec (I := Sec05RestI3) x0 i x
    else frameVec (I := Sec05RestI3) x0 j x)

/-- The `j`-jet norm of a `(0,2)` tensor in the chart frame at `x`. -/
noncomputable def tensor02JetNorm (A : ∀ x : M, Tensor0SBundle.Tensor0SSpace 2 Sec05RestI3 x)
    (j : ℕ) (x : M) : ℝ :=
  sSup { scalarJetNormAtM j (tensor02Component A x i j') x
    | (i : Fin (Module.finrank ℝ E3)) (j' : Fin (Module.finrank ℝ E3)) }

/-- The norm of the `j`-th covariant derivative of `Phi`, measured by the `j`-jet of its
components in a chart frame. -/
noncomputable def normSolitonDefectJet (g : SmoothRiemannianMetric Sec05RestI3 M) (f : M → ℝ)
    (j : ℕ) (x : M) : ℝ :=
  tensor02JetNorm (fun y => sec06SolitonDefectTensor g f y) j x

end Norms

section Karcher

variable {N : Type u} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold Sec05RestI3 ∞ N]
  [T2Space N]

/-- The Karcher energy of a probability kernel `k` at `x`, with the Riemannian distance of `G`.
This is the energy minimized in the center-of-mass construction of lines 2137--2148. -/
noncomputable def karcherEnergy (G : SmoothRiemannianMetric CylinderI CylinderCover)
    (k : CylinderCover → CylinderCover → ℝ) (x q : CylinderCover) : ℝ :=
  ∫ y, (riemannianEDistOf (I := CylinderI) G q y).toReal ^ 2 * k x y
    ∂(riemannianVolumeMeasure (I := CylinderI) (M := CylinderCover) cylinderCoverMetric)

/-- The Riemannian ball of the round cylinder metric. -/
def barBall (x : CylinderCover) (r : ℝ) : Set CylinderCover :=
  {y | riemannianEDistOf (I := CylinderI) cylinderCoverMetric x y < ENNReal.ofReal r}

/-- The kernel hypotheses of the Karcher smoothing lemma: nonnegative, unit mass, radial in the
round metric, supported in the ball of radius `rho`, and supported inside the convexity radius
(encoded by the explicit geodesic-convexity hypothesis `hconv`). -/
def IsKarcherKernel (k : CylinderCover → CylinderCover → ℝ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ ≤ 1 ∧
    ContMDiff (CylinderI.prod CylinderI) 𝓘(ℝ, ℝ) ∞
      (fun p : CylinderCover × CylinderCover => k p.1 p.2) ∧
    (∀ x y, 0 ≤ k x y) ∧
    (∀ x, ∫ y, k x y ∂(riemannianVolumeMeasure (I := CylinderI) (M := CylinderCover)
      cylinderCoverMetric) = 1) ∧
    (∀ x y, k x y ≠ 0 → riemannianEDistOf (I := CylinderI) cylinderCoverMetric x y <
      ENNReal.ofReal ρ) ∧
    (∀ x y y', riemannianEDistOf (I := CylinderI) cylinderCoverMetric x y =
      riemannianEDistOf (I := CylinderI) cylinderCoverMetric x y' → k x y = k x y') ∧
    (∀ x y : CylinderCover,
      riemannianEDistOf (I := CylinderI) cylinderCoverMetric x y < ENNReal.ofReal ρ →
        ∃ γ : ℝ → CylinderCover,
          ContMDiff 𝓘(ℝ, ℝ) CylinderI ∞ γ ∧
            DifferentialGeometry.Geometry.Riemannian.Geodesic.IsGeodesic (I := CylinderI)
              cylinderCoverMetric γ ∧
            γ 0 = x ∧ γ 1 = y)

/-- `P` is a Karcher center map for the kernel `k` and metric `G`: at every `x` it minimizes
the squared-distance energy. -/
def IsKarcherCenter (G : SmoothRiemannianMetric CylinderI CylinderCover)
    (k : CylinderCover → CylinderCover → ℝ) (ρ : ℝ)
    (P : CylinderCover → CylinderCover) : Prop :=
  ∀ x : CylinderCover, ∀ q ∈ barBall x (3 * ρ),
    karcherEnergy G k x (P x) ≤ karcherEnergy G k x q

/-- Bounded geometry of `G` through order `m`, relative to the round cylinder metric: the
covariant derivatives of the metric difference through order `m` are uniformly bounded. -/
def BoundedGeometryThroughOrder (G : SmoothRiemannianMetric CylinderI CylinderCover)
    (m : ℕ) : Prop :=
  ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧
    (∀ x : CylinderCover, ∀ a : ℕ, a ≤ m →
      CheegerGromovCompactness.metricDerivNorm (I := CylinderI) a G cylinderCoverMetric
        cylinderCoverMetric x ≤ C) ∧
    (∀ x : CylinderCover, ∀ y : CylinderCover,
      riemannianEDistOf (I := CylinderI) G x y < ENNReal.ofReal r →
        ∃ γ : ℝ → CylinderCover,
          ContMDiff 𝓘(ℝ, ℝ) CylinderI ∞ γ ∧
            DifferentialGeometry.Geometry.Riemannian.Geodesic.IsGeodesic (I := CylinderI) G γ ∧
            γ 0 = x ∧ γ 1 = y)

/-- Smallness in `C^{k,beta}` on a compact subset of the cylinder cover. -/
def CkBetaSmall (K : Set CylinderCover) (k : ℕ) (β : NNReal) (δ : ℝ)
    (f : CylinderCover → ℝ) : Prop :=
  ∀ x ∈ K, ENNReal.ofReal (sec05RestScalarJetNormAt k f x) +
    eHolderNorm β (iteratedFDeriv ℝ k (fun z => f ((extChartAt CylinderI x).symm z))) ≤
      ENNReal.ofReal δ

/-- The chart-coordinate jet norm of the map `P - id` at `x`. -/
noncomputable def mapDiffJetNormAt (P : CylinderCover → CylinderCover) (k : ℕ)
    (x : CylinderCover) : ℝ :=
  sSup { ‖iteratedFDeriv ℝ r
      (fun y => extChartAt CylinderI x (P ((extChartAt CylinderI x).symm y)) - y)
      (extChartAt CylinderI x x)‖ | (r : ℕ) (_hr : r ≤ k) }

/-- The chart-coordinate `C^k` norm of `P - id` on a compact set. -/
noncomputable def mapDiffJetNormOn (K : Set CylinderCover) (k : ℕ)
    (P : CylinderCover → CylinderCover) : ℝ :=
  sSup { mapDiffJetNormAt P k x | x ∈ K }

/-- The pointwise defect `P^*G - bar g` of the Karcher map. -/
noncomputable def pullbackMetricDefect
    (G : SmoothRiemannianMetric CylinderI CylinderCover) (P : CylinderCover → CylinderCover)
    (z : CylinderCover) (v w : TangentSpace CylinderI z) : ℝ :=
  G.inner (P z) (mfderiv CylinderI CylinderI P z v) (mfderiv CylinderI CylinderI P z w) -
    cylinderCoverMetric.inner z v w

/-- Lemma `lem:karcher-smoothing` (lines 2131--2181).  Parts (a), (b), (c) of the manuscript,
for a metric `G` on the cylinder which is uniformly `C^2`-close to `bar g`, a radial smooth
probability kernel `k` of radius `ρ`, and a Karcher center map `P`. -/
def LemKarcherSmoothingStatement : Prop :=
  ∀ (G : SmoothRiemannianMetric CylinderI CylinderCover)
    (k : CylinderCover → CylinderCover → ℝ) (ρ : ℝ),
    IsKarcherKernel k ρ →
    (∀ j : ℕ, ∃ εj Cj : ℝ, 0 < εj ∧ 0 ≤ Cj ∧
      ∀ (P : CylinderCover → CylinderCover), ContMDiff CylinderI CylinderI ∞ P →
      IsKarcherCenter G k ρ P →
      ∀ x : CylinderCover,
        CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderI)
          (barBall x (3 * ρ)) (j + 2) G cylinderCoverMetric cylinderCoverMetric ≤ εj →
        mapDiffJetNormOn (barBall x (ρ / 4)) (j + 1) P ≤ Cj *
          CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderI)
            (barBall x (3 * ρ)) (j + 2) G cylinderCoverMetric cylinderCoverMetric) ∧
    (∀ m : ℕ, ∃ m' : ℕ, BoundedGeometryThroughOrder G m' →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : CylinderCover → CylinderCover),
        ContMDiff CylinderI CylinderI ∞ P → IsKarcherCenter G k ρ P →
        (∀ x : CylinderCover,
          mapDiffJetNormOn (barBall x (ρ / 4)) m P ≤ C) ∧
        (∀ x : CylinderCover, ∀ a : ℕ, a ≤ m →
          CheegerGromovCompactness.metricDerivNorm (I := CylinderI) a G
            cylinderCoverMetric cylinderCoverMetric x ≤ C) ∧
        (∀ z : CylinderCover, ∀ v w : TangentSpace CylinderI z,
          G.inner z v v ≤ 1 → G.inner z w w ≤ 1 →
            |pullbackMetricDefect G P z v w| ≤ C) ∧
        (∀ (x0 : CylinderCover) (i j : Fin (Module.finrank ℝ
            (EuclideanSpace ℝ (Fin 2) × ℝ))),
          scalarCkNormOn (barBall x0 (ρ / 4)) m
            (fun z => pullbackMetricDefect G P z
              (frameVec (I := CylinderI) x0 i z)
              (frameVec (I := CylinderI) x0 j z)) ≤ C)) ∧
    (∀ (P : CylinderCover → CylinderCover), ContMDiff CylinderI CylinderI ∞ P →
      IsKarcherCenter G k ρ P → G = cylinderCoverMetric → ∀ x, P x = x)

end Karcher

section OutwardDrift

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
  [IsManifold Sec05RestI3 ∞ M] [T2Space M] [CompactSpace M]

/-- The Euclidean norm of `nabla b`. -/
noncomputable def normGrad (g : SmoothRiemannianMetric Sec05RestI3 M) (b : M → ℝ) (x : M) : ℝ :=
  Real.sqrt (DifferentialGeometry.Geometry.Operator.normGradSqFun (I := Sec05RestI3) g b x)

/-- The boundary value `j_0 = sup_{b=L} |nabla Ric|`. -/
noncomputable def boundaryNablaRic
    (g : SmoothRiemannianMetric Sec05RestI3 M) (b : M → ℝ) (L : ℝ) : ℝ :=
  sSup (normNablaRic g '' {x : M | b x = L})

/-- The band `{L ≤ b ≤ L+D}` with its two boundary levels. -/
def IsRiemannianBand (g : SmoothRiemannianMetric Sec05RestI3 M) (b : M → ℝ) (L D : ℝ) : Prop :=
  IsCompact {x : M | L ≤ b x ∧ b x ≤ L + D} ∧
    Set.Nonempty {x : M | L ≤ b x ∧ b x ≤ L + D} ∧
    b '' {x : M | L ≤ b x ∧ b x ≤ L + D} = Set.Icc L (L + D) ∧
    frontier {x : M | L ≤ b x ∧ b x ≤ L + D} =
      {x : M | b x = L} ∪ {x : M | b x = L + D} ∧
    ContMDiff Sec05RestI3 𝓘(ℝ, ℝ) ∞ b ∧
    ∀ x ∈ {x : M | L ≤ b x ∧ b x ≤ L + D},
      DifferentialGeometry.Geometry.Operator.gradFun (I := Sec05RestI3) g b x ≠ 0

/-- Proposition `prop:outward-drift` (lines 2182--2276). -/
def PropOutwardDriftStatement : Prop :=
  ∀ (D K m : ℝ), 0 < D → 1 ≤ K → 0 < m → m < 1 →
    ∀ κ : ℝ, 0 < κ → κ < 1 / 4 →
      ∃ C L0 : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
      ∀ (c L : ℝ) (g : SmoothRiemannianMetric Sec05RestI3 M) (f b : M → ℝ),
        IsRiemannianBand (M := M) g b L D →
        (∀ x : M, b x = 2 * Real.sqrt (f x - c)) →
        (∀ x : M, L ≤ b x → b x ≤ L + D →
          m ≤ normGrad g b x ∧ normGrad g b x ≤ m⁻¹) →
        (∀ x : M, L ≤ b x → b x ≤ L + D → normRm g x + normNablaRic g x ≤ K) →
        (∀ x : M, L ≤ b x → b x ≤ L + D →
          (Finset.range 4).sum (fun j => normSolitonDefectJet g f j x) ≤ ε) →
        L0 ≤ L → ∀ x : M, L ≤ b x → b x ≤ L + D →
          normNablaRic g x ≤ C * (boundaryNablaRic g b L + ε) +
            C * Real.exp (κ * (b x ^ 2 - (L + D) ^ 2))

end OutwardDrift

section LevelCollar

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
  [IsManifold Sec05RestI3 ∞ M] [T2Space M] [CompactSpace M]

/-- The deviation `|S - (1/2)(g - n^flat otimes n^flat)|` at `x`, with
`n = grad b / |grad b|`, measured in an orthonormal frame at `x`. -/
noncomputable def normalRicciDefect (g : SmoothRiemannianMetric Sec05RestI3 M) (b : M → ℝ)
    (x : M) : ℝ :=
  let e : Fin (Module.finrank ℝ E3) → TangentSpace Sec05RestI3 x :=
    fun i => frameVec (I := Sec05RestI3) x i x
  let n := DifferentialGeometry.Geometry.Operator.gradFun (I := Sec05RestI3) g b x
  let nb : Fin (Module.finrank ℝ E3) → ℝ := fun i =>
    g.inner x n (e i) / normGrad g b x
  Real.sqrt (∑ i : Fin (Module.finrank ℝ E3), ∑ j : Fin (Module.finrank ℝ E3),
    (DifferentialGeometry.Geometry.Curvature.metricRicciAt (I := Sec05RestI3) g x
        (fun a : Fin 2 => if a = 0 then e i else e j) -
      (1 / 2) * (g.inner x (e i) (e j) - nb i * nb j)) ^ 2)

/-- The inner-level tensor smallness of `lem:level-collar-metric`:
`j_0 + ||nabla b| - 1| + |S - (1/2)(g - n^flat otimes n^flat)|` is exponentially small.  The
last term is represented by the size of the soliton defect at the inner level. -/
def InnerLevelTensorSmall
    (g : SmoothRiemannianMetric Sec05RestI3 M) (b : M → ℝ) (L C a : ℝ) : Prop :=
  boundaryNablaRic g b L +
      sSup ((fun x => |normGrad g b x - 1|) '' {x : M | b x = L}) +
      sSup (normalRicciDefect g b '' {x : M | b x = L}) ≤ C * Real.exp (-a * L)

/-- Lemma `lem:level-collar-metric` (lines 2277--2420).  The parametrization `Phi` is by
`(x,p) ∈ R × S^2` with `b (Phi (x,p)) = x`; on the inner level it is the round sphere, and the
pulled-back metric is compared with `dx^2 + g_S`. -/
def LemLevelCollarMetricStatement : Prop :=
  ∀ (g : SmoothRiemannianMetric Sec05RestI3 M) (f b : M → ℝ)
    (c D d a C : ℝ) (_ha : 0 < d) (_hd : d < D)
    (_haPos : 0 < a) (_hCPos : 0 < C),
    ∀ k : ℕ, ∃ C' : ℝ, 0 ≤ C' ∧ ∃ a' : ℝ, 0 < a' ∧ ∃ L0 : ℝ, 0 < L0 ∧
    ∀ L : ℝ, L0 ≤ L →
    IsRiemannianBand (M := M) g b L D →
    (∀ x : M, b x = 2 * Real.sqrt (f x - c)) →
    (∀ x : M, L ≤ b x → b x ≤ L + D →
      (Finset.range 4).sum (fun j => normSolitonDefectJet g f j x) ≤ C * Real.exp (-a * L)) →
    InnerLevelTensorSmall (M := M) g b L C a →
    (∀ x : M, L ≤ b x → b x ≤ L + D →
      ∀ j : ℕ, j ≤ k + 3 → normRm g x + normSolitonDefectJet g f j x ≤ C) →
    ∀ (Phi : PartialDiffeomorph CylinderI Sec05RestI3 CylinderCover M ∞),
      (∀ p : SphereTwo, ∀ x : ℝ, L ≤ x → x ≤ L + D - d →
        mfderiv 𝓘(ℝ, ℝ) Sec05RestI3 (fun t : ℝ => Phi (p, t)) x (1 : TangentSpace 𝓘(ℝ, ℝ) x) =
          (1 / normGrad g b (Phi (p, x)) ^ 2) •
            DifferentialGeometry.Geometry.Operator.gradFun (I := Sec05RestI3) g b (Phi (p, x))) →
      (∀ k' : ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧
        metricChartError (M := M) g Phi 1 (k' + 2) {z : CylinderCover | z.2 = L} ≤ Ck) →
      (∀ z : CylinderCover, L ≤ z.2 → z.2 ≤ L + D - d →
        z ∈ Phi.source ∧ b (Phi z) = z.2) →
      (∀ z w : CylinderCover, L ≤ z.2 → z.2 ≤ L + D - d →
        L ≤ w.2 → w.2 ≤ L + D - d → Phi z = Phi w → z = w) →
      (∀ p : SphereTwo,
        metricChartError (M := M) g Phi 1 0 ({(p, L)} : Set CylinderCover) ≤
          C * Real.exp (-a * L)) →
      (∀ (z : CylinderCover), L ≤ z.2 → z.2 ≤ L + D - d →
        f (Phi z) = c + z.2 ^ 2 / 4) ∧
      metricChartError (M := M) g Phi 1 k
        {z : CylinderCover | L ≤ z.2 ∧ z.2 ≤ L + D - d} ≤ C' * Real.exp (-a' * L)

end LevelCollar

/-- The model potential `bar f_c = x^2/4 + c`. -/
def cylinderPotentialWith (c : ℝ) (z : CylinderCover) : ℝ := z.2 ^ 2 / 4 + c

/-- The norm of the weighted divergence one-form `div h - (1/2) <df, h>` in the orthonormal
frame at `x`.  This is the full one-form norm, not a single contraction with `grad f`. -/
noncomputable def weightedDivergence02Cyl (g : SmoothRiemannianMetric CylinderI CylinderCover)
    (f : CylinderCover → ℝ)
    (h : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2) × ℝ)
      (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (I := CylinderI) (M := CylinderCover) ∞ 2) :
    CylinderCover → ℝ :=
  fun x => Real.sqrt (∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)),
    ((DifferentialGeometry.RicciFlow.covDiv0SField (I := CylinderI) g h x)
        (fun _ : Fin 1 => frameVec (I := CylinderI) x i x) -
      (1 / 2) * h x (fun a : Fin 2 => if a = 0 then
        DifferentialGeometry.Geometry.Operator.gradFun (I := CylinderI) g f x
        else frameVec (I := CylinderI) x i x)) ^ 2)

/-- A component of a `(0,2)` tensor on the cylinder in the product chart frame. -/
noncomputable def tensor02ComponentCyl
    (A : ∀ x : CylinderCover, Tensor0SBundle.Tensor0SSpace 2 CylinderI x)
    (x0 : CylinderCover) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)))
    (x : CylinderCover) : ℝ :=
  A x (fun a : Fin 2 => if a = 0 then frameVec (I := CylinderI) x0 i x
    else frameVec (I := CylinderI) x0 j x)

/-- Componentwise `C^{k,beta}` smallness of a `(0,2)` tensor. -/
def Tensor02CkBetaSmall (K : Set CylinderCover) (k : ℕ) (β : NNReal) (δ : ℝ)
    (A : ∀ x : CylinderCover, Tensor0SBundle.Tensor0SSpace 2 CylinderI x) : Prop :=
  ∀ x0 ∈ K, ∀ i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)),
    CkBetaSmall K k β δ (tensor02ComponentCyl A x0 i j)

section NonlinearInterior

/-- The weighted `L^2` norm of a scalar on the cylinder with respect to
`d mu = e^{-bar f} dV`. -/
noncomputable def weightedL2Norm (c : ℝ) (u : CylinderCover → ℝ) : ℝ :=
  Real.sqrt (∫ z, u z ^ 2 * Real.exp (-(z.2 ^ 2 / 4 + c))
    ∂(riemannianVolumeMeasure (I := CylinderI) (M := CylinderCover) cylinderCoverMetric))

/-- The weighted `H^1` norm `|u|_{L^2} + |nabla u|_{L^2}` on the cylinder. -/
noncomputable def weightedH1Norm (c : ℝ) (u : CylinderCover → ℝ) : ℝ :=
  weightedL2Norm c u + weightedL2Norm c
    (fun z => Real.sqrt (normGradSqFun (I := CylinderI) cylinderCoverMetric u z))

/-- The axial centering functional `B(h,chi) = 1/2 ∫ x (1/2 tr h - chi) d mu`. -/
noncomputable def axialCentering (c : ℝ) (h : CylinderCover → ℝ) (chi : CylinderCover → ℝ) : ℝ :=
  (1 / 2) * ∫ z, z.2 * ((1 / 2) * h z - chi z) *
    Real.exp (-(z.2 ^ 2 / 4 + c))
    ∂(riemannianVolumeMeasure (I := CylinderI) (M := CylinderCover) cylinderCoverMetric)

/-- The trace `h(e_i,e_i)` in the product frame at the basepoint. -/
noncomputable def traceAtBase
    (h : ∀ z : CylinderCover, Tensor0SBundle.Tensor0SSpace 2 CylinderI z)
    (z : CylinderCover) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)),
    h z (fun _ : Fin 2 => frameVec (I := CylinderI) z i z)

/-- The two nontrivial deck involutions, excluding the identity on the cover. -/
def IsDeckInvolutionKind (kind : CylinderKind) : Prop :=
  kind = CylinderKind.antipodal ∨ kind = CylinderKind.diagonal

/-- The data are invariant under one of the two nontrivial deck involutions. -/
def DataInvariantUnder (kind : CylinderKind)
    (g : SmoothRiemannianMetric CylinderI CylinderCover) (chi : CylinderCover → ℝ) : Prop :=
  (∀ (z : CylinderCover) (v w : TangentSpace CylinderI z),
    g.inner (CylinderKind.deckMap kind z)
      (mfderiv CylinderI CylinderI (CylinderKind.deckMap kind) z v)
      (mfderiv CylinderI CylinderI (CylinderKind.deckMap kind) z w) = g.inner z v w) ∧
    ∀ z, chi (CylinderKind.deckMap kind z) = chi z

/-- Proposition `prop:nonlinear-interior-slice` (lines 2421--2506), in the weighted cylinder
model.  The tensor `h` is a small metric perturbation of `bar g` supported in `D_R`; `chi` is a
small potential perturbation. -/
def PropNonlinearInteriorSliceStatement : Prop :=
  ∀ (c : ℝ) (_hc : 0 < c) (k : ℕ) (_hk : 4 ≤ k) (β : NNReal) (_hβ0 : 0 < β) (_hβ : β < 1),
    ∃ A C R0 : ℝ, 0 < C ∧ 0 < A ∧ 2 * Real.sqrt c + 2 < R0 ∧
      ∀ (δ : ℝ), 0 ≤ δ → ∀ (R : ℝ) (_hR : R0 ≤ R),
        δ ≤ C⁻¹ * R ^ (-A) →
        ∀ (g : SmoothRiemannianMetric CylinderI CylinderCover)
          (chi : CylinderCover → ℝ),
        (∀ z : CylinderCover, R < 2 * Real.sqrt (z.2 ^ 2 / 4 + c) →
          g.inner z = cylinderCoverMetric.inner z ∧ chi z = 0) →
        Tensor02CkBetaSmall {z : CylinderCover | 2 * Real.sqrt (z.2 ^ 2 / 4 + c) ≤ R}
          (k + 3) β δ (fun z => Tensor0SBundle.metricTensorField (I := CylinderI) g z -
            Tensor0SBundle.metricTensorField (I := CylinderI) cylinderCoverMetric z) →
        CkBetaSmall {z : CylinderCover | 2 * Real.sqrt (z.2 ^ 2 / 4 + c) ≤ R}
          (k + 3) β δ chi →
        ∃ phi : Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞,
          (∀ z : CylinderCover, ¬ (2 * Real.sqrt (z.2 ^ 2 / 4 + c) ≤ R - 1 / 2) →
            phi z = z) ∧
          (∀ z : CylinderCover, 2 * Real.sqrt (z.2 ^ 2 / 4 + c) ≤ R →
            2 * Real.sqrt ((phi z).2 ^ 2 / 4 + c) ≤ R) ∧
          let gStar := Diffeomorph.pullbackMetric g phi
          let hStar : Tensor0SBundle.Tensor0SField (𝕜 := ℝ)
              (E := EuclideanSpace ℝ (Fin 2) × ℝ)
              (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (I := CylinderI)
              (M := CylinderCover) ∞ 2 :=
            Tensor0SBundle.metricTensorField (I := CylinderI) gStar -
              Tensor0SBundle.metricTensorField (I := CylinderI) cylinderCoverMetric
          let chiStar : CylinderCover → ℝ := fun z =>
            cylinderPotentialWith c (phi z) + chi (phi z) - cylinderPotentialWith c z
          Tensor02CkBetaSmall {z : CylinderCover |
            2 * Real.sqrt (z.2 ^ 2 / 4 + c) ≤ R} k β (C * R ^ A * δ) (fun z => hStar z) ∧
          CkBetaSmall {z : CylinderCover | 2 * Real.sqrt (z.2 ^ 2 / 4 + c) ≤ R}
            k β (C * R ^ A * δ) (fun z => chiStar z) ∧
          axialCentering c (fun z => traceAtBase (fun y => hStar y) z) chiStar = 0 ∧
          (∀ z : CylinderCover, 2 * Real.sqrt (z.2 ^ 2 / 4 + c) ≤ R - 1 →
            weightedDivergence02Cyl cylinderCoverMetric (cylinderPotentialWith c) hStar z = 0) ∧
          weightedH1Norm c (weightedDivergence02Cyl cylinderCoverMetric
            (cylinderPotentialWith c) hStar) ≤
            C * R ^ A * δ * Real.exp (-(R - 1) ^ 2 / 8) ∧
          (∀ kind : CylinderKind, IsDeckInvolutionKind kind →
            DataInvariantUnder kind g chi →
            ∀ z : CylinderCover, phi (CylinderKind.deckMap kind z) =
              CylinderKind.deckMap kind (phi z))

end NonlinearInterior

section GaugeFamily

/-- Theorem at lines 2507--2566: a differentiable family of divergence gauges. -/
def Sec06DivergenceGaugeFamilyStatement : Prop :=
  ∀ (c : ℝ) (_hc : 0 < c) (k : ℕ) (_hk : 4 ≤ k) (β : NNReal) (_hβ0 : 0 < β) (_hβ : β < 1)
    (Rstar : ℝ) (_hR : 0 < Rstar)
    (R : ℝ → ℝ) (_hR1 : ∀ s, |R s - Rstar| ≤ 1 / 4)
    (_hRdiff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 R)
    (A C : ℝ) (_hC : 0 < C) (_hA : 0 < A)
    (g : ℝ → SmoothRiemannianMetric CylinderI CylinderCover)
    (chi : ℝ → CylinderCover → ℝ) (δ : ℝ) (_hδ : 0 ≤ δ)
    (_hsmall : δ ≤ C⁻¹ * Rstar ^ (-A))
    (_hsmallG : ∀ s, Tensor02CkBetaSmall
      {z : CylinderCover | 2 * Real.sqrt (z.2 ^ 2 / 4 + c) ≤ R s}
      (k + 4) β δ (fun z => Tensor0SBundle.metricTensorField (I := CylinderI) (g s) z -
        Tensor0SBundle.metricTensorField (I := CylinderI) cylinderCoverMetric z))
    (_hsmallChi : ∀ s, CkBetaSmall {z : CylinderCover |
      2 * Real.sqrt (z.2 ^ 2 / 4 + c) ≤ R s} (k + 4) β δ (fun z => chi s z))
    (_hdata : ∀ s, ContMDiff CylinderI 𝓘(ℝ, ℝ) ∞ (chi s))
    (_hC1chi : ∀ s z, DifferentiableAt ℝ (fun t => chi t z) s)
    (_hC1g : ∀ s z (v w : TangentSpace CylinderI z),
      DifferentiableAt ℝ (fun t => (g t).inner z v w) s),
    ∃ C' : ℝ, 0 ≤ C' ∧ ∃ w : ℝ → CylinderCover → CylinderCover,
      (∃ φ : ℝ → Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞,
        (∀ s z, w s z = φ s z) ∧
        (∀ s, ∀ z : CylinderCover,
          ¬ (2 * Real.sqrt (z.2 ^ 2 / 4 + c) ≤ R s - 1 / 2) → φ s z = z) ∧
        (∀ s, ∀ z : CylinderCover,
          2 * Real.sqrt (z.2 ^ 2 / 4 + c) ≤ R s - 1 →
            weightedDivergence02Cyl cylinderCoverMetric (cylinderPotentialWith c)
              (Tensor0SBundle.metricTensorField (I := CylinderI)
                (Diffeomorph.pullbackMetric (g s) (φ s)) -
                Tensor0SBundle.metricTensorField (I := CylinderI) cylinderCoverMetric) z = 0)) ∧
      (∀ z : CylinderCover, ContMDiff 𝓘(ℝ, ℝ) CylinderI ∞ (fun s => w s z)) ∧
      (∀ s z, ¬ (2 * Real.sqrt (z.2 ^ 2 / 4 + c) ≤ R s - 1 / 2) → w s z = z) ∧
      (∀ s z, 2 * Real.sqrt (z.2 ^ 2 / 4 + c) ≤ R s →
        2 * Real.sqrt ((w s z).2 ^ 2 / 4 + c) ≤ R s) ∧
      (∀ s : ℝ,
        CkBetaSmall {z : CylinderCover | 2 * Real.sqrt (z.2 ^ 2 / 4 + c) ≤ R s}
          (k + 2) β (C' * Rstar ^ A * (1 + |deriv R s|) * δ)
          (fun z => (riemannianEDistOf (I := CylinderI) cylinderCoverMetric (w s z) z).toReal)) ∧
      (∀ s : ℝ,
        CkBetaSmall {z : CylinderCover | 2 * Real.sqrt (z.2 ^ 2 / 4 + c) ≤ R s}
          (k + 2) β (C' * Rstar ^ A * (1 + |deriv R s|) * δ)
          (fun z => deriv (fun t => (riemannianEDistOf (I := CylinderI)
            cylinderCoverMetric (w t z) z).toReal) s)) ∧
      (∀ s : ℝ, Tensor02CkBetaSmall
        {z : CylinderCover | 2 * Real.sqrt (z.2 ^ 2 / 4 + c) ≤ R s}
        (k + 2) β (C' * Rstar ^ A * (1 + |deriv R s|) * δ)
        (fun z => Tensor0SBundle.metricTensorField (I := CylinderI) (g s) z -
          Tensor0SBundle.metricTensorField (I := CylinderI) cylinderCoverMetric z))

end GaugeFamily

end GenericTypeI
