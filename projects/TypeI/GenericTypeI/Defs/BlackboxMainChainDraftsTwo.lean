/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DGExt.Geometry.Flow.RicciFlow.MetricFlow.Tangent
public import DGExt.Geometry.Flow.RicciFlow.Entropy.Nash.Defs
public import GenericTypeI.Defs.TerminalKernels
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness.Defs
public import DifferentialGeometry.Topology.Manifold.Orientation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedMaps
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientKappaFixedCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedVolumeNormalization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Defs
public import DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.Defs
public import DifferentialGeometry.Geometry.Metric.Pullback.Basic
public import DifferentialGeometry.Geometry.Metric.RoundCylinder
public import DifferentialGeometry.Geometry.Metric.IntrinsicInjectivityRadius
public import DifferentialGeometry.Geometry.Metric.ProjectiveSpace
public import DifferentialGeometry.Geometry.Measure.RoundCylinderBallVolume
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Path

/-!
# Draft statement definitions for remaining main-chain external citations (part 2)

This file contains `def ...Statement : Prop` drafts (no `axiom`, no `sorry`) for

4. S. Brendle, *Ancient solutions to the Ricci flow in dimension 3*, Acta Math. 225 (2020),
   1--102; arXiv:1811.02559v3, Proposition 3.1 (cylindrical blow-down).
5. H. Bray, S. Brendle, M. Eichmair, A. Neves, *Area-minimizing projective planes in
   three-manifolds*, Comm. Pure Appl. Math. 63 (2010), 1237--1247; arXiv:0909.1665v2,
   Corollary 4, Propositions 5--7, the proof of Corollary 8, and Lemma 9.
6. B. Kleiner, J. Lott, *Notes on Perelman's papers*, Geom. Topol. 12 (2008), rev. 2013;
   arXiv:math/0605667v5, Theorems 13.3, 26.2, 52.7, Corollary 40.1, Lemmas 52.10 and 59.4,
   Theorem A.7.
7. P.-Y. Chan, Z. Ma, Y. Zhang, arXiv:2106.06904v1, Theorem 1.1, Corollary 1.2, Theorems
   B.1--B.2; Y. Zhang, arXiv:1705.07240v2, Proposition 4.1 (`No_loss_of_entropy`).

The exact source text, locators and formalization boundary are in `the project notes`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Soliton
open scoped ENNReal NNReal Topology Manifold ContDiff

namespace GenericTypeI.BlackboxDrafts

universe u uE uH

/-! ### 4. Brendle, cylindrical blow-down of the Bryant soliton -/

/-- The Bryant model manifold `R^3`. -/
abbrev BryantModel : Type := EuclideanSpace ℝ (Fin 3)

/-- A pointed ancient κ-solution structure on the Bryant model `R^3`. -/
def bryantPointedFlow
    {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓡 3) (M := BryantModel) D)
    (hS : IsSolutionOn S) (q : BryantModel) : PointedFlowData (𝓡 3) D where
  M := BryantModel
  topology := inferInstance
  charted := inferInstance
  smooth := inferInstance
  sigmaCompact := inferInstance
  t2 := inferInstance
  t2TangentBundle := inferInstance
  basepoint := q
  S := S
  isSolution := hS

/-- A basepoint of the unit sphere `S^2 ⊂ R^3`. -/
def sphereBasePoint : Metric.sphere (0 : BryantModel) 1 :=
  ⟨EuclideanSpace.single (0 : Fin 3) 1, by
    rw [Metric.mem_sphere, dist_eq_norm]
    simp⟩

/-- A pointed Riemannian manifold on the model `R^3` is isometric to the round cylinder
`S^2 × R` of radius `sqrt 2`, with the prescribed basepoint.  This is the conclusion
"converge to a cylinder of radius `sqrt 2`" without forcing the cylinder's product manifold
to carry the same model-with-corners as `R^3`: the isometry is exhibited explicitly. -/
def IsIsometricToRoundCylinder (L : PointedRiemannianManifold (𝓡 3)) : Prop :=
  letI : TopologicalSpace L.M := L.topology
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.M := L.charted
  letI : IsManifold (𝓡 3) ∞ L.M := L.smooth
  letI : SigmaCompactSpace L.M := L.sigmaCompact
  letI : T2Space L.M := L.t2
  ∃ e : L.M ≃ₘ⟮𝓡 3, (𝓡 2).prod 𝓘(ℝ, ℝ)⟯
      (Metric.sphere (0 : BryantModel) 1 × ℝ),
    e L.basepoint = (sphereBasePoint, 0) ∧
      ∀ (x : L.M) (v w : TangentSpace (𝓡 3) x),
        L.metric.inner x v w =
          (roundCylinderMetric (E := BryantModel) (n := 2)).inner (e x)
            (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (e : L.M → _) x v)
            (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (e : L.M → _) x w)

/-- The parabolic rescaling `(M, (-t)^{-1/2} g(t), q)` of a flow at a negative time `t`. -/
def rescaledAt (F : PointedFlowData (𝓡 3) (RealTimeInterval.infiniteClosed 0 0 le_rfl))
    (q : F.M) (t : ℝ) (ht : t < 0) : PointedRiemannianManifold (𝓡 3) :=
  letI : TopologicalSpace F.M := F.topology
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) F.M := F.charted
  letI : IsManifold (𝓡 3) ∞ F.M := F.smooth
  letI : IsManifold (𝓡 3) 1 F.M :=
    IsManifold.of_le (I := 𝓡 3) (M := F.M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  letI : SigmaCompactSpace F.M := F.sigmaCompact
  letI : T2Space F.M := F.t2
  { M := F.M
    topology := F.topology
    charted := F.charted
    smooth := F.smooth
    sigmaCompact := F.sigmaCompact
    t2 := F.t2
    t2TangentBundle := F.t2TangentBundle
    basepoint := q
    metric := scaleMetric (I := 𝓡 3) ((-t) ^ (-(1 : ℝ) / 2))
      (Real.rpow_pos_of_pos (by linarith) _) (F.S.family.metric t) }

/-- The rescaled sequence in Brendle Proposition 3.1. -/
def bryantRescaledSeq
    (F : PointedFlowData (𝓡 3) (RealTimeInterval.infiniteClosed 0 0 le_rfl))
    (q : F.M) (tseq : ℕ → ℝ) (hneg : ∀ k : ℕ, tseq k < 0) :
    PointedRiemannianSeq (𝓡 3) where
  obj := fun k => rescaledAt F q (tseq k) (hneg k)

/-- Rotational symmetry of a pointed three-dimensional flow: after identifying the underlying
manifold with `R^3` by a diffeomorphism, every time slice is rotationally symmetric. -/
def IsRotationallySymmetricFlow
    {D : RealTimeInterval} (F : PointedFlowData (𝓡 3) D) : Prop :=
  letI : TopologicalSpace F.M := F.topology
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) F.M := F.charted
  letI : IsManifold (𝓡 3) ∞ F.M := F.smooth
  letI : SigmaCompactSpace F.M := F.sigmaCompact
  letI : T2Space F.M := F.t2
  ∃ e : F.M ≃ₘ⟮𝓡 3, 𝓡 3⟯ BryantModel,
    ∀ t ∈ D.carrier, IsRotationallySymmetric
      (Diffeomorph.pullbackMetric (F.S.base.metric t) e.symm)

/-- **Brendle Proposition 3.1** (draft).  S. Brendle, *Ancient solutions to the Ricci flow in
dimension 3*, Acta Math. 225 (2020) 1--102; arXiv:1811.02559v3, Proposition 3.1
(`asymptotic.shrinking.soliton`, `main.tex:413--416`).

Let `(M,g(t))` be a three-dimensional ancient κ-solution which is noncompact, has positive
sectional curvature and is rotationally symmetric, and let `q ∈ M` satisfy
`sup_{t≤0} (-t) R(q,t) ≤ 100`.  Then the parabolic dilations around `q` by `(-t)^{-1/2}`
converge in the Cheeger--Gromov sense to the round cylinder of radius `sqrt 2`.

The statement is made on the Bryant model `M = R^3` (the case used in the main chain:
rotational symmetry and positive curvature identify the noncompact solution with `R^3`); the
limit is a pointed Riemannian manifold isometric to `S^2 × R` with the round radius-`sqrt 2`
cylinder metric, not a pre-existing cylinder object with a different model-with-corners. -/
def BrendleProp3_1Statement : Prop :=
  ∀ (F : PointedFlowData.{u, 0, 0} (𝓡 3)
      (RealTimeInterval.infiniteClosed 0 0 le_rfl)) (κ : ℝ),
    letI : TopologicalSpace F.M := F.topology
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) F.M := F.charted
    letI : IsManifold (𝓡 3) ∞ F.M := F.smooth
    letI : SigmaCompactSpace F.M := F.sigmaCompact
    letI : T2Space F.M := F.t2
    IsAncientKappaSolution κ F →
    (∀ t ∈ (RealTimeInterval.infiniteClosed 0 0 le_rfl).carrier, t ≤ 0 →
      ∀ (x : F.M) (v w : TangentSpace (𝓡 3) x),
      LinearIndependent ℝ ![v, w] → 0 < sectionalCurvature (F.S.base.metric t) x v w) →
    IsRotationallySymmetricFlow F →
    (q : F.M) →
    (∀ t : ℝ, t ≤ 0 → (-t) * F.S.scalar t q ≤ 100) →
    ∀ (tseq : ℕ → ℝ), Tendsto tseq atTop atBot → (_hneg : ∀ k : ℕ, tseq k < 0) →
    ∃ (L : PointedRiemannianManifold (𝓡 3))
      (Φ : PointedRiemannianConvergenceMaps
        (X := bryantRescaledSeq F q tseq _hneg) (L := L) id),
      Nonempty (PointedRiemannianConverges
        (X := bryantRescaledSeq F q tseq _hneg) (L := L) id Φ) ∧
      IsIsometricToRoundCylinder L

/-! ### 5. Bray--Brendle--Eichmair--Neves, area-minimizing projective planes -/

/-- The real projective plane, as the DG smooth manifold `RealProjectiveSpace R^3`. -/
abbrev ProjectivePlane : Type := RealProjectiveSpace (EuclideanSpace ℝ (Fin 3))

/-- An embedded projective plane in a Riemannian three-manifold.  The map `iota` is a smooth
embedding of `RP^2`; this is exactly the source's `Σ ∈ 𝓕` (BBEN, lines 30--38). -/
structure EmbeddedProjectivePlane (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 3) M) where
  /-- The embedding `RP^2 → M`. -/
  iota : ProjectivePlane → M
  /-- It is a smooth embedding. -/
  embedding : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ iota

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M]
  [SigmaCompactSpace M] [T2Space M] [T3Space M] [CompactSpace M]
  [BoundarylessManifold (𝓡 3) M]

/-- The pullback of the ambient metric to the parameter surface `RP^2` along the embedding. -/
noncomputable def pullbackSurfaceMetric (g : SmoothRiemannianMetric (𝓡 3) M)
    (S : EmbeddedProjectivePlane M g) : SmoothRiemannianMetric (𝓡 2) ProjectivePlane :=
  SmoothRiemannianMetric.pullback (I := 𝓡 2) (J := 𝓡 3) g S.iota
    S.embedding.isImmersion.contMDiff
    (fun x => S.embedding.isImmersion.mfderiv_injective (by decide) x)

omit [IsManifold (𝓡 3) 1 M] [SigmaCompactSpace M] [T2Space M] [T3Space M] [CompactSpace M]
  [BoundarylessManifold (𝓡 3) M] in
/-- The embedding is a Riemannian isometric immersion for the pullback metric. -/
theorem pullbackSurfaceImmersion (g : SmoothRiemannianMetric (𝓡 3) M)
    (S : EmbeddedProjectivePlane M g) :
    IsRiemannianIsometricImmersion (pullbackSurfaceMetric (M := M) g S) g S.iota where
  isImmersion := S.embedding.isImmersion
  inner_map := by
    intro x u v
    exact (SmoothRiemannianMetric.pullback_inner g S.iota _ _ x u v).symm

/-- The squared norm `|II|^2` of the second fundamental form of the embedded projective plane,
computed with an orthonormal basis of the pullback metric. -/
noncomputable def secondFundamentalNormSq (g : SmoothRiemannianMetric (𝓡 3) M)
    (S : EmbeddedProjectivePlane M g) (x : ProjectivePlane) : ℝ :=
  let gN := pullbackSurfaceMetric (M := M) g S
  let h := pullbackSurfaceImmersion (M := M) g S
  letI : InnerProductSpace.Core ℝ (TangentSpace (𝓡 2) x) := gN.toRiemannianMetric.toCore x
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  letI : NormedAddCommGroup (TangentSpace (𝓡 2) x) :=
    InnerProductSpace.Core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ (TangentSpace (𝓡 2) x) :=
    InnerProductSpace.ofCore (gN.toRiemannianMetric.toCore x).toCore
  let e := stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) x)
  ∑ i, ∑ j, g.inner (S.iota x)
    (h.secondFundamentalFormAt x (e i) (e j))
    (h.secondFundamentalFormAt x (e i) (e j))

/-- The normal Ricci curvature `Ric_g(ν,ν)` for a unit normal `ν`; for a codimension-one
surface it is independent of the choice of unit normal, so the definition uses any nonzero
normal vector and normalizes. -/
noncomputable def normalRicci (g : SmoothRiemannianMetric (𝓡 3) M)
    (S : EmbeddedProjectivePlane M g) (x : ProjectivePlane) : ℝ := by
  classical
  exact if h : ∃ ν : Submanifold.normalSpaceAt (𝓡 2) g S.iota x, ν ≠ 0 then
    let ν := Classical.choose h
    ricciTensor (I := 𝓡 3) g (S.iota x) (ν : TangentSpace (𝓡 3) (S.iota x))
      (ν : TangentSpace (𝓡 3) (S.iota x)) /
      g.inner (S.iota x) (ν : TangentSpace (𝓡 3) (S.iota x))
        (ν : TangentSpace (𝓡 3) (S.iota x))
  else 0

/-- The Riemannian surface integral against the pullback area measure. -/
noncomputable def surfaceIntegral (g : SmoothRiemannianMetric (𝓡 3) M)
    (S : EmbeddedProjectivePlane M g) (f : ProjectivePlane → ℝ) : ℝ :=
  letI : MeasurableSpace ProjectivePlane := borel ProjectivePlane
  letI : BorelSpace ProjectivePlane := ⟨rfl⟩
  ∫ x : ProjectivePlane, f x
    ∂(riemannianVolumeMeasure (𝓡 2) ProjectivePlane (pullbackSurfaceMetric (M := M) g S))

/-- The Riemannian area of an embedded projective plane, defined as the integral of `1` against
the pullback area measure (equivalently the Riemannian volume of the parameter surface with the
pullback metric). -/
noncomputable def surfaceArea (g : SmoothRiemannianMetric (𝓡 3) M)
    (S : EmbeddedProjectivePlane M g) : ℝ :=
  surfaceIntegral (M := M) g S (fun _ => 1)

/-- The least area `𝓐(M,g) = inf {area(Σ) : Σ ∈ 𝓕}` of BBEN, eq. (1.1), lines 38--40. -/
noncomputable def leastArea (g : SmoothRiemannianMetric (𝓡 3) M) : ℝ :=
  sInf (Set.range (fun S : EmbeddedProjectivePlane M g => surfaceArea (M := M) g S))

/-- A Lipschitz closed loop.  The source's systole is over all non-contractible loops; the
length of a finite-length loop is unchanged by Lipschitz reparametrization, so Lipschitz loops
are the natural class for which the length integral is defined without a smoothness
assumption. -/
structure LipschitzClosedLoop (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T3Space M] (g : SmoothRiemannianMetric (𝓡 3) M) where
  /-- The continuous loop. -/
  γ : C(unitInterval, M)
  /-- Lipschitz regularity of the loop as a map on `[0,1]`. -/
  lipschitz : letI : EMetricSpace M := inducedEMetricSpace (I := 𝓡 3) g
    ∃ K : ℝ≥0, LipschitzWith K (fun t : ℝ => γ (Set.projIcc 0 1 zero_le_one t))
  /-- Closedness. -/
  closed : γ (0 : unitInterval) = γ (1 : unitInterval)

/-- The length of a smooth closed loop, using the Riemannian metric `g` and the genuine
derivative of the smooth loop. -/
noncomputable def loopLength (g : SmoothRiemannianMetric (𝓡 3) M)
    (γ : LipschitzClosedLoop M g) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    Real.sqrt (g.inner (γ.γ (Set.projIcc 0 1 zero_le_one t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
        (fun s : ℝ => γ.γ (Set.projIcc 0 1 zero_le_one s)) t 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
        (fun s : ℝ => γ.γ (Set.projIcc 0 1 zero_le_one s)) t 1))

/-- The systole `sys(M,g)`: the infimum of lengths of non-contractible smooth closed loops
(BBEN, eq. (1.2), lines 41--45). -/
noncomputable def systole (g : SmoothRiemannianMetric (𝓡 3) M) : ℝ :=
  sInf {L : ℝ | ∃ γ : LipschitzClosedLoop M g,
    ¬ Path.Homotopic (Path.mk γ.γ rfl γ.closed.symm) (Path.refl (γ.γ (0 : unitInterval))) ∧
      L = loopLength (M := M) g γ}

/-- **BBEN Corollary 4** (draft).  H. Bray, S. Brendle, M. Eichmair, A. Neves,
*Area-minimizing projective planes in three-manifolds*, Comm. Pure Appl. Math. 63 (2010),
1237--1247; arXiv:0909.1665v2, Corollary 4 (`A.sys`, `main.tex:103--106`):

If `M` is a compact three-manifold containing an embedded projective plane, then
`𝓐(M,g) ≥ (2/π) sys(M,g)^2 > 0`. -/
def BBENCor4Statement : Prop :=
  ∀ (g : SmoothRiemannianMetric (𝓡 3) M),
    Nonempty (EmbeddedProjectivePlane M g) →
      (2 / Real.pi) * (systole (M := M) g) ^ 2 ≤ leastArea (M := M) g ∧
        0 < systole (M := M) g

/-- **BBEN Proposition 5** (draft).  The infimum defining `𝓐(M,g)` is attained by an embedded
projective plane (arXiv:0909.1665v2, Proposition 5, `existence.of.minimizer`,
`main.tex:117--120`). -/
def BBENProp5Statement : Prop :=
  ∀ (g : SmoothRiemannianMetric (𝓡 3) M),
    Nonempty (EmbeddedProjectivePlane M g) →
      ∃ S : EmbeddedProjectivePlane M g,
        surfaceArea (M := M) g S = leastArea (M := M) g

/-- **BBEN Proposition 6** (draft).  For a minimizing embedded projective plane,
`∫_Σ (Ric_g(ν,ν) + |II|^2) dA ≤ 4π` (arXiv:0909.1665v2, Proposition 6, `stability`,
`main.tex:150--153`). -/
def BBENProp6Statement : Prop :=
  ∀ (g : SmoothRiemannianMetric (𝓡 3) M) (S : EmbeddedProjectivePlane M g),
    surfaceArea (M := M) g S = leastArea (M := M) g →
      surfaceIntegral (M := M) g S
        (fun x => normalRicci (M := M) g S x + secondFundamentalNormSq (M := M) g S x) ≤
        4 * Real.pi

/-- **BBEN Proposition 7** (draft).  For an arbitrary embedded projective plane,
`∫_Σ (R_g - 2 Ric_g(ν,ν) - |II|^2) dA ≤ 4π` (arXiv:0909.1665v2, Proposition 7,
`gauss.bonnet`, `main.tex:177--180`). -/
def BBENProp7Statement : Prop :=
  ∀ (g : SmoothRiemannianMetric (𝓡 3) M) (S : EmbeddedProjectivePlane M g),
    surfaceIntegral (M := M) g S
      (fun x => metricScalarAt (I := 𝓡 3) g (S.iota x) -
        2 * normalRicci (M := M) g S x - secondFundamentalNormSq (M := M) g S x) ≤
      4 * Real.pi

/-- **BBEN proof of Corollary 8** (draft).  For a minimizing embedded projective plane,
`∫_Σ (R_g + |II|^2) dA ≤ 12π` (arXiv:0909.1665v2, proof of Corollary 8,
`main.tex:190--205`). -/
def BBENCor8ProofStatement : Prop :=
  ∀ (g : SmoothRiemannianMetric (𝓡 3) M) (S : EmbeddedProjectivePlane M g),
    surfaceArea (M := M) g S = leastArea (M := M) g →
      surfaceIntegral (M := M) g S
        (fun x => metricScalarAt (I := 𝓡 3) g (S.iota x) +
          secondFundamentalNormSq (M := M) g S x) ≤ 12 * Real.pi

/-- **BBEN Lemma 9** (draft).  For a smooth Ricci flow `g(t)` on `M`, the least area
`t ↦ 𝓐(M,g(t))` is locally Lipschitz (arXiv:0909.1665v2, Lemma 9,
`main.tex:215--218`).  The statement is local on a compact time interval `[0,T]`. -/
def BBENLemma9Statement : Prop :=
  ∀ (T : ℝ) (hT : 0 ≤ T)
    (S : SolutionOn (I := 𝓡 3) (M := M) (RealTimeInterval.closed 0 T hT))
    (_hS : IsSolutionOn S),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T,
      |leastArea (M := M) (S.base.metric t) - leastArea (M := M) (S.base.metric s)| ≤
        C * |t - s|

omit [SigmaCompactSpace M] [T2Space M] [T3Space M] [CompactSpace M]
  [IsManifold (𝓡 3) 1 M] [BoundarylessManifold (𝓡 3) M] in
/-- Sanity: the area of an embedded projective plane is nonnegative. -/
theorem surfaceArea_nonneg (g : SmoothRiemannianMetric (𝓡 3) M)
    (S : EmbeddedProjectivePlane M g) : 0 ≤ surfaceArea (M := M) g S := by
  unfold surfaceArea surfaceIntegral
  apply integral_nonneg
  intro x
  norm_num

omit [SigmaCompactSpace M] [T2Space M] [T3Space M] [CompactSpace M]
  [IsManifold (𝓡 3) 1 M] [BoundarylessManifold (𝓡 3) M] in
/-- Sanity: `leastArea` is a lower bound for the area of every embedded projective plane. -/
theorem leastArea_le_surfaceArea (g : SmoothRiemannianMetric (𝓡 3) M)
    (S : EmbeddedProjectivePlane M g) :
    leastArea (M := M) g ≤ surfaceArea (M := M) g S := by
  apply csInf_le
  · exact ⟨0, by rintro a ⟨S, rfl⟩; exact surfaceArea_nonneg (M := M) g S⟩
  · exact ⟨S, rfl⟩

omit [SigmaCompactSpace M] [T2Space M] [T3Space M] [CompactSpace M]
  [IsManifold (𝓡 3) 1 M] [BoundarylessManifold (𝓡 3) M] in
/-- The area is the Riemannian area of the pullback metric by definition. -/
theorem surfaceArea_eq_riemannianArea (g : SmoothRiemannianMetric (𝓡 3) M)
    (S : EmbeddedProjectivePlane M g) :
    surfaceArea (M := M) g S =
      (riemannianVolumeMeasure (𝓡 2) ProjectivePlane
        (pullbackSurfaceMetric (M := M) g S) Set.univ).toReal := by
  unfold surfaceArea surfaceIntegral
  rw [integral_const]
  simp [Measure.real]

/-! ### 6. Kleiner--Lott, noncollapsing, canonical neighborhoods, and derivative bounds -/

/-- The squared norm of the Riemann curvature of a solution at `(t,x)`. -/
noncomputable def solutionRmNormSq
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓡 3) (M := M) D)
    (t : ℝ) (x : M) : ℝ :=
  Tensor0SBundle.normSq0S (I := 𝓡 3) (S.base.metric t) x 4 (S.base.rm04 t x)

/-- The squared Riemann curvature norm for a solution in dimension `n`. -/
noncomputable def solutionRmNormSqN {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M]
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓡 n) (M := M) D)
    (t : ℝ) (x : M) : ℝ :=
  Tensor0SBundle.normSq0S (I := 𝓡 n) (S.base.metric t) x 4 (S.base.rm04 t x)

/-- KL's `Φ`-almost nonnegative curvature (Definition 52.1, PDF p. 113): the curvature
operator is bounded below by `-Φ(R)` in the sense that every curvature-operator matrix element
on every finite family of tangent vectors is nonnegative. -/
def PhiAlmostNonnegative
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓡 3) (M := M) D)
    (Phi : ℝ → ℝ) : Prop :=
  ∀ (t : ℝ) (x : M) (n : ℕ) (c : Fin n → ℝ)
    (v w : Fin n → TangentSpace (𝓡 3) x),
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j *
      (S.base.rm04 t x (vec4 (I := 𝓡 3) (v i) (w i) (w j) (v j)) +
        Phi (S.scalar t x) *
          ((S.base.metric t).inner x (v i) (v j) *
              (S.base.metric t).inner x (w i) (w j) -
            (S.base.metric t).inner x (v i) (w j) *
              (S.base.metric t).inner x (w i) (v j)))

/-- Locally collapsing at `T` in the sense of KL Theorem 13.3 / Perelman §4:
there are times `t_k → T`, points `p_k` and radii `r_k > 0` with `|Rm| ≤ r_k^{-2}` on
`B(p_k,r_k)` and volume ratio `r_k^{-3} Vol(B(p_k,r_k)) → 0`. -/
def LocallyCollapsingAt
    (T : ℝ) (hT : 0 < T)
    (S : SolutionOn (I := 𝓡 3) (M := M)
      (RealTimeInterval.closedOpen 0 T hT)) : Prop :=
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  ∃ (t : ℕ → ℝ) (p : ℕ → M) (r : ℕ → ℝ),
    Tendsto t atTop (𝓝 T) ∧ (∀ k : ℕ, t k ∈ Set.Ioo 0 T) ∧
      (∀ k : ℕ, 0 < r k) ∧
      (∃ C : ℝ, ∀ k : ℕ, r k ≤ C) ∧
      (∃ C : ℝ, ∀ k : ℕ, (r k) ^ 2 / t k ≤ C) ∧
      (∀ (k : ℕ) (x : M),
        riemannianEDistOf (I := 𝓡 3) (S.base.metric (t k)) (p k) x ≤
          ENNReal.ofReal (r k) →
          solutionRmNormSq (M := M) S (t k) x ≤ 1 / (r k) ^ 4) ∧
      Tendsto (fun k : ℕ =>
        ((riemannianVolumeMeasure (I := 𝓡 3) (M := M) (S.base.metric (t k))
            (riemannianBallOf (I := 𝓡 3) (S.base.metric (t k)) (p k) (r k))).toReal) /
          (r k) ^ 3) atTop (𝓝 0)

/-- **KL Theorem 13.3** (draft): if `M` is closed and `T < ∞`, a Ricci flow on `[0,T)` is not
locally collapsing at `T`.  B. Kleiner, J. Lott, *Notes on Perelman's papers*, Geom. Topol. 12
(2008), rev. 2013, Theorem 13.3 (PDF p. 37). -/
def KLThm13_3Statement : Prop :=
  ∀ (T : ℝ) (hT : 0 < T)
    (S : SolutionOn (I := 𝓡 3) (M := M)
      (RealTimeInterval.closedOpen 0 T hT)),
    IsSolutionOn S → ¬ LocallyCollapsingAt (M := M) T hT S

/-- **KL Theorem 26.2** (draft): uniform noncollapsing from an initial curvature bound and a
positive initial injectivity radius.  B. Kleiner, J. Lott, *Notes on Perelman's papers*,
Geom. Topol. 12 (2008), rev. 2013, Theorem 26.2 (PDF p. 59). -/
def KLThm26_2Statement : Prop :=
  ∀ (n : ℕ) (_C T : ℝ) (α K c : ℝ),
    (hn : 2 ≤ n) → 0 < T → 0 < α → 0 < K → 0 < c →
      letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
        ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
      ∃ κ : ℝ → ℝ,
        (∀ T' : ℝ, 0 < T' → 0 < κ T') ∧
        (∀ T1 T2 : ℝ, 0 < T1 → T1 ≤ T2 → κ T2 ≤ κ T1) ∧
        ∀ (M : Type u) [TopologicalSpace M]
          [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
          [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) 1 M]
          [SigmaCompactSpace M] [T2Space M] [T3Space M]
          [BoundarylessManifold (𝓡 n) M]
          (hT : 0 < T)
          (S : SolutionOn (I := 𝓡 n) (M := M)
            (RealTimeInterval.closedOpen 0 T hT))
          (_hS : IsSolutionOn S)
          (_hcurv : ∀ x : M, solutionRmNormSqN (M := M) S 0 x ≤ K ^ 2)
          (_hcomplete : RiemannianMetricComplete (I := 𝓡 n) (S.base.metric 0))
          (_hinj : ∀ x : M, ENNReal.ofReal c ≤
            DifferentialGeometry.Geometry.Riemannian.intrinsicInjectivityRadiusOf
              (I := 𝓡 n) (S.base.metric 0) _hcomplete x),
          ParabolicallyKappaNoncollapsedBelowScale (I := 𝓡 n) S (κ T) α

/-- KL's class of pinching functions `Φ` (Definition 52.1, PDF p. 113): positive,
nondecreasing, smooth on `(0,∞)`, with `Φ(s)/s` decreasing to `0` as `s → ∞`. -/
def IsKLPhi (Phi : ℝ → ℝ) : Prop :=
  (∀ s : ℝ, 0 < Phi s) ∧
  Monotone Phi ∧
  (∀ s : ℝ, 0 < s → ContDiffAt ℝ ∞ Phi s) ∧
  Tendsto (fun s : ℝ => Phi s / s) atTop (𝓝 0) ∧
  (∀ s t : ℝ, 0 < s → s ≤ t → Phi t / t ≤ Phi s / s)

/-- **KL Theorem 52.7** (draft): canonical neighborhoods at high scalar curvature.
B. Kleiner, J. Lott, *Notes on Perelman's papers*, Geom. Topol. 12 (2008), rev. 2013,
Theorem 52.7 (PDF p. 113).  The conclusion is `KappaModelWitness`, which records an
`ε`-close pointed κ-solution model on the parabolic ball. -/
def KLThm52_7Statement : Prop :=
  ∀ (ε κ ρ : ℝ), 0 < ε → ε < 1 → 0 < κ → 0 < ρ →
    ∀ (Phi : ℝ → ℝ), IsKLPhi Phi →
      ∃ r0 : ℝ, 0 < r0 ∧
        ∀ (T : ℝ) (_hT : 1 ≤ T)
          (S : SolutionOn (I := 𝓡 3) (M := M)
            (RealTimeInterval.closed 0 T (by linarith : 0 ≤ T)))
          (_hS : IsSolutionOn S)
          (_hcomplete : ∀ t ∈ Set.Icc 0 T, RiemannianMetricComplete (I := 𝓡 3)
            (S.base.metric t))
          (_hSecBounded : ∀ a b : ℝ, a ≤ b →
            ∃ C : ℝ, ∀ t ∈ Set.Icc a b ∩ Set.Icc 0 T, ∀ x : M,
              solutionRmNormSq (M := M) S t x ≤ C)
          (_hPhi : PhiAlmostNonnegative (M := M) S Phi)
          (_hnc : ParabolicallyKappaNoncollapsedBelowScale (I := 𝓡 3) S κ ρ)
          (x0 : M) (t0 : ℝ) (_ht0 : 1 ≤ t0) (_ht0T : t0 ≤ T)
          (_hQ : 1 / r0 ^ 2 ≤ S.scalar t0 x0),
          Nonempty (KappaModelWitness (I := 𝓡 3) ε κ S x0 t0)

/-- **KL Corollary 40.1** (draft): the only oriented two-dimensional κ-solution is the
shrinking round two-sphere.  B. Kleiner, J. Lott, *Notes on Perelman's papers*,
Geom. Topol. 12 (2008), rev. 2013, Corollary 40.1 (PDF p. 87). -/
def IsRoundTwoSphereUpToScale
    {D : RealTimeInterval} (F : PointedFlowData.{u, 0, 0} (𝓡 2) D) : Prop :=
  letI : TopologicalSpace F.M := F.topology
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F.M := F.charted
  letI : IsManifold (𝓡 2) ∞ F.M := F.smooth
  letI : IsManifold (𝓡 2) 1 F.M :=
    IsManifold.of_le (I := 𝓡 2) (M := F.M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  letI : SigmaCompactSpace F.M := F.sigmaCompact
  letI : T2Space F.M := F.t2
  ∃ c : ℝ, 0 < c ∧
    ∃ e : F.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ t ∈ D.carrier, t < 0 → ∀ (x : F.M) (v w : TangentSpace (𝓡 2) x),
        (F.S.base.metric t).inner x v w =
          c * (-t) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner (e x)
            (mfderiv (𝓡 2) (𝓡 2) (e : F.M → _) x v)
            (mfderiv (𝓡 2) (𝓡 2) (e : F.M → _) x w)

def KLCor40_1Statement : Prop :=
  ∀ (κ : ℝ) (D : RealTimeInterval)
    (F : PointedFlowData.{u, 0, 0} (𝓡 2) D),
    IsAncientKappaSolution κ F → IsRoundTwoSphereUpToScale F

/-- **KL Lemma 52.10** (draft): scale-invariant gradient and time-derivative bounds for the
scalar curvature near a canonical neighborhood.  B. Kleiner, J. Lott, *Notes on Perelman's
papers*, Geom. Topol. 12 (2008), rev. 2013, Lemma 52.10 (PDF p. 116). -/
def KL52_10Statement : Prop :=
  ∀ (κ : ℝ), 0 < κ →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ε : ℝ), 0 < ε →
        ∀ (T : ℝ) (hT : 0 < T)
          (S : SolutionOn (I := 𝓡 3) (M := M)
            (RealTimeInterval.closedOpen 0 T hT))
          (_hS : IsSolutionOn S) (x : M) (t : ℝ),
          t ∈ Set.Ioo 0 T → 0 < S.scalar t x →
            Nonempty (KappaModelWitness (I := 𝓡 3) ε κ S x t) →
              Real.sqrt ((S.base.metric t).inner x
                (gradFun (I := 𝓡 3) (S.base.metric t)
                  (fun y : M => (S.scalar t y) ^ (-(1 : ℝ) / 2)) x)
                (gradFun (I := 𝓡 3) (S.base.metric t)
                  (fun y : M => (S.scalar t y) ^ (-(1 : ℝ) / 2)) x)) ≤ C ∧
              |deriv (fun s : ℝ => (S.scalar s x)⁻¹) t| ≤ C

/-- **KL Lemma 59.4** (draft): universal derivative bounds on every ancient κ-solution.
B. Kleiner, J. Lott, *Notes on Perelman's papers*, Geom. Topol. 12 (2008), rev. 2013,
Lemma 59.4 (PDF p. 140). -/
def KL59_4Statement : Prop :=
  ∃ η : ℝ, 0 < η ∧
    ∀ (κ : ℝ) (D : RealTimeInterval) (F : PointedFlowData.{u, 0, 0} (𝓡 3) D),
      IsAncientKappaSolution κ F →
        letI : TopologicalSpace F.M := F.topology
        letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) F.M := F.charted
        letI : IsManifold (𝓡 3) ∞ F.M := F.smooth
        letI : IsManifold (𝓡 3) 1 F.M :=
          IsManifold.of_le (I := 𝓡 3) (M := F.M) (n := (∞ : WithTop ℕ∞))
            (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
        letI : SigmaCompactSpace F.M := F.sigmaCompact
        letI : T2Space F.M := F.t2
        ∀ t ∈ D.carrier, ∀ x : F.M,
          Real.sqrt ((F.S.base.metric t).inner x
            (gradFun (I := 𝓡 3) (F.S.base.metric t) (fun y : F.M => F.S.scalar t y) x)
            (gradFun (I := 𝓡 3) (F.S.base.metric t) (fun y : F.M => F.S.scalar t y) x)) <
              η * (F.S.scalar t x) ^ (3 / 2 : ℝ) ∧
          |deriv (fun s : ℝ => F.S.scalar s x) t| < η * (F.S.scalar t x) ^ 2


/-! ### 7. Chan--Ma--Zhang and Y. Zhang, entropy at infinity -/

/-- The time-`-1` slices of the Type I rescalings `tau_i^{-1} g(tau_i t)` of a pointed flow. -/
def CMZRescaledSliceSeq
    (F : PointedFlowData.{u, 0, 0} (𝓡 3)
      (RealTimeInterval.infiniteClosed 0 0 le_rfl))
    (tau : ℕ → ℝ) (htau : ∀ i : ℕ, 0 < tau i) (p : ℕ → F.M) :
    PointedRiemannianSeq (𝓡 3) where
  obj i :=
    letI : TopologicalSpace F.M := F.topology
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) F.M := F.charted
    letI : IsManifold (𝓡 3) ∞ F.M := F.smooth
    letI : SigmaCompactSpace F.M := F.sigmaCompact
    letI : T2Space F.M := F.t2
    { M := F.M
      topology := F.topology
      charted := F.charted
      smooth := F.smooth
      sigmaCompact := F.sigmaCompact
      t2 := F.t2
      t2TangentBundle := F.t2TangentBundle
      basepoint := p i
      metric := scaleMetric (I := 𝓡 3) ((tau i)⁻¹) (inv_pos.mpr (htau i))
        (F.S.base.metric ((tau i) * (-1))) }

/-- Assumption B of Chan--Ma--Zhang (arXiv:2106.06904v1, `main.tex:60--75`), encoded at the
level needed for the entropy statements: a sequence of scales `tau_i -> infinity`, `l`-centers
`p_i`, and a complete smooth limit Ricci flow on `[-2,-1]` to which the Type I rescalings
`tau_i^{-1} g(tau_i t)` converge in the pointed smooth Cheeger--Gromov--Hamilton sense.

The source assumption is spacetime convergence on `[-2,-1]`; the field `sliceConverges`
records the time-`-1` slice convergence explicitly, which is the part used by the entropy and
shrinker conclusions below. -/
structure CMZAssumptionB (F : PointedFlowData.{u, 0, 0} (𝓡 3)
    (RealTimeInterval.infiniteClosed 0 0 le_rfl)) where
  /-- The sequence of Type I scales. -/
  tau : ℕ → ℝ
  /-- The sequence of `l`-centers. -/
  p : ℕ → F.M
  /-- The fixed basepoint `p_0`. -/
  p0 : F.M
  /-- Each `(p_i, -tau_i)` is an `l`-center of `(p_0, 0)`: `l(p_i, tau_i) ≤ n/2 = 3/2`. -/
  ellCenter : letI : TopologicalSpace F.M := F.topology
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) F.M := F.charted
    letI : IsManifold (𝓡 3) ∞ F.M := F.smooth
    letI : SigmaCompactSpace F.M := F.sigmaCompact
    letI : T2Space F.M := F.t2
    ∀ i : ℕ, DifferentialGeometry.RicciFlow.Perelman.lCost (I := 𝓡 3)
      F.S 0 p0 (p i) (tau i) ≤ (3 : ℝ) / 2
  /-- The scales are positive. -/
  tau_pos : ∀ i : ℕ, 0 < tau i
  /-- The scales tend to infinity. -/
  tau_tendsto : Tendsto tau atTop atTop
  /-- The limiting complete Ricci flow (on a possibly different manifold). -/
  limit : PointedFlowData.{u, 0, 0} (𝓡 3) (RealTimeInterval.closed (-2) (-1) (by norm_num))
  /-- The limit solves the Ricci flow equation. -/
  limit_isSolution : letI : TopologicalSpace limit.M := limit.topology
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) limit.M := limit.charted
    letI : IsManifold (𝓡 3) ∞ limit.M := limit.smooth
    letI : SigmaCompactSpace limit.M := limit.sigmaCompact
    letI : T2Space limit.M := limit.t2
    letI : IsManifold (𝓡 3) 1 limit.M :=
      IsManifold.of_le (I := 𝓡 3) (M := limit.M) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    IsSolutionOn limit.S
  /-- The limit is complete at every time. -/
  limit_complete : letI : TopologicalSpace limit.M := limit.topology
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) limit.M := limit.charted
    letI : IsManifold (𝓡 3) ∞ limit.M := limit.smooth
    letI : SigmaCompactSpace limit.M := limit.sigmaCompact
    letI : T2Space limit.M := limit.t2
    ∀ t ∈ Set.Icc (-2) (-1), RiemannianMetricComplete (I := 𝓡 3) (limit.S.base.metric t)
  /-- Smooth Cheeger--Gromov convergence of the time-`-1` slices of the rescalings. -/
  sliceConverges : letI : TopologicalSpace limit.M := limit.topology
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) limit.M := limit.charted
    letI : IsManifold (𝓡 3) ∞ limit.M := limit.smooth
    letI : SigmaCompactSpace limit.M := limit.sigmaCompact
    letI : T2Space limit.M := limit.t2
    ∃ (Φ : PointedRiemannianConvergenceMaps
        (X := CMZRescaledSliceSeq F tau tau_pos p) (L := limit.atTime (-1)) id),
      Nonempty (PointedRiemannianConverges
        (X := CMZRescaledSliceSeq F tau tau_pos p) (L := limit.atTime (-1)) id Φ)

/-- **CMZ Theorem 1.1** (draft).  P.-Y. Chan, Z. Ma, Y. Zhang, *Ancient Ricci flows with
asymptotic solitons*, arXiv:2106.06904v1, Theorem 1.1 (`Theorem_main`, `main.tex:95`), under
Assumption B.

(1) The limit admits a shrinker structure, i.e. a positive gradient shrinking Ricci soliton
equation; (2) the pointed Nash entropy converges to the entropy `muInf` of the asymptotic
shrinker and `muInf` is its infimum over `tau > 0`.  Part (3) (every `F`-limit is the smooth
limit with its shrinker potential heat flow) is not encoded here; it needs the metric-flow
correspondence API and is recorded in `the project notes`. -/
def CMZTheorem1_1Statement : Prop :=
  ∀ (F : PointedFlowData.{u, 0, 0} (𝓡 3)
      (RealTimeInterval.infiniteClosed 0 0 le_rfl)),
    letI : TopologicalSpace F.M := F.topology
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) F.M := F.charted
    letI : IsManifold (𝓡 3) ∞ F.M := F.smooth
    letI : SigmaCompactSpace F.M := F.sigmaCompact
    letI : T2Space F.M := F.t2
    letI : IsManifold (𝓡 3) 1 F.M :=
      IsManifold.of_le (I := 𝓡 3) (M := F.M) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    ∀ (K : F.M → ℝ → F.M → ℝ → ℝ) (_hK : IsHeatKernel (I := 𝓡 3) F.S K)
      (p0 : F.M)
      (_hCurvBounded : ∀ a b : ℝ, a ≤ b →
        ∃ C : ℝ, ∀ t ∈ Set.Icc a b ∩ Set.Iic 0, ∀ x : F.M,
          solutionRmNormSq (M := F.M) F.S t x ≤ C)
      (hB : CMZAssumptionB F),
      letI : TopologicalSpace hB.limit.M := hB.limit.topology
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) hB.limit.M := hB.limit.charted
      letI : IsManifold (𝓡 3) ∞ hB.limit.M := hB.limit.smooth
      letI : SigmaCompactSpace hB.limit.M := hB.limit.sigmaCompact
      letI : T2Space hB.limit.M := hB.limit.t2
      (∃ (f : C^∞⟮𝓡 3, hB.limit.M; ℝ⟯) (σ : ℝ),
        0 < σ ∧ gradientRicciSoliton (I := 𝓡 3) (hB.limit.S.base.metric (-1)) f σ) ∧
      ∃ (muInf : ℝ) (KL : hB.limit.M → ℝ → hB.limit.M → ℝ → ℝ)
        (pL : hB.limit.M),
        IsHeatKernel (I := 𝓡 3) hB.limit.S KL ∧
        Tendsto (fun k : ℕ => pointedNashEntropy (I := 𝓡 3) F.S K p0 0 (hB.tau k))
          atTop (𝓝 muInf) ∧
        muInf = pointedNashEntropy (I := 𝓡 3) hB.limit.S KL pL (-1) 1 ∧
        ∀ τ : ℝ, 0 < τ → muInf ≤ pointedNashEntropy (I := 𝓡 3) F.S K p0 0 τ

/-- **CMZ Corollary 1.2** (draft).  P.-Y. Chan, Z. Ma, Y. Zhang, arXiv:2106.06904v1,
Corollary 1.2 (`entropynoloss`, `main.tex:130`): under Assumption B, for every basepoint
`(p0',t0')`, the pointed Nash entropy, the pointed `W`-entropy and the logarithmic reduced
volume tend to the entropy `muInf` of the asymptotic shrinker. -/
def CMZCor1_2Statement : Prop :=
  ∀ (F : PointedFlowData.{u, 0, 0} (𝓡 3)
      (RealTimeInterval.infiniteClosed 0 0 le_rfl)),
    letI : TopologicalSpace F.M := F.topology
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) F.M := F.charted
    letI : IsManifold (𝓡 3) ∞ F.M := F.smooth
    letI : SigmaCompactSpace F.M := F.sigmaCompact
    letI : T2Space F.M := F.t2
    letI : IsManifold (𝓡 3) 1 F.M :=
      IsManifold.of_le (I := 𝓡 3) (M := F.M) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    ∀ (K : F.M → ℝ → F.M → ℝ → ℝ) (_hK : IsHeatKernel (I := 𝓡 3) F.S K)
      (_hCurvBounded : ∀ a b : ℝ, a ≤ b →
        ∃ C : ℝ, ∀ t ∈ Set.Icc a b ∩ Set.Iic 0, ∀ x : F.M,
          solutionRmNormSq (M := F.M) F.S t x ≤ C)
      (hB : CMZAssumptionB F),
      letI : TopologicalSpace hB.limit.M := hB.limit.topology
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) hB.limit.M := hB.limit.charted
      letI : IsManifold (𝓡 3) ∞ hB.limit.M := hB.limit.smooth
      letI : SigmaCompactSpace hB.limit.M := hB.limit.sigmaCompact
      letI : T2Space hB.limit.M := hB.limit.t2
      ∃ (muInf : ℝ) (KL : hB.limit.M → ℝ → hB.limit.M → ℝ → ℝ)
        (pL : hB.limit.M),
        IsHeatKernel (I := 𝓡 3) hB.limit.S KL ∧
        muInf = pointedNashEntropy (I := 𝓡 3) hB.limit.S KL pL (-1) 1 ∧
        (∀ p0' : F.M, ∀ t0' : ℝ, t0' ≤ 0 →
          Tendsto (fun τ : ℝ => pointedNashEntropy (I := 𝓡 3) F.S K p0' t0' τ)
            atTop (𝓝 muInf) ∧
          Tendsto (fun τ : ℝ => pointedWEntropy (I := 𝓡 3) F.S K p0' t0' τ)
            atTop (𝓝 muInf) ∧
          Tendsto (fun τ : ℝ => Real.log
            ((DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.intrinsicReducedVolume
              (I := 𝓡 3) F.S t0' p0' τ).toReal)) atTop (𝓝 muInf))

/-- **YZ Proposition 4.1** (`No_loss_of_entropy`, draft).  Y. Zhang,
*On equivalence between noncollapsing and bounded entropy for ancient solutions to the Ricci
flow*, arXiv:1705.07240v2, Proposition 4.1
(`Noncollapsing_implying_bounded_entropy.tex:433`).

Let `(M,g(tau))_{tau in [0,infinity)}` be an ancient kappa-noncollapsed solution to the
backward Ricci flow with bounded nonnegative curvature operator and bounded geometry on one
time slice.  Then `WInf(tau) = WInf > -infinity` is constant, `lim W_{x0}(tau) = WInf`, and
`f` is a potential function of the asymptotic Ricci shrinker (a positive gradient shrinking
soliton equation).  The statement is encoded with a specified asymptotic shrinker `L` and
limit potential `f`. -/
def YZProp4_1Statement : Prop :=
  ∀ (F : PointedFlowData.{u, 0, 0} (𝓡 3)
      (RealTimeInterval.infiniteClosed 0 0 le_rfl)),
    letI : TopologicalSpace F.M := F.topology
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) F.M := F.charted
    letI : IsManifold (𝓡 3) ∞ F.M := F.smooth
    letI : SigmaCompactSpace F.M := F.sigmaCompact
    letI : T2Space F.M := F.t2
    letI : IsManifold (𝓡 3) 1 F.M :=
      IsManifold.of_le (I := 𝓡 3) (M := F.M) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    ∀ (κ : ℝ) (_hκ : 0 < κ) (_hAncient : IsAncientKappaSolution κ F)
      (_hCurv : ∃ C : ℝ, ∀ x : F.M, F.S.scalar 0 x ≤ C)
      (_hVol : letI : MeasurableSpace F.M := borel F.M
        letI : BorelSpace F.M := ⟨rfl⟩
        ∃ c : ℝ, 0 < c ∧ ∀ x : F.M,
          c ≤ (riemannianVolumeMeasure (I := 𝓡 3) (M := F.M) (F.S.base.metric 0)
            (riemannianBallOf (I := 𝓡 3) (F.S.base.metric 0) x 1)).toReal)
      (K : F.M → ℝ → F.M → ℝ → ℝ) (_hK : IsHeatKernel (I := 𝓡 3) F.S K)
      (p0 : F.M) (hB : CMZAssumptionB F),
      letI : TopologicalSpace hB.limit.M := hB.limit.topology
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) hB.limit.M := hB.limit.charted
      letI : IsManifold (𝓡 3) ∞ hB.limit.M := hB.limit.smooth
      letI : SigmaCompactSpace hB.limit.M := hB.limit.sigmaCompact
      letI : T2Space hB.limit.M := hB.limit.t2
      ∀ (KL : hB.limit.M → ℝ → hB.limit.M → ℝ → ℝ)
        (_hKL : IsHeatKernel (I := 𝓡 3) hB.limit.S KL)
        (pL : hB.limit.M),
        ∃ (WInf : ℝ) (f : C^∞⟮𝓡 3, hB.limit.M; ℝ⟯) (σ : ℝ),
          Tendsto (fun τ : ℝ => pointedWEntropy (I := 𝓡 3) F.S K p0 0 τ) atTop (𝓝 WInf) ∧
          (∀ τ : ℝ, 0 < τ →
            bamlerWFunctional (I := 𝓡 3) (hB.limit.S.base.metric (-1))
              (fun x => f x) τ = WInf) ∧
          0 < σ ∧ gradientRicciSoliton (I := 𝓡 3) (hB.limit.S.base.metric (-1)) f σ

end GenericTypeI.BlackboxDrafts
