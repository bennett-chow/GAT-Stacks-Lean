/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Defs.Marking

/-!
# Statements of Section 14 (lines 14564--15407)

This file states, as `def ...Statement : Prop` (not as axioms and not proved), the four
numbered results of Section 14 of `paper/generic-type-i.tex`:

* `ThmFastMeagreStatement` (`thm:fast-meagre`, line 14565);
* `LemFreeMaterialGraphStatement` (`lem:free-material-graph`, line 14599);
* `LemReflectedPlaneClassStatement` (`lem:reflected-plane-class`, line 14733);
* `PropDistinctReflectedKernelsStatement` (`prop:distinct-reflected-kernels`, line 14773).

The unnumbered Definition "Marking and marked witness" (line 15213) is formalized in
`GenericTypeI/Defs/Marking.lean` as `GenericTypeI.Marking` and
`GenericTypeI.MarkedWitness`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.SpaceOfMetrics
open DifferentialGeometry.Tensor0SBundle
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u

section Section14

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M]

local instance section14One : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
  IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
    (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))

local instance section14Meas : MeasurableSpace M := borel M

local instance section14Borel : BorelSpace M := ⟨rfl⟩

/-- A smooth embedded projective plane in `M`: the image of an embedded round `S²` that is
invariant under the antipodal map and injective modulo it
(`paper/generic-type-i.tex`, line 14733: "a smooth embedded projective plane"). -/
def IsEmbeddedProjectivePlane (P : Set M) : Prop :=
  ∃ f : CylinderSphere → M,
    ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f ∧ Set.range f = P ∧
      (∀ q : CylinderSphere, Function.Injective
        (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f q)) ∧
      (∀ q : CylinderSphere, f (sphereAntipode q) = f q) ∧
      (∀ q q' : CylinderSphere, f q = f q' → q' = q ∨ q' = sphereAntipode q)

/-- The set of metrics with a fast cylindrical endpoint at the exponents
`defaultExponents ECyl betaCyl EUnder`: finite lifespan, a terminal kernel with a unique
round-cylinder normalized tangent and entropy deficit `D(s) = O_N(s^{-N})`
(`paper/generic-type-i.tex`, lines 14566--14569). -/
def fastEndpointMetricSet (ECyl betaCyl EUnder : ℝ) (hbeta : 0 < betaCyl) :
    Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :=
  {g | IsFastCylindricalEndpoint (defaultExponents ECyl betaCyl EUnder hbeta) g}

/-- Proposed Theorem `thm:fast-meagre` (`paper/generic-type-i.tex`, lines 14565--14571): on a
fixed closed connected three-manifold, the metrics of finite lifespan admitting a terminal
kernel whose normalized tangent is a unique round cylinder up to quotient and isometry and
whose entropy deficit satisfies `D(s) = O_N(s^{-N})` for every `N > 0` form a meagre subset of
the full space `Met^∞(M)` of smooth metrics. -/
def ThmFastMeagreStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M],
    letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
      IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
        (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    ∀ (ECyl betaCyl EUnder : ℝ) (hbeta : 0 < betaCyl),
      IsMeagre (fastEndpointMetricSet (M := M) ECyl betaCyl EUnder hbeta)

/-- Lemma `lem:free-material-graph` (`paper/generic-type-i.tex`, lines 14599--14616, 14697--14728,
15275--15278): at a coherent fast chart family `(F_s)` with input bounds `(J0, c0, C0, C1)` and
cylinder type `kind`, the material points whose trajectories stay in `axialTube c0 X.m s` for the
entire late tail form a fixed smooth embedded surface `SigmaSet`, characterized equivalently by the
bounded-distance (`limsup`) criterion with respect to the `H₃`-centers of the kernel.
The graph `C²` bound, the scalar-equation coefficient bound (`paper:14710--14715, 15276`), and the
forced-axis bound \eqref{eq:proper-forced-axis} are returned with **their own constants and onsets**
`(J_graph, C_graph)`, `(J_coeff, C_coeff)`, and `(J_forced, C_forced)` (the marking construction at
`paper:15277--15279` chooses one integer `C_*` dominating all bounds and one onset `J` afterward).
Uniqueness of tube-bounded material trajectories together with `IsQuotientTubeEmbedding` forces
exact deck descent (`paper:14640--14643`):
* on `.product`, the deck action is trivial;
* on `.projective`, `φ_s(-ω) = φ_s(ω)` (exact evenness);
* on `.reflected`, `φ_s(-ω) = -φ_s(ω)` (exact oddness), `SigmaSet` and every late central section
  `F_s({x = 0})` are smooth embedded one-sided projective planes isotopic through
  `x = u φ_s(ω)` (`0 ≤ u ≤ 1`, `paper:14644--14653`).  The lifted nonzero mod-two homology class
  is **not** assumed here; it is supplied separately by `LemReflectedPlaneClassStatement`
  (`paper:14733--14768`, table (e) at `paper:18141`). -/
def LemFreeMaterialGraphStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M],
    letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
      IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
        (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
  ∀ (X : CylinderExponents)
    (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K)
    (F : ℝ → Cylinder → M) (hF : ∀ s, ContMDiff CylinderModel
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (F s))
    (hinj : ∀ s p, Function.Injective (mfderiv CylinderModel
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F s) p))
    (Zvec : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
    (Zform : ℝ → CylinderTensor 1)
    (J0 c0 C0 C1 : ℝ) (kind : CylinderType),
    0 < J0 → 0 < c0 → 0 ≤ C0 → 0 ≤ C1 →
    HasCoherentChartFamilyData X S K z F hF hinj Zvec Zform J0 c0 C0 C1 kind →
    ∃ (J_graph J_coeff J_forced C_graph C_coeff C_forced : ℝ)
      (SigmaSet : Set M) (φ : ℝ → SphereTensor 0),
      J0 ≤ J_graph ∧ J0 ≤ J_coeff ∧ J0 ≤ J_forced ∧
      0 ≤ C_graph ∧ 0 ≤ C_coeff ∧ 0 ≤ C_forced ∧
      (∀ J' : ℝ, J_graph ≤ J' → SigmaSet = materialSurface X F J' c0) ∧
      (∀ p : M, p ∈ SigmaSet ↔ ∃ C' : ℝ, 0 < C' ∧ ∀ s : ℝ, J_graph ≤ s →
        ∀ o : M, IsH3Center z (rescaledTime s) o →
          (riemannianEDistOf (rescaledMetric (fun t => S.base.metric t) s) p o).toReal ≤ C') ∧
      (∀ s : ℝ, J_graph ≤ s → ∀ q : CylinderSphere,
        (q, tensor0Fun (φ s) q) ∈ axialTube c0 X.m s) ∧
      (∀ s : ℝ, J_graph ≤ s → ∀ q : CylinderSphere,
        F s (q, tensor0Fun (φ s) q) ∈ SigmaSet) ∧
      (∀ s : ℝ, J_graph ≤ s → ∀ p : M, p ∈ SigmaSet →
        ∀ q ∈ axialTube c0 X.m s, F s q = p →
          axial q = tensor0Fun (φ s) q.1) ∧
      GraphC2Bound X J_graph φ C_graph ∧
      ScalarCoeffBound X J_coeff c0 Zvec φ C_coeff ∧
      ForcedAxisBound X J_forced c0
        (fun s p => dilationVec p + Zvec s p) φ C_forced ∧
      (∀ s : ℝ, J_graph ≤ s → ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun q : CylinderSphere => F s (q, tensor0Fun (φ s) q))) ∧
      (∀ s : ℝ, J_graph ≤ s → ∀ q q' : CylinderSphere,
        F s (q, tensor0Fun (φ s) q) = F s (q', tensor0Fun (φ s) q') →
          SphereDeckRelated kind q q') ∧
      (∀ s : ℝ, J_graph ≤ s → ∀ q : CylinderSphere, Function.Injective
        (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun q' : CylinderSphere => F s (q', tensor0Fun (φ s) q')) q)) ∧
      (kind = CylinderType.projective →
        ∀ s : ℝ, J_graph ≤ s → ∀ q : CylinderSphere,
          tensor0Fun (φ s) (sphereAntipode q) = tensor0Fun (φ s) q) ∧
      (kind = CylinderType.reflected →
        ∀ s : ℝ, J_graph ≤ s → ∀ q : CylinderSphere,
          tensor0Fun (φ s) (sphereAntipode q) = -tensor0Fun (φ s) q) ∧
      (kind = CylinderType.reflected →
        IsEmbeddedProjectivePlane (M := M) SigmaSet ∧
        ∀ s : ℝ, J_graph ≤ s →
          IsEmbeddedProjectivePlane (M := M) (F s '' centralSection) ∧
          (∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 →
            ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
              (fun q : CylinderSphere =>
                F s (q, u * tensor0Fun (φ s) q))) ∧
          (∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 →
            ∀ q q' : CylinderSphere,
              F s (q, u * tensor0Fun (φ s) q) =
                F s (q', u * tensor0Fun (φ s) q') →
              SphereDeckRelated kind q q') ∧
          (∀ q : CylinderSphere,
            F s (q, tensor0Fun (φ s) q) ∈ SigmaSet))

/-- Lemma `lem:reflected-plane-class` (`paper/generic-type-i.tex`, lines 14733--14757): let
`i : P ↪ Y` be a smooth embedded projective plane in an *orientable* three-manifold. The
induced map `i_* : H₁(P; F₂) → H₁(Y; F₂)` is nonzero. If `Y` is closed, the Poincaré dual
`u ∈ H¹(Y; F₂)` of `[P] ∈ H₂(Y; F₂)` satisfies `i^* u = w₁(TP) ≠ 0`, so `[P] ≠ 0 ∈ H₂(Y; F₂)`,
and any two embedded projective planes representing the same class `κ ∈ H₂(Y; F₂)` intersect.

The first assertion is stated for an orientable `Y` (an orientation is chosen, which is
equivalent to orientability) and does not assume compactness.  The closed-manifold assertions have
the paper's closedness hypotheses `[CompactSpace Y]` and `[BoundarylessManifold ... Y]`
explicitly; they are not asserted for non-orientable or open manifolds (`RP² × S¹` is the standard
non-orientable counterexample, handled via its orientable double cover `OrientationDoubleCover M`
at `paper:14762--14768`). -/
def LemReflectedPlaneClassStatement : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Y] [T2Space Y],
    ∀ (_orient : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Y 3),
    (∀ P : Set Y, IsEmbeddedProjectivePlane (M := Y) P →
      ∃ c : ModTwoHomology ↥P 1, c ≠ 0 ∧ ModTwoHomologyMap P 1 c ≠ 0) ∧
    (∀ (_compact : CompactSpace Y)
      (_boundary : BoundarylessManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Y),
      (∀ P : Set Y, IsEmbeddedProjectivePlane (M := Y) P →
        ∃ cP : ModTwoHomology ↥P 2, cP ≠ 0 ∧ ModTwoHomologyMap P 2 cP ≠ 0) ∧
      (∀ (P P' : Set Y) (κ : ModTwoHomology Y 2),
        IsEmbeddedProjectivePlane (M := Y) P → IsEmbeddedProjectivePlane (M := Y) P' →
        (∃ cP : ModTwoHomology ↥P 2, cP ≠ 0 ∧ ModTwoHomologyMap P 2 cP = κ) →
        (∃ cP' : ModTwoHomology ↥P' 2, cP' ≠ 0 ∧ ModTwoHomologyMap P' 2 cP' = κ) →
        (P ∩ P').Nonempty))

/-- The topological conclusion of `prop:distinct-reflected-kernels`
(`paper/generic-type-i.tex`, lines 14800--14805): `M` is a connected sum of `n` copies of `ℝP³`
and a closed three-manifold, recorded through the paper's construction: `n` disjointly embedded
projective planes whose complement is connected (the normal disk bundles of the planes are the
`ℝP³`-minus-a-ball summands, and the remaining closed manifold is the capped complement). -/
def IsConnectedSumOfProjectivePlanes (n : ℕ) : Prop :=
  ∃ P : Fin n → Set M,
    (∀ i, IsEmbeddedProjectivePlane (M := M) (P i)) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
        IsConnected (⋃ i, P i)ᶜ

/-- The hypothesis "`n` distinct reflected fast endpoints" of
`prop:distinct-reflected-kernels` (`paper/generic-type-i.tex`, lines 14773--14802): a family of
marked witnesses of one reflected marking whose terminal kernels have pairwise distinct
measures at time `0`.  The time-`0` slice is defined for every terminal kernel and lives in the
common type of Borel probability measures on `M`, so distinctness does not require the flows or
lifespans of the witnesses to coincide definitionally. -/
def DistinctReflectedEndpoints {X : CylinderExponents}
    (L : Marking X (M := M))
    (n : ℕ) (w : Fin n → MarkedWitness X L) : Prop :=
  L.kind = CylinderType.reflected ∧
    Function.Injective (fun i : Fin n => (w i).terminal.measureVal 0)

/-- Proposition `prop:distinct-reflected-kernels` (`paper/generic-type-i.tex`, lines
14773--14802): distinct terminal kernels of one flow are separated at every later time by
`d_{g(t)}(o_t,o'_t) ≥ W₁(ν_{z;u}, ν_{z';u}) - 2√(H₃(T-t))`; distinct reflected fast
endpoints (distinct marked witnesses of a reflected marking) have disjoint chart regions
`|x| ≤ s^m` for all sufficiently large `s`; the classes `[P_z] ∈ H₂(M;F₂)` of distinct
reflected endpoints are linearly independent; `n` such kernels satisfy `b₁(M) ≥ n` and
decompose `M` as a connected sum of `n` copies of `ℝP³` and a closed three-manifold, so
`(ℤ/2)^n` is a direct summand of `H₁(M;ℤ)`.

The linear-independence clause is stated directly for the classes `κ` of a family of pairwise
distinct reflected endpoints; it is not the false general implication
`Function.Injective κ → LinearIndependent κ` over `F₂`.  The topological clause likewise binds
its `n` classes to `n` distinct reflected endpoints; it does not assume `n` arbitrary linearly
independent classes in `H₂(M;F₂)`, which would be false for `T³`. -/
def PropDistinctReflectedKernelsStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M],
    letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
      IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
        (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
  (∀ (T : ℝ) (hT : 0 < T)
    (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ),
    (∀ (z z' : TerminalKernel S K) (u : ℝ) (_hu : u ∈ Set.Ico 0 T),
      z ≠ z' → (z.measureVal u : Measure M) ≠ (z'.measureVal u : Measure M) →
      ∀ (t : ℝ) (_ht : t ∈ Set.Ioo u T) (o o' : M),
        IsH3Center z t o → IsH3Center (S := S) (K := K) (T := T) z' t o' →
        (letI : MetricSpace M := inducedMetricSpace (S.base.metric u)
         letI : MeasurableSpace M := borel M
         letI : BorelSpace M := ⟨rfl⟩
         wassersteinOneReal (z.measureVal u) (z'.measureVal u)
           - 2 * Real.sqrt (H3Const * (T - t))
           ≤ (riemannianEDistOf (S.base.metric t) o o').toReal)) ∧
    (∀ (X : CylinderExponents)
      (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
        (RealTimeInterval.closedOpen 0 1 one_pos))
      (K : M → ℝ → M → ℝ → ℝ) (z z' : TerminalKernel S K)
      (F₁ F₂ : ℝ → Cylinder → M)
      (hF₁ : ∀ s, ContMDiff CylinderModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (F₁ s))
      (hF₂ : ∀ s, ContMDiff CylinderModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (F₂ s))
      (hinj₁ : ∀ s p, Function.Injective (mfderiv CylinderModel
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F₁ s) p))
      (hinj₂ : ∀ s p, Function.Injective (mfderiv CylinderModel
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F₂ s) p))
      (Zv₁ Zv₂ : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
      (Zf₁ Zf₂ : ℝ → CylinderTensor 1) (J₁ c₁ C₁ J₂ c₂ C₂ C₀₁ C₀₂ : ℝ)
      (kind₁ kind₂ : CylinderType),
      z ≠ z' →
      HasCoherentChartFamilyData X S K z F₁ hF₁ hinj₁ Zv₁ Zf₁ J₁ c₁ C₁ C₀₁ kind₁ →
      HasCoherentChartFamilyData X S K z' F₂ hF₂ hinj₂ Zv₂ Zf₂ J₂ c₂ C₂ C₀₂ kind₂ →
      ∃ S₀ : ℝ, ∀ s : ℝ, S₀ ≤ s →
        ∀ q q' : Cylinder, |axial q| ≤ s ^ X.m → |axial q'| ≤ s ^ X.m →
          F₁ s q ≠ F₂ s q') ∧
    (∀ (X : CylinderExponents)
      (L : Marking X (M := M))
      (n : ℕ) (w : Fin n → MarkedWitness X L)
      (κ : Fin n → ModTwoClass (OrientationDoubleCover M) 2),
      DistinctReflectedEndpoints L n w →
      (∀ i, ∃ P : ReflectedPlaneClass X L (w i).chart, P.planeClass = κ i) →
      LinearIndependent (ZMod 2) κ) ∧
    (∀ (X : CylinderExponents)
      (L : Marking X (M := M))
      (n : ℕ), 0 < n →
      (∃ (w : Fin n → MarkedWitness X L) (κ : Fin n → ModTwoClass (OrientationDoubleCover M) 2),
        DistinctReflectedEndpoints L n w ∧
        (∀ i, ∃ P : ReflectedPlaneClass X L (w i).chart, P.planeClass = κ i)) →
        (n ≤ Module.finrank (ZMod 2) (ModTwoClass M 1)) ∧
        (∃ (proj : ModTwoClass M 1 →ₗ[ZMod 2] (Fin n → ZMod 2))
           (sect : (Fin n → ZMod 2) →ₗ[ZMod 2] ModTwoClass M 1),
          proj.comp sect = LinearMap.id) ∧
        IsConnectedSumOfProjectivePlanes (M := M) n))

end Section14

end GenericTypeI
