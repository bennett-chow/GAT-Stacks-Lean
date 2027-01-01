/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CurvatureRadiusCylinder
import RicciFlow.Geometry.Compactness.AncientClosedSlab

/-!
# The same ancient limit of expanding curvature-radius cylinders

The normalized sequence in the proof of Theorem 10.2 of Bamler I supplies
an actual curvature-radius lower bound on expanding terminal cylinders.
This gives global curvature and earlier completeness of the given ancient
limit, and a bounded closed slab with literally its original maps and flow.
No new extraction or caller-supplied curvature estimate is introduced.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Pseudolocality.Compactness
open RicciFlow.Geometry.Compactness
open scoped Manifold ContDiff Topology ENNReal

universe u uE uH

namespace RicciFlow.Bamler.Regularity

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  (D : ℕ → RealTimeInterval)
  (S : ∀ j, SolutionOn (I := I) (M := (X.obj j).M) (D j))
  (A : ℕ → ℝ) (hA : Tendsto A atTop atTop)
  (hcarrier : ∀ j, Icc (-((A j) ^ 2)) 0 ⊆ (D j).carrier)
  (hregular : ∀ j, Ioo (-((A j) ^ 2)) 0 ⊆ (D j).regular)
  (hterminal : ∀ j, (S j).base.metric 0 = (X.obj j).metric)
  {r₀ : ℝ} (hr₀ : 0 < r₀)
  (hradius : ∀ j, ∀ t ∈ Icc (-((A j) ^ 2)) 0,
    ∀ x ∈ riemannianBallOf ((S j).base.metric 0) (X.obj j).basepoint (A j),
      ENNReal.ofReal r₀ ≤ curvatureRadius (S j) x t)

include hA hcarrier hregular hterminal hr₀ hradius

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem source_curvature_bound :
    ∀ R T : ℝ, 0 < R → 0 < T → ∀ᶠ j in atTop,
      ∀ t ∈ Icc (-T) 0,
      ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R,
        curvDerivNorm 0 ((S j).base.metric t) x ≤ (r₀ / 2)⁻¹ ^ 2 := by
  intro R T hR hT
  filter_upwards [(eventually_curvature_bounds_of_expanding_curvatureRadius
    X D S A hA hcarrier hregular hterminal hr₀ hradius).2 R T hR.le hT] with j hj
  exact fun t ht x hx => (hj t ht x hx).1

variable {P : PointedRiemannianManifold.{u, uE, uH} I}
  {f : ℕ → ℕ} (hf : StrictMono f) (F : PointedRiemannianConvergenceMaps X P f)
  (C : MetricConvergenceData F)
  (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
  (hcomplete : MetricComplete P) (hconn : ConnectedSpace P.M)
  (V : ℕ → Opens P.M) (N : ℕ → ℕ)
  (hV : ∀ k, (V k : Set P.M) =
    riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2))
  (W : ∀ (_ : ℕ) (i : ℕ), Opens (X.obj i).M)
  (φ : ∀ k i, N k ≤ i → V k → W k (f i))
  (hφ : ∀ k i (hi : N k ≤ i), IsLocalDiffeomorph I I ∞ (φ k i hi))
  (hmap : ∀ k i (hi : N k ≤ i) (z : V k),
    (φ k i hi z : (X.obj (f i)).M) = F.map i z)
  (G : ℝ → SmoothRiemannianMetric I P.M) (hG0 : G 0 = P.metric)
  (hGsol : IsSolutionOn ({ base.metric := G } :
    SolutionOn (I := I) (M := P.M) (RealTimeInterval.infiniteClosed 0 0 le_rfl)))
  {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
  (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ i0 : ℕ, ∀ i ≥ i0, ∃ hi : N k ≤ ψ i,
      ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        metricDerivNormSupOn K p
          (localPullMetric (((S (f (ψ i))).base.metric t).restrictOpen (W k (f (ψ i))))
            (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < ε)

include hf hcanonical hcomplete hconn hV hmap hG0 hGsol hψ hconv

/-- The actual lower curvature radius on expanding source cylinders
produces a global, time-independent curvature bound and completeness of
every nonpositive slice of the given ancient limit. The original manifold,
flow, convergence maps and both subsequences are retained. -/
theorem curvature_bound_and_complete_of_expanding_curvatureRadius :
    (∀ t : ℝ, t ≤ 0 → ∀ x : P.M, curvDerivNorm 0 (G t) x ≤ (r₀ / 2)⁻¹ ^ 2) ∧
    (∀ t : ℝ, t ≤ 0 → RiemannianMetricComplete (G t)) := by
  have hb (T : ℝ) (hT : 0 < T) : ∀ k, ∀ᶠ i in atTop,
      ∀ t ∈ Icc (-T) 0, ∀ x : W k i,
        (x : (X.obj i).M) ∈ riemannianClosedBallOf (X.obj i).metric
          (X.obj i).basepoint ((k + 1 : ℕ) : ℝ) →
            curvDerivNorm 0 (((S i).base.metric t).restrictOpen (W k i)) x ≤
              (r₀ / 2)⁻¹ ^ 2 := by
    intro k
    filter_upwards [source_curvature_bound D S A hA hcarrier hregular hterminal hr₀ hradius
      ((k + 1 : ℕ) : ℝ) T (by positivity) hT] with i hi
    intro t ht x hx
    simpa only [curvDerivNorm_restrictOpen] using hi t ht x hx
  have hslab (T : ℝ) (hT : 0 < T) :
      ∀ t ∈ Icc (-T) 0, ∀ x : P.M, curvDerivNorm 0 (G t) x ≤ (r₀ / 2)⁻¹ ^ 2 :=
    curvature_bound_of_ancient_pointed_flow_convergence hf F C hcanonical hcomplete hconn
      V N hV W (fun k i t => ((S i).base.metric t).restrictOpen (W k i))
      G φ hφ hmap hψ (fun k K hK ε hε => hconv k K hK 2 ε hε)
      hT tendsto_const_nhds (hb T hT)
  constructor
  · intro t ht x
    have hT : 0 < max 1 (-t) := zero_lt_one.trans_le (le_max_left _ _)
    exact hslab _ hT t
      ⟨by have hh : -t ≤ max 1 (-t) := le_max_right _ _; linarith only [hh], ht⟩ x
  · exact (curvature_bounds_and_complete_of_ancient_pointed_flow_convergence
      hf F C hcanonical hcomplete hconn V N hV W
      (fun k i t => ((S i).base.metric t).restrictOpen (W k i))
      G φ hφ hmap hψ (fun k K hK ε hε => hconv k K hK 2 ε hε) hG0 hGsol
      (fun T hT => ⟨(r₀ / 2)⁻¹ ^ 2, sq_nonneg _, hb T hT⟩)).2

variable
  (htarget : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
    riemannianClosedBallOf (X.obj (f i)).metric (X.obj (f i)).basepoint R ⊆ F.target i)
  (hsrc : ∀ k i, N k ≤ i → (V k : Set P.M) ⊆ F.source i)

include htarget hsrc

/-- A closed slab of the same ancient limit, with earlier completeness
produced from the original expanding-cylinder curvature-radius bound.
Its manifold and flow are definitionally `P` and `G`, its index is `f ∘ ψ`,
and its maps are the original `F` maps at `ψ`. Original finite source
domains are unchanged; their eventual admission is supplied separately
by `eventually_curvature_bounds_of_expanding_curvatureRadius`. -/
def closedPointedFlowLimitOfExpandingCurvatureRadius (T : ℝ) (hT : 0 < T) :
    ClosedPointedFlowLimit X (fun i => (S i).base.metric) T hT :=
  closedPointedFlowLimitOfAncientConvergence hf F C hcanonical hcomplete hconn
    htarget V N hV hsrc (fun i => (S i).base.metric) W φ hφ hmap G hG0 hGsol hψ hconv
    (fun U hU => ⟨(r₀ / 2)⁻¹ ^ 2, sq_nonneg _,
      fun R hR => source_curvature_bound D S A hA hcarrier hregular hterminal hr₀ hradius
        R U hR hU⟩) T hT

/-- The very closed-slab object constructed from the original radius data
has the actual intrinsic squared curvature bound through time zero, in
the tensor form consumed by kernel-limit rigidity. -/
theorem curvature_bound_closedPointedFlowLimitOfExpandingCurvatureRadius
    (T : ℝ) (hT : 0 < T) :
    let L := closedPointedFlowLimitOfExpandingCurvatureRadius
      D S A hA hcarrier hregular hterminal hr₀ hradius hf F C hcanonical hcomplete hconn
      V N hV W φ hφ hmap G hG0 hGsol hψ hconv htarget hsrc T hT;
    ∀ t ∈ Icc (-T) 0, ∀ x : L.space.M,
      Tensor0SBundle.normSq0S (L.flow t) x 4 (metricRm04At (L.flow t) x) ≤
        ((r₀ / 2)⁻¹ ^ 2) ^ 2 := by
  have hb := (curvature_bound_and_complete_of_expanding_curvatureRadius
    D S A hA hcarrier hregular hterminal hr₀ hradius hf F C hcanonical hcomplete hconn
    V N hV W φ hφ hmap G hG0 hGsol hψ hconv).1
  change ∀ t ∈ Icc (-T) 0, ∀ x : P.M,
    Tensor0SBundle.normSq0S (G t) x 4 (metricRm04At (G t) x) ≤ ((r₀ / 2)⁻¹ ^ 2) ^ 2
  intro t ht x
  have hs := (Real.sqrt_le_iff.mp (hb t ht.2 x)).2
  change Tensor0SBundle.normSq0S (G t) x 4 (metricRm04 (G t) x) ≤
    ((r₀ / 2)⁻¹ ^ 2) ^ 2 at hs
  simpa only [metricRm04_apply] using hs

end RicciFlow.Bamler.Regularity
