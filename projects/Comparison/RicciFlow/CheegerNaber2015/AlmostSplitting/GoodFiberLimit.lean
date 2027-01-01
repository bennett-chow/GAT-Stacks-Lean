/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.GoodFiberCoordinates
import RicciFlow.CheegerNaber2015.AlmostSplitting.LimitProduct
import RicciFlow.CheegerNaber2015.AlmostSplitting.BlowupCompactness

/-!
# The rescaled zero-fiber product in Cheeger–Naber (5.6) and (5.7)

A good slice value on each original manifold and vanishing rescaling lengths
produce a proper pointed limit with an actual product isometry. The Euclidean
projection is the limit of a single sequence of centered original tuples.
-/

noncomputable section

open Manifold Metric Matrix Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.BonnetMyers

universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Eucl" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

/-- Equations (5.6) and (5.7) on actual shrinking good fibers. The basepoint
on each manifold is an original point of the specified slice. The joint
pointed convergence preserves every normalized harmonic coordinate, and the
proper transverse space is the simultaneous zero level of their limit. -/
theorem exists_product_blowup_on_good_fibers {n k : ℕ} (hn : 2 ≤ n)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (Eucl n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (Eucl n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (Eucl n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p x : ∀ i, M i)
    (hRic : ∀ᶠ i in atTop, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ)))
    (u : ∀ i, Fin k → M i → ℝ) (s : ℕ → Euc k) (G : ℕ → Set (Euc k))
    {ε t : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (ht : ∀ i, 0 < t i) (ht0 : Tendsto t atTop (𝓝 0))
    (hG : ∀ i, IsSlicingGoodValueSet (g i) (p i) (u i) (ε i) (G i))
    (hx : ∀ i, x i ∈ riemannianBallOf (g i) (p i) 1) (hs : ∀ i, s i ∈ G i)
    (hxs : ∀ i, euclideanTuple (u i) (x i) = s i) :
    let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun i => Manifold.metrizableSpace (Eucl n) (M i)
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
    ∃ A : ℕ → Matrix (Fin k) (Fin k) ℝ,
      (∀ i, IsUnit (A i) ∧ (A i).IsLowerTriangular ∧ ∀ j, 0 < A i j j) ∧
      (∀ i y, (∀ j, normalizedFiberTuple (u i) (s i) (t i) (A i) j y = 0) ↔
        euclideanTuple (u i) y = s i) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (X : Type) (_ : MetricSpace X) (_ : ProperSpace X)
        (b : X) (V : X → Euc k), LipschitzWith 1 V ∧ ∃ hb : V b = 0,
        TendstoPointedGromovHausdorffWithCoordinates (fun i => M (φ i)) (fun i => x (φ i)) b
          (fun i => euclideanTuple (normalizedFiberTuple (u (φ i)) (s (φ i)) (t (φ i)) (A (φ i))))
          V ∧ ProperSpace {z : X // V z = 0} ∧
        ∃ F : X ≃ᵢ WithLp 2 ((Euc k) × {z : X // V z = 0}),
          F b = WithLp.toLp 2 (0, ⟨b, hb⟩) ∧ ∀ z, (F z).fst = V z := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
    fun i => Manifold.metrizableSpace (Eucl n) (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
  have hg' (i : ℕ) : RiemannianMetricComplete (g' i) := (hg i).scaleMetric _ _
  obtain ⟨A, hA, hzero, hsplit⟩ := exists_fixed_normalizations_on_rescaled_good_fibers M g
    (by omega) hg p x hRic u s G hε ht ht0 hG hx hs hxs
  let v := fun i => normalizedFiberTuple (u i) (s i) (t i) (A i)
  have hv0 (i : ℕ) : ∀ j, v i j (x i) = 0 := (hzero i (x i)).mpr (hxs i)
  have hcurv := eventually_blowup_global_ricci_lower M g hRic ht ht0 1 zero_lt_one
  obtain ⟨φ, hφ, X, dX, pX, b, hlim⟩ := exists_pointed_limit_of_eventual_ricci_lower M g' hg' x
    zero_le_one (by simpa only [one_pow] using hcurv)
  obtain ⟨ψ, hψ, V, hV, hb, hcoord, hfiber, hprod⟩ :=
    exists_limit_product_of_splitting_on_fixed_balls (fun i => M (φ i)) (fun i => g' (φ i))
    (fun i => hg' (φ i)) (fun i => x (φ i))
    (by simpa using hn) (fun i => v (φ i)) (fun i => hv0 (φ i)) b
    (fun R _ δ hδ => hφ.tendsto_atTop.eventually
      (eventually_blowup_ricci_lower M g x hRic ht ht0 R δ hδ))
    (fun R hR δ hδ => hφ.tendsto_atTop.eventually (hsplit R hR δ hδ)) hlim
  exact ⟨A, hA, hzero, φ ∘ ψ, hφ.comp hψ, X, dX, pX, b, V, hV, hb, hcoord, hfiber, hprod⟩

end DifferentialGeometry
