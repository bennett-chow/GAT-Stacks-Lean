/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.FiberConvergence
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedGeodesic

/-! # Exact source fibers of a coordinate-preserving pointed product limit -/

noncomputable section

open Set Metric WithLp Filter
open scoped Topology NNReal

namespace Metric

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

variable {n k : ℕ} {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] {o : ∀ i, X i}
    {Y : Type*} [PseudoMetricSpace Y] [ProperSpace Y]
    {Z : Type*} [PseudoMetricSpace Z] {p : Z} {u : ∀ i, X i → Euc k} {v : Z → Euc k}

/-- A subsequence realizes all the ambient and fiber statements using the
same expanding observation maps. The exact zeros approximate every bounded
transverse subset uniformly. -/
theorem TendstoPointedGromovHausdorffWithCoordinates.exists_subseq_fiber_approximations
    [PreconnectedSpace Y] (h : TendstoPointedGromovHausdorffWithCoordinates X o p u v)
    (e : Z ≃ᵢ WithLp 2 (Euc k × Y)) (s₀ : Y) (he : e p = toLp 2 (0, s₀))
    (hv : ∀ z, (e z).fst = v z) (hbase : ∀ i, u i (o i) = 0)
    (R δ : ℕ → ℝ) (hR : ∀ i, 0 < R i) (hRtop : Tendsto R atTop atTop)
    (hδ : ∀ i, 0 < δ i) (hδ0 : Tendsto δ atTop (𝓝 0))
    {a A ρ : ℝ} {C : ℝ≥0} (haA : a < A) (hA : 0 < A) (hρ : 0 < ρ)
    (hu : ∀ K : ℝ, ∀ᶠ i in atTop, ContinuousOn (u i) (ball (o i) K))
    (hc : ∀ K : ℝ, ∀ᶠ i in atTop, ∀ x ∈ ball (o i) K, u i x = 0 →
      AdmitsEuclideanMetricChart n x a A ρ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : ∀ i, X (φ i) → WithLp 2 (Euc k × Y),
      (∀ i, IsCoordinateApproximationOnBall (o (φ i)) (toLp 2 (0, s₀)) (u (φ i))
        WithLp.fst (R i) (δ i) (F i)) ∧
      approximableTransverseValues (fun i => o (φ i)) R (fun i => u (φ i)) F = univ ∧
      TendstoPointedGromovHausdorff (fun i => {x : X (φ i) // u (φ i) x = 0})
        (fun i => ⟨o (φ i), hbase (φ i)⟩) s₀ := by
  obtain ⟨φ, hφ, F, hF⟩ := h.exists_subseq_approximations e WithLp.fst hv R δ hR hδ
  rw [he] at hF
  have hfill := approximableTransverseValues_eq_univ_of_charts (fun i => o (φ i)) s₀
    (fun i => u (φ i)) F hR hRtop (fun i => (hδ i).le) hδ0 hF (fun i => hbase (φ i))
    haA hA hρ (fun K => hφ.tendsto_atTop.eventually (hu K))
    (fun K => hφ.tendsto_atTop.eventually (hc K))
  exact ⟨φ, hφ, F, hF, hfill, tendstoPointedGromovHausdorff_zeroFibers s₀ hR hRtop hδ0
    (fun i => hbase (φ i)) hF hfill⟩

/-- The entire sequence of exact source fibers converges, in the original
ambient distances, to the proper connected transverse factor. -/
theorem TendstoPointedGromovHausdorffWithCoordinates.zeroFibers
    [PreconnectedSpace Y] (h : TendstoPointedGromovHausdorffWithCoordinates X o p u v)
    (e : Z ≃ᵢ WithLp 2 (Euc k × Y)) (s₀ : Y) (he : e p = toLp 2 (0, s₀))
    (hv : ∀ z, (e z).fst = v z) (hbase : ∀ i, u i (o i) = 0)
    {a A ρ : ℝ} {C : ℝ≥0} (haA : a < A) (hA : 0 < A) (hρ : 0 < ρ)
    (hu : ∀ K : ℝ, ∀ᶠ i in atTop, ContinuousOn (u i) (ball (o i) K))
    (hc : ∀ K : ℝ, ∀ᶠ i in atTop, ∀ x ∈ ball (o i) K, u i x = 0 →
      AdmitsEuclideanMetricChart n x a A ρ C) :
    TendstoPointedGromovHausdorff (fun i => {x : X i // u i x = 0})
      (fun i => ⟨o i, hbase i⟩) s₀ := by
  intro r hr ε hε
  by_contra hbad
  obtain ⟨φ, hφ, hbadφ⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  let R := fun j : ℕ => (j : ℝ) + 1
  let δ := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have hR : ∀ j, 0 < R j := fun j => by dsimp [R]; positivity
  have hδ : ∀ j, 0 < δ j := fun j => by dsimp [δ]; positivity
  have hRtop : Tendsto R atTop atTop :=
    tendsto_atTop_mono (f := fun j : ℕ => (j : ℝ)) (fun j => by dsimp [R]; linarith)
      tendsto_natCast_atTop_atTop
  obtain ⟨ψ, _, _, _, _, hlim⟩ := (h.comp hφ.tendsto_atTop).exists_subseq_fiber_approximations
    e s₀ he hv (fun j => hbase (φ j)) R δ hR hRtop hδ tendsto_one_div_add_atTop_nhds_zero_nat
    haA hA hρ (fun K => hφ.tendsto_atTop.eventually (hu K))
    (fun K => hφ.tendsto_atTop.eventually (hc K))
  obtain ⟨i, hi⟩ := (hlim r hr ε hε).exists
  exact hbadφ (ψ i) hi

omit [ProperSpace Y] in
/-- In a proper pointed limit of geodesic sources, the transverse factor
of an actual product isometry is path connected. -/
theorem TendstoPointedGromovHausdorff.pathConnectedSpace_transverse
    {Z : Type*} [MetricSpace Z] [ProperSpace Z] {p : Z}
    (h : TendstoPointedGromovHausdorff X o p) (e : Z ≃ᵢ WithLp 2 (Euc k × Y))
    (hseg : ∀ i, ∀ x y : X i, ∃ γ : Path x y,
      ∀ s t, dist (γ s) (γ t) = dist s t * dist x y) : PathConnectedSpace Y := by
  let : PathConnectedSpace Z := ⟨⟨p⟩, fun x y => ⟨(h.exists_geodesic hseg x y).choose⟩⟩
  let f := fun z : Z => (e z).snd
  apply Function.Surjective.pathConnectedSpace (f := f)
  · intro y
    exact ⟨e.symm (toLp 2 (0, y)), by simp [f]⟩
  · apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
    intro x y
    simpa only [NNReal.coe_one, one_mul, e.dist_eq] using dist_snd_le (e x) (e y)

end Metric
