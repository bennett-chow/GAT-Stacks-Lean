/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Smoothing a representative while keeping its base point -/

open Set Function
open scoped Topology ContDiff Manifold

namespace RicciFlow.Topology.SmoothBasedRepresentative

variable {E F G H K M Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [TopologicalSpace K] {J : ModelWithCorners ℝ G K}
  [TopologicalSpace Y] [ChartedSpace K Y]

-- BEGIN READER smooth_ambient_at_mark
theorem smooth_ambient_at_mark (f : C(M, F)) (x₀ : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : M → F, ContMDiff I 𝓘(ℝ, F) ∞ g ∧ (∀ x, dist (g x) (f x) < ε) ∧
      g x₀ = f x₀ := by
  let v : M → F := fun x => f x - f x₀
  have hv : Continuous v := f.continuous.sub continuous_const
  obtain ⟨u, hu, hs⟩ := hv.exists_contMDiff_approx I ⊤
    (continuous_const : Continuous (fun _ : M => ε)) (fun _ => hε)
  have hz : u x₀ = 0 := by
    by_contra hn
    have h : v x₀ ≠ 0 := hs hn
    simp [v] at h
  refine ⟨fun x => u x + f x₀, u.contMDiff.add contMDiff_const, ?_, by simp [hz]⟩
  intro x
  calc
    dist (u x + f x₀) (f x) = dist (u x + f x₀) (v x + f x₀) := by simp [v]
    _ = dist (u x) (v x) := dist_add_right _ _ _
    _ < ε := hu x
-- END READER smooth_ambient_at_mark

-- BEGIN READER straight_segment_stays_near
theorem straight_segment_stays_near (a b : F) {ε : ℝ} (h : dist b a < ε) (t : unitInterval) :
    dist (a + (t : ℝ) • (b - a)) a < ε := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1]
  have ht := mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg (b - a))
  simpa only [one_mul, ← dist_eq_norm] using lt_of_le_of_lt ht (by simpa [dist_eq_norm] using h)
-- END READER straight_segment_stays_near

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] in
-- BEGIN READER project_relative_homotopy
theorem project_relative_homotopy (ι : C(Y, F)) (r : F → Y) (U : Set F) {ε : ℝ}
    (tube : ∀ y : Y, Metric.ball (ι y) ε ⊆ U) (retract : ∀ y, r (ι y) = y)
    (smooth : ContMDiffOn 𝓘(ℝ, F) J ∞ r U)
    (f : C(M, Y)) (g : M → F) (hg : ContMDiff I 𝓘(ℝ, F) ∞ g)
    (close : ∀ x, dist (g x) (ι (f x)) < ε) {S : Set M} (fixed : EqOn g (ι ∘ f) S) :
    ∃ b : C(M, Y), ContMDiff I J ∞ b ∧ f.HomotopicRel b S := by
  let v (p : unitInterval × M) := ι (f p.2) + (p.1 : ℝ) • (g p.2 - ι (f p.2))
  have hc : Continuous g := hg.continuous
  have hv : Continuous v := by
    dsimp [v]
    fun_prop
  have inside (p : unitInterval × M) : v p ∈ U :=
    tube (f p.2) (straight_segment_stays_near _ _ (close p.2) p.1)
  have hb : ContMDiff I J ∞ (r ∘ g) :=
    smooth.comp_contMDiff hg (fun x => tube (f x) (close x))
  let b : C(M, Y) := ⟨r ∘ g, hb.continuous⟩
  refine ⟨b, hb, ⟨{ toFun := fun p => r (v p)
                    continuous_toFun := smooth.continuousOn.comp_continuous hv inside
                    map_zero_left := ?_
                    map_one_left := ?_
                    prop' := ?_ }⟩⟩
  · intro x
    simpa [v] using retract (f x)
  · intro x
    simp [v, b]
  · intro t x hx
    change r (v (t, x)) = f x
    simp [v, fixed hx, retract]
-- END READER project_relative_homotopy

-- BEGIN READER based_smooth_representative
theorem based_smooth_representative (ι : C(Y, F)) (r : F → Y) (U : Set F) {ε : ℝ} (hε : 0 < ε)
    (tube : ∀ y : Y, Metric.ball (ι y) ε ⊆ U) (retract : ∀ y, r (ι y) = y)
    (smooth : ContMDiffOn 𝓘(ℝ, F) J ∞ r U)
    (f : C(M, Y)) (x₀ : M) :
    ∃ b : C(M, Y), ContMDiff I J ∞ b ∧ f.HomotopicRel b {x₀} := by
  obtain ⟨g, hg, close, fix⟩ := smooth_ambient_at_mark (I := I) (ι.comp f) x₀ hε
  apply project_relative_homotopy ι r U tube retract smooth f g hg close
  intro x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  exact fix
-- END READER based_smooth_representative


-- BEGIN READER smooth_with_fixed_set
theorem smooth_with_fixed_set (ι : C(Y, F)) (r : F → Y) (U : Set F) {ε : ℝ} (hε : 0 < ε)
    (tube : ∀ y : Y, Metric.ball (ι y) ε ⊆ U) (retract : ∀ y, r (ι y) = y)
    (smooth : ContMDiffOn 𝓘(ℝ, F) J ∞ r U)
    (f : C(M, Y)) (S V : Set M) (hS : IsClosed S)
    (hV : V ∈ 𝓝ˢ S) (regular : ContMDiffOn I 𝓘(ℝ, F) ∞ (ι ∘ f) V) :
    ∃ b : C(M, Y), ContMDiff I J ∞ b ∧ f.HomotopicRel b S := by
  obtain ⟨g, close, fixed, _⟩ := (ι.continuous.comp f.continuous).exists_contMDiff_approx_and_eqOn
    I ⊤ (continuous_const : Continuous (fun _ : M => ε)) (fun _ => hε) hS hV regular
  exact project_relative_homotopy ι r U tube retract smooth f g g.contMDiff close fixed
-- END READER smooth_with_fixed_set

/-- Smooth the corner in the lifted circle angle while keeping the mark. -/
noncomputable def rounded (η θ : ℝ) : ℝ := Real.sqrt (Real.sin θ ^ 2 + η ^ 2) - η

-- BEGIN READER rounded_angle_error
theorem rounded_angle_error {η : ℝ} (hη : 0 ≤ η) (θ : ℝ) :
    0 ≤ |Real.sin θ| - rounded η θ ∧ |Real.sin θ| - rounded η θ ≤ η := by
  have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg (Real.sin θ)) (sq_nonneg η))
  have hp := Real.sqrt_nonneg (Real.sin θ ^ 2 + η ^ 2)
  have hsin := sq_abs (Real.sin θ)
  have hab := abs_nonneg (Real.sin θ)
  unfold rounded
  constructor
  · nlinarith [mul_nonneg hab hη]
  · nlinarith
-- END READER rounded_angle_error

-- BEGIN READER rounded_angle_smooth
theorem rounded_angle_smooth {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ (⊤ : ℕ∞) (rounded η) ∧ rounded η 0 = 0 := by
  have hp (x : ℝ) : 0 < Real.sin x ^ 2 + η ^ 2 := by positivity
  constructor
  · unfold rounded
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.sin x ^ 2 + η ^ 2) := by fun_prop
    exact (hs.sqrt (fun x => (hp x).ne')).sub contDiff_const
  · simp [rounded, Real.sqrt_sq hη.le]
-- END READER rounded_angle_smooth


end RicciFlow.Topology.SmoothBasedRepresentative
