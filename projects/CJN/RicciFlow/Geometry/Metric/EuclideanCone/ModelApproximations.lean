/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.TwoCenterCompactness

/-! Uniform model-ball nets yield compact angular approximations together
with convergence of the original split-cone observation balls. Empty links
are included by a separate isometric branch. -/

noncomputable section
open Filter Set GromovHausdorff WithLp
open scoped Topology NNReal
namespace Metric.SplitCone

/-- Uniform model-ball nets yield approximations of the angularized links
and convergence of every original cone ball, including empty links. -/
theorem exists_model_approximations_subseq {k : ℕ} {A : ℕ → Type*}
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    (H : UniformBallNets (fun i => (vertex : SplitCone k (A i))) 1) :
    ∃ (φ : ℕ → ℕ) (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z)
      (a : ℕ → ℝ) (f : ∀ i, AngularLink (A (φ i)) → Z), StrictMono φ ∧
      (∀ i, 0 ≤ a i) ∧ Tendsto a atTop (𝓝 0) ∧
      (∀ i x y, |dist (f i x) (f i y) - dist x y| ≤ a i) ∧
      (∀ i z, ∃ x, dist (f i x) z ≤ a i) ∧
      ∀ R : ℝ≥0, Tendsto (fun i => ghDistClosedBalls (vertex : SplitCone k (A (φ i)))
        (vertex : SplitCone k Z) R) atTop (𝓝 0) := by
  by_cases hn : ∃ᶠ i in atTop, Nonempty (A i)
  · obtain ⟨σ, hσ, hA⟩ := extraction_of_frequently_atTop hn
    let : ∀ i, Nonempty (A (σ i)) := hA
    obtain ⟨φ, Z, mZ, cZ, _, a, f, hφ, ha, hat, hGH, hfa, hfn⟩ :=
      exists_angular_approximations_subseq k (fun i => A (σ i)) (H.comp hσ.tendsto_atTop)
    refine ⟨σ ∘ φ, Z, mZ, cZ, a, f, hσ.comp hφ, ha, hat, hfa, hfn, fun R => ?_⟩
    have hz : Tendsto (fun i => ghDistClosedBalls
        (vertex : SplitCone k (AngularLink (A (σ (φ i)))))
        (vertex : SplitCone k Z) R) atTop (𝓝 0) :=
      squeeze_zero (fun _ => dist_nonneg) (fun _ => ghDistClosedBalls_vertex_le _ _ _ _)
        (by simpa using hGH.const_mul (R : ℝ))
    convert hz using 1
    funext i
    exact (ghDistClosedBalls_map_left (angularLinkIsometry k (A (σ (φ i)))) vertex _ R).symm
  · have hh : ∀ᶠ i in atTop, IsEmpty (A i) := by
      simpa only [not_frequently, not_nonempty_iff] using hn
    obtain ⟨φ, hφ, hA⟩ := extraction_of_frequently_atTop hh.frequently
    let : ∀ i, IsEmpty (A (φ i)) := hA
    let : ∀ i, IsEmpty (AngularLink (A (φ i))) := fun i =>
      ⟨fun z => isEmptyElim z.toLink⟩
    let e (i : ℕ) : AngularLink (A (φ i)) ≃ᵢ Empty :=
      { Equiv.equivOfIsEmpty _ _ with isometry_toFun := fun z => isEmptyElim z }
    let F (i : ℕ) : SplitCone k (A (φ i)) ≃ᵢ SplitCone k Empty :=
      (angularLinkIsometry k (A (φ i))).trans
        (IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.refl _) (EuclideanCone.congr (e i)))
    refine ⟨φ, Empty, inferInstance, inferInstance, fun _ => 0, fun i => e i,
      hφ, fun _ => le_rfl, tendsto_const_nhds, ?_, ?_, fun R => ?_⟩
    · intro i x
      exact isEmptyElim x
    · intro i z
      exact isEmptyElim z
    · have heq : (fun i => ghDistClosedBalls (vertex : SplitCone k (A (φ i)))
          (vertex : SplitCone k Empty) R) = fun _ => 0 := by
        funext i
        exact ghDistClosedBalls_isometry (F i) vertex R
      rw [heq]
      exact tendsto_const_nhds

end Metric.SplitCone
