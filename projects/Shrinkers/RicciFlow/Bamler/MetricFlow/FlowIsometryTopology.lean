/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowIsometry
import RicciFlow.Bamler.MetricFlow.NaturalTopology
import RicciFlow.MeasureTheory.WassersteinOne.Isometry

/-!
# Flow isometries preserve the natural spacetime topology

The actual slice isometries transport kernels, hence primal Wasserstein distance
and every admitted P-star neighborhood with unchanged parameters. The natural
topology's small-ball rule then gives a homeomorphism. This works for arbitrary
common time sets, including times isolated from the left.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.ProbabilityMeasure Set
open scoped ENNReal NNReal Topology
universe u

namespace Bamler.MetricFlow.FlowIsometry

variable {I : Set ℝ} {F G : MetricFlow.{u} I}

/-- The spacetime equivalence induced by the given slice isometries. -/
def spaceTimeEquiv (φ : FlowIsometry F G) : F.SpaceTime ≃ G.SpaceTime where
  toFun x := ⟨x.time, φ.slice x.time x.point⟩
  invFun y := ⟨y.time, (φ.slice y.time).symm y.point⟩
  left_inv x := by cases x; simp
  right_inv y := by cases y; simp

@[simp] theorem spaceTimeEquiv_time (φ : FlowIsometry F G) (x : F.SpaceTime) :
    (φ.spaceTimeEquiv x).time = x.time := rfl

@[simp] theorem spaceTimeEquiv_point (φ : FlowIsometry F G) (x : F.SpaceTime) :
    (φ.spaceTimeEquiv x).point = φ.slice x.time x.point := rfl

/-- Kernel probability measures are transported by the same slice map. -/
theorem map_kernelProbability (φ : FlowIsometry F G) (s t : I) (hst : s ≤ t)
    (x : F.Slice t) :
    (F.kernelProbability s t hst x).map (φ.slice s) =
      G.kernelProbability s t hst (φ.slice t x) := by
  apply Subtype.ext
  exact φ.map_kernel s t hst x

/-- P-star membership is unchanged, including zero radii and admitted endpoints. -/
theorem mem_parabolicNeighborhood_iff (φ : FlowIsometry F G) (x y : F.SpaceTime)
    (A Tminus Tplus : ℝ≥0) (hb : (x.time : ℝ) - Tminus ∈ I) :
    φ.spaceTimeEquiv y ∈ G.parabolicNeighborhood (φ.spaceTimeEquiv x) A Tminus Tplus hb ↔
      y ∈ F.parabolicNeighborhood x A Tminus Tplus hb := by
  have hx : (⟨(x.time : ℝ) - Tminus, hb⟩ : I) ≤ x.time :=
    sub_le_self _ Tminus.coe_nonneg
  change (∃ hy : (⟨(x.time : ℝ) - Tminus, hb⟩ : I) ≤ y.time,
    (y.time : ℝ) ≤ (x.time : ℝ) + Tplus ∧
      (G.kernelProbability ⟨_, hb⟩ x.time hx (φ.slice x.time x.point)).wassersteinOnePrimal
        (G.kernelProbability ⟨_, hb⟩ y.time hy (φ.slice y.time y.point)) < A) ↔
    ∃ hy : (⟨(x.time : ℝ) - Tminus, hb⟩ : I) ≤ y.time,
      (y.time : ℝ) ≤ (x.time : ℝ) + Tplus ∧
        (F.kernelProbability ⟨_, hb⟩ x.time hx x.point).wassersteinOnePrimal
          (F.kernelProbability ⟨_, hb⟩ y.time hy y.point) < A
  apply exists_congr
  intro hy
  rw [← φ.map_kernelProbability, ← φ.map_kernelProbability,
    wassersteinOnePrimal_map_eq _ _ (φ.slice _).isometry]

/-- A flow isometry sends each actual parabolic neighborhood onto its counterpart. -/
theorem image_parabolicNeighborhood (φ : FlowIsometry F G) (x : F.SpaceTime)
    (A Tminus Tplus : ℝ≥0) (hb : (x.time : ℝ) - Tminus ∈ I) :
    φ.spaceTimeEquiv '' F.parabolicNeighborhood x A Tminus Tplus hb =
      G.parabolicNeighborhood (φ.spaceTimeEquiv x) A Tminus Tplus hb := by
  ext y
  obtain ⟨z, rfl⟩ := φ.spaceTimeEquiv.surjective y
  rw [φ.spaceTimeEquiv.injective.mem_set_image,
    φ.mem_parabolicNeighborhood_iff]

private theorem continuous_spaceTimeEquiv (φ : FlowIsometry F G) :
    Continuous φ.spaceTimeEquiv := by
  rw [continuous_def]
  intro U hU x hx
  obtain ⟨r, hr, hUr⟩ := (G.isOpen_natural_iff U).mp hU (φ.spaceTimeEquiv x) hx
  refine ⟨r, hr, ?_⟩
  intro r' hr' hle hb y hy
  apply hUr r' hr' hle hb
  exact (φ.mem_parabolicNeighborhood_iff x y r' (r' ^ 2) (r' ^ 2) hb).mpr hy

/-- The given flow isometry induces a homeomorphism for the natural topology. -/
def spaceTimeHomeomorph (φ : FlowIsometry F G) : F.SpaceTime ≃ₜ G.SpaceTime where
  toEquiv := φ.spaceTimeEquiv
  continuous_toFun := φ.continuous_spaceTimeEquiv
  continuous_invFun := φ.symm.continuous_spaceTimeEquiv

@[simp] theorem spaceTimeHomeomorph_apply (φ : FlowIsometry F G) (x : F.SpaceTime) :
    φ.spaceTimeHomeomorph x = ⟨x.time, φ.slice x.time x.point⟩ := rfl

end Bamler.MetricFlow.FlowIsometry
