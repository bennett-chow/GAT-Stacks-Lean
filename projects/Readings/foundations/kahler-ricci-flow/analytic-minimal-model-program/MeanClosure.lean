/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.UniformExtension
import RicciFlow.Analysis.Elliptic.LeviMean

/-! # Closing and perturbing a class defined by mean inequalities -/

open Set Filter MeasureTheory

namespace Real

variable {Y X I : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  {D : I → LeviMean Y} {ι : X → Y} {P : Set (X → ℝ)}

/-- Continuous functions satisfying the weak tests on the compact
space, restricted to the dense regular set. -/
def IsMeanClass (D : I → LeviMean Y) (ι : X → Y) (P : Set (X → ℝ)) : Prop :=
  ∀ u, u ∈ P ↔ ∃ f : Y → ℝ, Continuous f ∧ u = f ∘ ι ∧ ∀ i, (D i).Tests 0 f

variable [T2Space Y] [OpensMeasurableSpace Y]

/-- A uniform error δ costs at most δ in the center and δ in the
average. Hence the inequality with its original coefficient passes
to a uniform limit. -/
theorem LeviMean.Tests.limit {d : LeviMean Y} {v : ℕ → Y → ℝ} {u : Y → ℝ} {c : ℝ}
    (test : ∀ n, d.Tests c (v n)) (cv : ∀ n, Continuous (v n))
    (lim : TendstoUniformly v u atTop) : d.Tests c u := by
  let _ := d.prob
  have ci := d.integrable (lim.continuous (Eventually.of_forall cv).frequently).continuousOn
  unfold LeviMean.Tests
  by_contra! gap
  let δ := (u d.center + c * d.scale - ((∫ y, u y ∂d.μ) + d.background)) / 3
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp lim δ hd).exists
  have more (y : Y) : v n y ≤ u y + δ := by
    have e := hn y
    rw [Real.dist_eq] at e
    have near := (abs_lt.mp e).1
    linarith
  have estimate : (∫ y, v n y ∂d.μ) ≤ ∫ y, u y + δ ∂d.μ :=
    integral_mono (d.integrable (cv n).continuousOn) (ci.add (integrable_const δ)) more
  rw [integral_add ci (integrable_const δ), integral_const, probReal_univ, one_smul] at estimate
  have near := hn d.center
  rw [Real.dist_eq] at near
  have old := test n
  unfold LeviMean.Tests at old
  unfold δ at estimate near
  linarith [(abs_lt.mp near).2]

/-- For a dense inclusion one can check uniform convergence on the
regular locus alone. There is no continuity assumption on the limit. -/
theorem IsMeanClass.closed (cls : IsMeanClass D ι P) (dense : DenseRange ι)
    {v : ℕ → X → ℝ} {u : X → ℝ} (hv : ∀ n, v n ∈ P)
    (lim : TendstoUniformly v u atTop) : u ∈ P := by
  choose g cg rep test using fun n => (cls _).mp (hv n)
  rw [show v = fun n => g n ∘ ι from funext rep] at lim
  obtain ⟨f, cf, eq, uniform⟩ := dense.exists_uniform_extension cg lim
  exact (cls u).mpr ⟨f, cf, eq, fun i => LeviMean.Tests.limit (fun n => test n i) cg uniform⟩

/-- Taking the larger branch at the center and using the pointwise
upper bound on its boundary average gives the maximum rule. -/
theorem IsMeanClass.maximum (cls : IsMeanClass D ι P) {u v : X → ℝ}
    (hu : u ∈ P) (hv : v ∈ P) : (fun x => max (u x) (v x)) ∈ P := by
  obtain ⟨f, cf, rfl, hf⟩ := (cls u).mp hu
  obtain ⟨g, cg, rfl, hg⟩ := (cls v).mp hv
  refine (cls _).mpr ⟨fun y => max (f y) (g y), cf.max cg, rfl, fun i => ?_⟩
  have mc : Continuous (fun y => max (f y) (g y)) := cf.max cg
  have im := (D i).integrable mc.continuousOn
  have l := integral_mono ((D i).integrable cf.continuousOn) im (fun y => le_max_left _ _)
  have r := integral_mono ((D i).integrable cg.continuousOn) im (fun y => le_max_right _ _)
  have a := hf i
  have b := hg i
  simp only [LeviMean.Tests, zero_mul, add_zero] at a b ⊢
  exact max_le (a.trans (add_le_add_left l _)) (b.trans (add_le_add_left r _))

/-- A probability measure integrates a constant to that constant,
so translating by a constant preserves every mean inequality. -/
theorem IsMeanClass.translate (cls : IsMeanClass D ι P) {u : X → ℝ}
    (hu : u ∈ P) (r : ℝ) : (fun x => u x + r) ∈ P := by
  obtain ⟨f, cf, rfl, hf⟩ := (cls u).mp hu
  refine (cls _).mpr ⟨fun y => f y + r, cf.add continuous_const, rfl, fun i => ?_⟩
  let _ := (D i).prob
  have old := hf i
  unfold LeviMean.Tests at old ⊢
  rw [integral_add ((D i).integrable cf.continuousOn) (integrable_const r), integral_const,
    probReal_univ, one_smul]
  linarith

end Real
