/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.PrescribedMetrics
import RicciFlow.Analysis.Elliptic.ResolutionReference

/-! # From prescribed metrics to the uniform reference estimates -/

open Real Set Filter
open scoped Topology

namespace MeasureTheory

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
  {V : Measure Z} {f : ℕ → Z → ℝ} {g : Z → ℝ} {d : ℕ}
  {P : ℕ → Set (Z → ℝ)} {m : ℕ → (Z → ℝ) → Measure Z}

/-- Uniform entropy and the two numerical class bounds have been
checked before the external Sobolev implication is used. -/
theorem HasPrescribedMetrics.reference [CompactSpace Z] [OpensMeasurableSpace Z]
    [IsFiniteMeasure V] {J : Z → ℝ} {δ : ℕ → ℝ} (data : HasPrescribedMetrics V f J δ d P m)
    (pj : ∀ᵐ x ∂V, 0 < J x) (small : ∀ j, δ j ∈ Ioc 0 1) (lim : Tendsto δ atTop (𝓝 0))
    (snc : HasKltSmoothing V f g) (nz : V ≠ 0)
    (cf : ∀ j, Continuous (f j)) (pos : ∀ j x, 0 < f j x) :
    HasSpatialReference P m (fun j => V.withDensity (fun x => ENNReal.ofReal (f j x))) := by
  obtain ⟨C, D, I, c, w, R, χ, cs, semi, jac, volumes, mixed, eq, alpha, smooth, good, gpss⟩ :=
    data
  obtain ⟨hd, hv, vol, mix⟩ :=
    reference_class_limits nz pj jac cs semi (fun j => (small j).1) lim volumes mixed
  have mass := fun j => (eq j).2.2.1
  have law := fun j => (eq j).2.2.2.1
  obtain ⟨A, ha, classes⟩ := reference_class_bounds vol hv hd mix
  obtain ⟨K, hk, entropy⟩ := snc.reference_entropy nz pos hd mass law (d + 1)
  obtain ⟨q, S, hq, hs, sob⟩ := gpss A K ha hk classes entropy
  have ref := fun j => (eq j).2.2.2.2
  obtain ⟨a, E, hp, bounds⟩ := alpha.varying cs (fun j => (small j).2)
    (fun j => (ref j).continuous) (fun j => (ref j).normalized) (fun j => (eq j).2.1)
    smooth good
  refine ⟨V, f, g, D, c, ∫ x, J x ∂V, q, S, 2 * d, a, exp a * E, inferInstance, nz, snc,
    vol, hv, hq, hs, by positivity, hp, ?_⟩
  intro j
  obtain ⟨hw, _, _, _, ref⟩ := eq j
  obtain ⟨_, hc, ratio, _⟩ := prescribed_scale (pos j) (snc.1 j) (hd j) (mass j) (law j)
  refine ⟨cf j, pos j, rfl, hc, ratio, w j, _, _, hw, law j,
    ref.scalar (sob j), ref.lap_lower, ?_⟩
  have split (x : Z) : exp (a * (1 - w j x)) = exp a * exp (-a * w j x) := by
    rw [← exp_add, mul_sub, mul_one, neg_mul, sub_eq_add_neg]
  simp only [split, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (bounds j) (exp_pos _).le

end MeasureTheory
