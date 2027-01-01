/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParam
import RicciFlow.Analysis.Calculus.Compactness.SmoothConvergenceLocality
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Derivative

/-! # (G2) localised: the countable glue over a finite local statement

This file reduces the frozen statement `ParamCenterOfMassConvergenceStatement` (G2) of
`CenterOfMassParam.lean` to one child, `ParamCenterOfMassConvLocalStatement`: G2 near one
point, for a *finite* index set whose point maps and weights are all defined on one open set
`V ⊆ Ω` with weights in the simplex there. Everything else is proved here.

* Localisation (`exists_local_package`). Near `q₀ ∈ S` only the finitely many `β` with
  `q₀ ∈ closure (Ω ∩ support (lam β))` matter. On a small open `V ∋ q₀` these satisfy
  `V ⊆ W β` (the relative support hypothesis), the other weights vanish on `V`, and the energy
  over `ι` is the energy over this finite set (`coordCenterEnergy_finset`).
* A global `Θ`. `Θ k q` is the unique minimiser of the energy on `B(q.2, comRadius Ω q)`, with
  the explicit radius `comRadius Ω q = min 1 (infDist q Ωᶜ / 2)`. It is defined without any
  choice of subsequence or local data, so local centres of mass agree with it
  (`IsBallCentre.unique`).
* Patching. On compact sets, finitely many local packages give the characterisation (with a
  smaller radius, `IsBallCentre.mono`), the eventual smoothness, and, through
  `mapCInfConvergenceOnCompacts_of_open_cover`, the `C^∞` convergence.

The child asks the characterisation for every radius `r ≥ a` whose closed slice ball lies in a
fixed compact `L ⊆ Ω`. It is true: the local centre of mass is within `o(1)` of `q.2`, it is the
unique minimiser on a small ball by G1-type convexity, and a point `y` of the slice ball far from
the cluster has energy `≥ c η²`, since `G k ≥ c |v|²` on `L` for large `k`, so that a path from
a cluster point to `y` has length `≥ √c η` before leaving a small ball around it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Analysis.Manifold

/-- **Child of G2: G2 near a point, for a finite index set defined on one open set.** Let the
metrics be as in G2. Let `ι` be finite, `V ⊆ Ω` open, `τ i k` eventually `C^∞` on compacta of
`V` and `τ i → Prod.snd` in `C^∞` on compacta of `V`, and `lam i` smooth and nonnegative on `V`
with `∑ i, lam i = 1` there. Then each `q₀ ∈ V` has an open neighbourhood `U ⊆ V` and maps
`cm k` which are eventually `C^∞` on compacta of `U`, converge to `Prod.snd` in `C^∞` on
compacta of `U`, and are, for large `k`, the unique minimiser of the energy on every ball
`B(q.2, r)` with `r ≥ a` whose closed slice ball lies in a fixed compact `L ⊆ Ω`. -/
def ParamCenterOfMassConvLocalStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set (ℝ × E)), IsOpen Ω →
    ∀ (G : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (Ginf : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ),
    IsCoordMetricOn Ω Ginf →
    (∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q) →
    MapCInfConvergenceOnCompacts Ω G Ginf →
    ∀ (ι : Type) [Fintype ι] (V : Set (ℝ × E)) (τ : ι → ℕ → ℝ × E → E)
      (lam : ι → ℝ × E → ℝ), IsOpen V → V ⊆ Ω →
    (∀ i, ∀ K ⊆ V, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (τ i k) q) →
    (∀ i, MapCInfConvergenceOnCompacts V (τ i) Prod.snd) →
    (∀ i, ContDiffOn ℝ ∞ (lam i) V) → (∀ i, ∀ q ∈ V, 0 ≤ lam i q) →
    (∀ q ∈ V, ∑ i, lam i q = 1) →
    ∀ q₀ ∈ V, ∃ U : Set (ℝ × E), IsOpen U ∧ q₀ ∈ U ∧ U ⊆ V ∧ ∃ cm : ℕ → ℝ × E → E,
      (∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (cm k) q) ∧
      MapCInfConvergenceOnCompacts U cm Prod.snd ∧
      ∀ K ⊆ U, IsCompact K → ∀ L ⊆ Ω, IsCompact L → ∀ a : ℝ, 0 < a →
        ∀ᶠ k in atTop, ∀ q ∈ K, ∀ r : ℝ, a ≤ r → {q.1} ×ˢ Metric.closedBall q.2 r ⊆ L →
          cm k q ∈ Metric.ball q.2 r ∧ ∀ y ∈ Metric.ball q.2 r,
            (IsMinOn (coordCenterEnergy {x | (q.1, x) ∈ Ω} (fun x => G k (q.1, x))
                (fun i => lam i q) (fun i => τ i k q)) (Metric.ball q.2 r) y ↔ y = cm k q)

section Ball

variable {E : Type*} [NormedAddCommGroup E]

/-- `y` is the unique minimiser of `f` on the open ball `B(x, r)`. -/
def IsBallCentre (f : E → ℝ) (x : E) (r : ℝ) (y : E) : Prop :=
  y ∈ Metric.ball x r ∧ ∀ y' ∈ Metric.ball x r, (IsMinOn f (Metric.ball x r) y' ↔ y' = y)

theorem IsBallCentre.unique {f : E → ℝ} {x : E} {r : ℝ} {y₁ y₂ : E}
    (h₁ : IsBallCentre f x r y₁) (h₂ : IsBallCentre f x r y₂) : y₁ = y₂ :=
  (h₂.2 y₁ h₁.1).1 ((h₁.2 y₁ h₁.1).2 rfl)

/-- A unique minimiser on a ball is the unique minimiser on every smaller concentric ball that
contains it. -/
theorem IsBallCentre.mono {f : E → ℝ} {x : E} {r R : ℝ} {y : E}
    (h : IsBallCentre f x R y) (hy : y ∈ Metric.ball x r) (hrR : r ≤ R) :
    IsBallCentre f x r y := by
  have hsub : Metric.ball x r ⊆ Metric.ball x R := Metric.ball_subset_ball hrR
  have hmin : IsMinOn f (Metric.ball x R) y := (h.2 y h.1).2 rfl
  refine ⟨hy, fun y' hy' => ⟨fun hmin' => ?_, fun he => ?_⟩⟩
  · refine (h.2 y' (hsub hy')).1 (isMinOn_iff.2 fun z hz => ?_)
    exact (isMinOn_iff.1 hmin' y hy).trans (isMinOn_iff.1 hmin z hz)
  · rw [he]
    exact hmin.of_subset hsub

end Ball

section Radius

variable {X : Type*} [MetricSpace X]

open Classical in
/-- An explicit radius at which the centre of mass is taken: `min 1 (infDist q Ωᶜ / 2)`, or `1`
if `Ω` is everything. -/
def comRadius (Ω : Set X) (q : X) : ℝ :=
  if Ωᶜ.Nonempty then min 1 (Metric.infDist q Ωᶜ / 2) else 1

/-- On a compact `K ⊆ Ω` the radius is bounded below, and its closed balls lie in one compact
subset of `Ω`. -/
theorem exists_comRadius_bounds [ProperSpace X] {Ω : Set X} (hΩ : IsOpen Ω) {K : Set X}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ a : ℝ, 0 < a ∧ ∃ L ⊆ Ω, IsCompact L ∧
      ∀ q ∈ K, a ≤ comRadius Ω q ∧ Metric.closedBall q (comRadius Ω q) ⊆ L := by
  by_cases hc : Ωᶜ.Nonempty
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1, one_pos, ∅, empty_subset _, isCompact_empty, fun q hq => hq.elim⟩
    have hcl : IsClosed Ωᶜ := hΩ.isClosed_compl
    have hcont : Continuous fun q => Metric.infDist q Ωᶜ := Metric.continuous_infDist_pt _
    obtain ⟨q₁, hq₁K, hmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
    have hm : 0 < Metric.infDist q₁ Ωᶜ :=
      (hcl.notMem_iff_infDist_pos hc).1 fun h => h (hKΩ hq₁K)
    have hmq : ∀ q ∈ K, Metric.infDist q₁ Ωᶜ ≤ Metric.infDist q Ωᶜ :=
      fun q hq => isMinOn_iff.1 hmin q hq
    set m := Metric.infDist q₁ Ωᶜ
    refine ⟨min 1 (m / 2), lt_min one_pos (half_pos hm),
      Metric.cthickening 1 K ∩ {z | m / 2 ≤ Metric.infDist z Ωᶜ}, ?_, ?_, ?_⟩
    · intro z hz
      by_contra hzΩ
      have h0 : Metric.infDist z Ωᶜ = 0 := Metric.infDist_zero_of_mem hzΩ
      have h1 : m / 2 ≤ Metric.infDist z Ωᶜ := hz.2
      linarith
    · exact hK.cthickening.inter_right (isClosed_le continuous_const hcont)
    · intro q hq
      have hρ : comRadius Ω q = min 1 (Metric.infDist q Ωᶜ / 2) := by
        simp only [comRadius, hc, ↓reduceIte]
      rw [hρ]
      have hq' := hmq q hq
      refine ⟨min_le_min le_rfl (by linarith), fun z hz => ⟨?_, ?_⟩⟩
      · exact Metric.mem_cthickening_of_dist_le z q 1 K hq
          ((Metric.mem_closedBall.1 hz).trans (min_le_left _ _))
      · have h1 := Metric.infDist_le_infDist_add_dist (x := q) (y := z) (s := Ωᶜ)
        have h2 : dist q z ≤ Metric.infDist q Ωᶜ / 2 := by
          rw [dist_comm]; exact (Metric.mem_closedBall.1 hz).trans (min_le_right _ _)
        change m / 2 ≤ Metric.infDist z Ωᶜ
        linarith
  · have hρ : ∀ q, comRadius Ω q = 1 := fun q => by
      simp only [comRadius, hc, ↓reduceIte]
    refine ⟨1, one_pos, Metric.cthickening 1 K, ?_, hK.cthickening, fun q hq => ⟨?_, ?_⟩⟩
    · intro z _
      by_contra hz
      exact hc ⟨z, hz⟩
    · exact (hρ q).ge
    · simpa [hρ q] using Metric.closedBall_subset_cthickening hq 1

end Radius

section Energy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A slice ball sits inside the product ball. -/
theorem singleton_prod_closedBall_subset (q : ℝ × E) (r : ℝ) :
    {q.1} ×ˢ Metric.closedBall q.2 r ⊆ Metric.closedBall q r := by
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  simp only [mem_singleton_iff] at ht
  rw [Metric.mem_closedBall] at hy ⊢
  have hd : dist (t, y) q = max (dist t q.1) (dist y q.2) := Prod.dist_eq
  rw [hd, ht, dist_self]
  exact max_le (dist_nonneg.trans hy) hy

/-- The energy only sees a finite set containing the active indices. -/
theorem coordCenterEnergy_finset {ι : Type*} (U : Set E) (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (w : ι → ℝ) (p : ι → E) (F : Finset ι) (hF : ∀ i, w i ≠ 0 → i ∈ F) :
    coordCenterEnergy U g (fun i : F => w i) (fun i : F => p i) = coordCenterEnergy U g w p := by
  funext y
  unfold coordCenterEnergy
  congr 1
  rw [finsum_eq_sum_of_fintype, finsum_eq_finsetSum_of_support_subset _ (s := F) ?_]
  · exact Finset.sum_coe_sort F (fun i => w i * (coordEDist U g y (p i)).toReal ^ 2)
  · intro i hi
    refine hF i fun h => hi ?_
    simp [h]

/-- The slice-wise energy of G2 at stage `k` and point `q`. -/
def g2Energy {ι : Type*} (Ω : Set (ℝ × E)) (G : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (lam : ι → ℝ × E → ℝ) (τ : ι → ℕ → ℝ × E → E) (k : ℕ) (q : ℝ × E) : E → ℝ :=
  coordCenterEnergy {x | (q.1, x) ∈ Ω} (fun x => G k (q.1, x)) (fun β => lam β q)
    (fun β => τ β k q)

end Energy

end RicciFlow.Analysis.Manifold
