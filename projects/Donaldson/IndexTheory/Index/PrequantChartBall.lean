import IndexTheory.DeRham.DeRhamMayerVietoris
import IndexTheory.DeRham.DeRhamStarShaped
import IndexTheory.DeRham.DeRhamTheoremSkeleton
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Tactic.Linter

/-!
# Prequantization (S0, S5): chart balls and local primitives

For a manifold `M` modelled on a finite-dimensional real inner product space `E`:
* `chartBall E x r`: the preimage of the ball of radius `r` about `x` in the extended chart at `x`.
  Chart balls form a neighbourhood basis at `x` (`exists_chartBall_subset`), and when the ball
  lies in the chart target the chart image of the chart ball is that ball, a convex set
  (`coe_chartImage_chartBall`).
* `exists_primitive_chartBall`: a closed `(k+1)`-form restricted to a chart ball is exact there
  (the chart is a diffeomorphism onto a ball, and star-shaped open sets are exact).
* `exists_global_primitive`: for a closed `(k+1)`-form `Ω` and a point `x`, there is a global
  `k`-form `θ` with `dθ = Ω` on an open neighbourhood of `x` (cut-off of a primitive on a chart
  ball by a smooth bump function equal to `1` near `x`).
-/

noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory.Index.PrequantizationProof

open IndexTheory.DeRham

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

variable (E) in
/-- The chart ball of radius `r` about `x`: points of the chart source at `x` whose chart image
lies in the ball of radius `r` about the chart image of `x`. -/
def chartBall (x : M) (r : ℝ) : Opens M :=
  ⟨(extChartAt 𝓘(ℝ, E) x).source ∩
      extChartAt 𝓘(ℝ, E) x ⁻¹' Metric.ball (extChartAt 𝓘(ℝ, E) x x) r,
    isOpen_extChartAt_preimage' x Metric.isOpen_ball⟩

theorem mem_chartBall_iff {x y : M} {r : ℝ} :
    y ∈ chartBall E x r ↔ y ∈ (extChartAt 𝓘(ℝ, E) x).source ∧
      extChartAt 𝓘(ℝ, E) x y ∈ Metric.ball (extChartAt 𝓘(ℝ, E) x x) r :=
  Iff.rfl

theorem self_mem_chartBall (x : M) {r : ℝ} (hr : 0 < r) : x ∈ chartBall E x r :=
  ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩

theorem chartBall_subset_source (x : M) (r : ℝ) :
    (chartBall E x r : Set M) ⊆ (chartAt E x).source := fun _ hy => by
  rw [← extChartAt_source 𝓘(ℝ, E)]
  exact hy.1

/-- Chart balls with ball inside the chart target form a neighbourhood basis. -/
theorem exists_chartBall_subset (x : M) {s : Set M} (hs : s ∈ 𝓝 x) :
    ∃ r > 0, Metric.ball (extChartAt 𝓘(ℝ, E) x x) r ⊆ (extChartAt 𝓘(ℝ, E) x).target ∧
      (chartBall E x r : Set M) ⊆ s := by
  set e := extChartAt 𝓘(ℝ, E) x with he
  have h1 : e.target ∈ 𝓝 (e x) := extChartAt_target_mem_nhds x
  have h2 : e.symm ⁻¹' s ∈ 𝓝 (e x) := by
    apply (continuousAt_extChartAt_symm x).preimage_mem_nhds
    rw [extChartAt_to_inv x]
    exact hs
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem h1 h2)
  refine ⟨r, hr, fun z hz => (hball hz).1, fun y hy => ?_⟩
  have h := (hball hy.2).2
  rwa [mem_preimage, e.left_inv hy.1] at h

/-- A point of the ball (inside the chart target) pulls back into the chart ball. -/
theorem symm_mem_chartBall {x : M} {r : ℝ}
    (hb : Metric.ball (extChartAt 𝓘(ℝ, E) x x) r ⊆ (extChartAt 𝓘(ℝ, E) x).target) {z : E}
    (hz : z ∈ Metric.ball (extChartAt 𝓘(ℝ, E) x x) r) :
    (extChartAt 𝓘(ℝ, E) x).symm z ∈ chartBall E x r := by
  refine ⟨(extChartAt 𝓘(ℝ, E) x).map_target (hb hz), ?_⟩
  rw [mem_preimage, (extChartAt 𝓘(ℝ, E) x).right_inv (hb hz)]
  exact hz

/-- The chart image of a chart ball (with ball inside the chart target) is the ball. -/
theorem coe_chartImage_chartBall {x : M} {r : ℝ}
    (hb : Metric.ball (extChartAt 𝓘(ℝ, E) x x) r ⊆ (extChartAt 𝓘(ℝ, E) x).target) :
    (chartImage 𝓘(ℝ, E) x (chartBall E x r) : Set E) = Metric.ball (extChartAt 𝓘(ℝ, E) x x) r := by
  ext z
  constructor
  · rintro ⟨hzt, hz⟩
    have h := hz.2
    rwa [mem_preimage, (extChartAt 𝓘(ℝ, E) x).right_inv hzt] at h
  · intro hz
    exact ⟨hb hz, symm_mem_chartBall hb hz⟩

theorem starConvex_chartImage_chartBall {x : M} {r : ℝ} (hr : 0 < r)
    (hb : Metric.ball (extChartAt 𝓘(ℝ, E) x x) r ⊆ (extChartAt 𝓘(ℝ, E) x).target) :
    StarConvex ℝ (extChartAt 𝓘(ℝ, E) x x) (chartImage 𝓘(ℝ, E) x (chartBall E x r) : Set E) := by
  rw [coe_chartImage_chartBall hb]
  exact (convex_ball _ _).starConvex (Metric.mem_ball_self hr)

theorem mem_chartImage_chartBall {x : M} {r : ℝ} (hr : 0 < r)
    (hb : Metric.ball (extChartAt 𝓘(ℝ, E) x x) r ⊆ (extChartAt 𝓘(ℝ, E) x).target) :
    extChartAt 𝓘(ℝ, E) x x ∈ chartImage 𝓘(ℝ, E) x (chartBall E x r) := by
  change extChartAt 𝓘(ℝ, E) x x ∈ (chartImage 𝓘(ℝ, E) x (chartBall E x r) : Set E)
  rw [coe_chartImage_chartBall hb]
  exact Metric.mem_ball_self hr

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Poincaré lemma on a chart ball.** -/
theorem exists_primitive_chartBall {k : ℕ} (Ω : DifferentialForm 𝓘(ℝ, E) M (k + 1))
    (hΩ : DifferentialForm.exteriorDerivative Ω = 0) (x : M) {r : ℝ} (hr : 0 < r)
    (hb : Metric.ball (extChartAt 𝓘(ℝ, E) x x) r ⊆ (extChartAt 𝓘(ℝ, E) x).target) :
    ∃ β : DifferentialForm 𝓘(ℝ, E) (chartBall E x r) k,
      DifferentialForm.exteriorDerivative β = restrictOpens 𝓘(ℝ, E) (chartBall E x r) (k + 1) Ω := by
  refine exists_exteriorDerivative_eq_of_diffeomorph
    (chartDiffeomorph 𝓘(ℝ, E) x (chartBall E x r) (chartBall_subset_source (E := E) x r))
    (fun β hβ => exists_exteriorDerivative_eq_of_starConvex _
      (starConvex_chartImage_chartBall hr hb) β hβ) _ ?_
  rw [exteriorDerivative_restrictOpens, hΩ, map_zero]

variable [FiniteDimensional ℝ E] [T2Space M]

/-- **Global primitive near a point.** A closed `(k+1)`-form agrees, on an open neighbourhood of
any given point, with the exterior derivative of a global `k`-form. -/
theorem exists_global_primitive {k : ℕ} (Ω : DifferentialForm 𝓘(ℝ, E) M (k + 1))
    (hΩ : DifferentialForm.exteriorDerivative Ω = 0) (x : M) :
    ∃ (θ : DifferentialForm 𝓘(ℝ, E) M k) (N : Set M), IsOpen N ∧ x ∈ N ∧
      ∀ y ∈ N, DifferentialForm.exteriorDerivative θ y = Ω y := by
  obtain ⟨r, hr, hb, -⟩ := exists_chartBall_subset (E := E) x (Filter.univ_mem (f := 𝓝 x))
  set D := chartBall E x r with hD
  obtain ⟨β, hβ⟩ := exists_primitive_chartBall Ω hΩ x hr hb
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x).mem_iff.mp
    (D.isOpen.mem_nhds (self_mem_chartBall (E := E) x hr))
  have hsm : ∀ y, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞
      (formCoord 𝓘(ℝ, E) y (fun z => ρ z • extendByZero 𝓘(ℝ, E) β z)) y := by
    intro y
    refine contMDiffAt_formCoord_smul_extendByZero 𝓘(ℝ, E) β ρ ρ.contMDiff ?_
    by_cases hy : y ∈ D
    · exact Or.inl hy
    · exact Or.inr fun h => hy (hρ h)
  let θ := formOfCoord 𝓘(ℝ, E) _ hsm
  obtain ⟨N₀, hN₀ρ, hN₀o, hxN₀⟩ := mem_nhds_iff.mp ρ.eventuallyEq_one
  let O : Opens M := ⟨N₀ ∩ D, hN₀o.inter D.isOpen⟩
  have hOD : O ≤ D := fun _ hy => hy.2
  refine ⟨θ, O, O.isOpen, ⟨hxN₀, self_mem_chartBall (E := E) x hr⟩, fun y hy => ?_⟩
  have hres : restrictOpens 𝓘(ℝ, E) O k θ = restrictIncl 𝓘(ℝ, E) hOD k β := by
    apply ContMDiffSection.ext
    intro p
    rw [restrictOpens_apply, restrictIncl_apply]
    change ρ p • extendByZero 𝓘(ℝ, E) β p = extendByZero 𝓘(ℝ, E) β p
    rw [show ρ p = 1 from hN₀ρ p.2.1, one_smul]
  have h := congrArg DifferentialForm.exteriorDerivative hres
  rw [exteriorDerivative_restrictOpens, exteriorDerivative_restrictIncl, hβ,
    restrictIncl_restrictOpens] at h
  have h' := congrArg (fun α => α ⟨y, hy⟩) h
  simp only [restrictOpens_apply] at h'
  exact h'

end IndexTheory.Index.PrequantizationProof

#lint- only unusedArguments simpNF checkType synTaut
