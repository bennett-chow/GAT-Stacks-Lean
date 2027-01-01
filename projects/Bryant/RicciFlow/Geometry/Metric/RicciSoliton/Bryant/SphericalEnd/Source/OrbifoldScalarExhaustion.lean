/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.CompactSublevelSlope
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InwardScalarCurve
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.OrbifoldNormalization

/-! # The unnormalized cylindrical scalar limit on an orbifold

Use Hamilton's steady identities on each centered uniformizer and compare
`f - k/R` on compact superlevels of the positive scalar curvature. This
recovers both exhaustion and the leading coefficient before selecting a
regular exterior or constructing any complete orbifold gradient flow.
The leading coefficient is multiplied by the Hamilton energy of the given metric.
-/

open Set Filter Manifold BryantBlueprint
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Analysis DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
noncomputable section
namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] {A : Atlas X}
variable (g : RiemannianMetric A)

/-- The scalar Laplacian in the centered uniformizer at its origin. -/
def RiemannianMetric.scalarLaplacian (p : X) : ℝ :=
  ΔG (g.lift p) ⟨metricScalarAt (g.lift p), metricScalar_smooth (g.lift p)⟩ (A.chart p).origin

/-- The squared Ricci norm in the centered uniformizer at its origin. -/
def RiemannianMetric.ricciNormSq (p : X) : ℝ :=
  normSq0S (g.lift p) (A.chart p).origin 2 (metricRicciAt (g.lift p) (A.chart p).origin)

variable {g} {f : SmoothFunction A} [T2Space X] [ConnectedSpace X] [NoncompactSpace X]

omit [T2Space X] in
private theorem positive_scalar_of_cylindrical_ratios
    (hs : ∀ p, gradientRicciSoliton (g.lift p) (-(f.lift p)) 0)
    (hR : Tendsto g.scalar (cocompact X) (𝓝 0))
    (hRic : Tendsto (fun x => g.ricciNormSq x / g.scalar x ^ 2) (cocompact X) (𝓝 (1 / 3 : ℝ)))
    (x : X) : 0 < g.scalar x := by
  have hmin (p : X) (hp : ∀ y, g.scalar p ≤ g.scalar y) : False := by
    have he := scalar_eq_of_global_minimum hs p hp
    have hc : Tendsto g.scalar (cocompact X) (𝓝 (g.scalar p)) :=
      tendsto_const_nhds.congr fun y => (he y).symm
    have hz := tendsto_nhds_unique hc hR
    obtain ⟨y,hy⟩ := (hRic.eventually_const_lt (by norm_num : (0 : ℝ) < 1/3)).exists
    simp only [he y,hz,zero_pow (by decide : 2 ≠ 0),div_zero,lt_self_iff_false] at hy
  have hn (z : X) : 0 ≤ g.scalar z := by
    by_contra! hz
    obtain ⟨p,hp⟩ := g.continuous_scalar.exists_forall_le' z
      ((hR.eventually_const_lt hz).mono fun _ h => h.le)
    exact hmin p hp
  exact (hn x).lt_of_ne fun hx => hmin x fun y => hx ▸ hn y

/-- On the original orbifold, positivity and exhaustion follow from cylindrical
spatial curvature limits. The scalar times the potential tends to three halves
of the original Hamilton energy. -/
theorem raw_and_scalar_leading_of_cylindrical_curvature
    (hs : ∀ p, gradientRicciSoliton (g.lift p) (-(f.lift p)) 0)
    (hR : Tendsto g.scalar (cocompact X) (𝓝 0))
    (hLap : Tendsto (fun x => g.scalarLaplacian x / g.scalar x ^ 2) (cocompact X) (𝓝 0))
    (hRic : Tendsto (fun x => g.ricciNormSq x / g.scalar x ^ 2) (cocompact X) (𝓝 (1 / 3 : ℝ))) :
    (∀ x, 0 < g.scalar x) ∧ Tendsto (f : X → ℝ) (cocompact X) atTop ∧
      ∃ C > 0, (∀ x, g.scalar x + g.energy f x = C) ∧
        Tendsto (fun x => f x * g.scalar x) (cocompact X) (𝓝 (3 * C / 2)) := by
  have hpos := positive_scalar_of_cylindrical_ratios hs hR hRic
  obtain ⟨C,hC⟩ := constant_hamilton_energy hs
  obtain ⟨o⟩ := (inferInstance : Nonempty X)
  have hCpos : 0 < C := (hC o) ▸ add_pos_of_pos_of_nonneg (hpos o)
    (metric_inner_self_nonneg (g.lift o) (A.chart o).origin _)
  let w := fun x => (g.scalar x)⁻¹
  let u := fun x => g.scalarLaplacian x / g.scalar x ^ 2 + 2 * (g.ricciNormSq x / g.scalar x ^ 2)
  have hw : Tendsto w (cocompact X) atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hR,Eventually.of_forall hpos⟩)
  have hu : Tendsto u (cocompact X) (𝓝 (2 / 3 : ℝ)) := by
    simpa only [zero_add, show 2 * (1 / 3 : ℝ) = 2/3 by ring] using
      hLap.add ((tendsto_const_nhds (x := (2 : ℝ))).mul hRic)
  have hv : Tendsto (g.energy f) (cocompact X) (𝓝 C) := by
    have h := (tendsto_const_nhds (x := C)).sub hR
    rw [sub_zero] at h
    exact h.congr fun x => by linarith only [hC x]
  have ratio := tendsto_ratio_of_inward_derivatives
    (g.continuous_scalar.inv₀ fun p => (hpos p).ne') f.continuous hw (by norm_num : (0 : ℝ) < 2/3)
    hu hv (Eventually.of_forall fun p => by
      let c := A.chart p
      have hRp : metricScalarAt (g.lift p) c.origin ≠ 0 := (hpos p).ne'
      obtain ⟨γ,hγ,h₁,h₂⟩ := exists_inward_scalar_curve (hs p) c.origin hRp
      refine ⟨c.project ∘ γ, ?_, ?_, ?_⟩
      · rw [Function.comp_apply,hγ]
        exact A.center p
      · change HasDerivAt (fun t => (g.scalar ((A.chart p).project (γ t)))⁻¹) (-u p) 0
        simp_rw [g.scalar_project]
        exact h₁
      · exact h₂)
  have hlead : Tendsto (fun x => f x * g.scalar x) (cocompact X) (𝓝 (3 * C / 2)) := by
    simpa only [Pi.inv_apply,w,div_inv_eq_mul,show C / (2 / 3 : ℝ) = 3*C/2 by ring] using ratio
  refine ⟨hpos, ?_, C,hCpos,hC,hlead⟩
  have hco := hlead.pos_mul_atTop (by positivity : 0 < 3 * C / 2) hw
  exact hco.congr fun x => by simp [w,(hpos x).ne']

end BryantOrbifold
