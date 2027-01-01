/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.ScalarPositivity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.GeometricModel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Energy

/-! # Hamilton normalization on the original effective orbifold -/

open Set Filter Manifold BryantBlueprint
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
noncomputable section
namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] {A : Atlas X}

theorem Chart.connected_domain (c : Chart X) : ConnectedSpace c.Domain := by
  apply isConnected_iff_connectedSpace.mp
  exact (convex_ball (0 : V) c.radius).isConnected ⟨0, Metric.mem_ball_self c.radius_pos⟩

/-- The same positive factor scales each lift. The tensor transition laws remain exact. -/
def RiemannianMetric.rescale (g : RiemannianMetric A) (C : ℝ) (hC : 0 < C) :
    RiemannianMetric A where
  lift p := scaleMetric C hC (g.lift p)
  invariant p γ z v w := by
    exact congrArg (C * ·) (g.invariant p γ z v w)
  change_inner p q u v T z hz a b := by
    simp only [scaleMetric_inner, g.change_inner p q u v T z hz a b]

def SmoothFunction.subConstant (f : SmoothFunction A) (a : ℝ) : SmoothFunction A where
  value x := f x - a
  smooth_lift p := (f.smooth_lift p).sub contMDiff_const

theorem SmoothFunction.subConstant_lift (f : SmoothFunction A) (a : ℝ) (p : X) :
    (f.subConstant a).lift p = f.lift p - ContMDiffMap.const a := rfl

variable {g : RiemannianMetric A} {f : SmoothFunction A}

theorem constant_hamilton_energy [PreconnectedSpace X] [Nonempty X]
    (hsol : ∀ p, gradientRicciSoliton (g.lift p) (-(f.lift p)) 0) :
    ∃ C, ∀ x, g.scalar x + g.energy f x = C := by
  let H := fun x => g.scalar x + g.energy f x
  have hloc : IsLocallyConstant H := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro p
    let c := A.chart p
    let : ConnectedSpace c.Domain := c.connected_domain
    obtain ⟨K, hK⟩ := constant_hamiltonEnergy (hsol p)
    have hp (z : c.Domain) : H (c.project z) = K := by
      change g.scalar ((A.chart p).project z) + g.energy f ((A.chart p).project z) = _
      rw [g.scalar_project, g.energy_project]
      exact hK z
    have hl := (c.eventually_project_iff c.origin (fun y => H y = H p)).mpr
      (Eventually.of_forall fun z => by
        rw [hp, ← hp c.origin]
        exact congrArg H (A.center p))
    simpa only [c, A.center] using hl
  obtain ⟨C, hC⟩ := hloc.exists_eq_const
  exact ⟨C, fun x => congrFun hC x⟩

/-- The strong minimum principle on the centered uniformizers gives constancy on
the connected underlying orbifold whenever the scalar curvature attains its minimum. -/
theorem scalar_eq_of_global_minimum [ConnectedSpace X]
    (hsol : ∀ p, gradientRicciSoliton (g.lift p) (-(f.lift p)) 0)
    (p : X) (hp : ∀ y, g.scalar p ≤ g.scalar y) (q : X) : g.scalar q = g.scalar p := by
  let S := {q | g.scalar q = g.scalar p}
  have hclosed : IsClosed S := isClosed_eq g.continuous_scalar continuous_const
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    let c := A.chart y
    let : ConnectedSpace c.Domain := c.connected_domain
    have hmin (z : c.Domain) : metricScalarAt (g.lift y) c.origin ≤
        metricScalarAt (g.lift y) z := by
      change g.scalar y ≤ _
      rw [show g.scalar y = g.scalar p from hy, ← g.scalar_project]
      exact hp (c.project z)
    have heq := (c.eventually_project_iff c.origin (fun q => q ∈ S)).mpr
      (Eventually.of_forall fun z => by
        change g.scalar ((A.chart y).project z) = g.scalar p
        rw [g.scalar_project, scalar_eq_of_attained_min (hsol y) c.origin hmin z]
        exact hy)
    change ∀ᶠ q in 𝓝 y, q ∈ S
    simpa only [c, A.center] using heq
  have hU := (show IsClopen S from ⟨hclosed, hopen⟩).eq_univ ⟨p, rfl⟩
  change q ∈ S
  rw [hU]
  exact mem_univ _

theorem positive_scalar_of_positive_end [ConnectedSpace X] [NoncompactSpace X]
    (hsol : ∀ p, gradientRicciSoliton (g.lift p) (-(f.lift p)) 0)
    (hend : ∀ᶠ x in cocompact X, 0 < g.scalar x) (x : X) : 0 < g.scalar x := by
  by_contra! hx
  obtain ⟨p, hp⟩ := g.continuous_scalar.exists_forall_le' x (hend.mono fun _ h => hx.trans h.le)
  obtain ⟨q, hq⟩ := hend.exists
  linarith only [scalar_eq_of_global_minimum hsol p hp q, hp x, hx, hq]

/-- One minimizer and one global scale give the normalized chart equations everywhere. -/
theorem exists_normalized [ConnectedSpace X]
    (hsol : ∀ p, gradientRicciSoliton (g.lift p) (-(f.lift p)) 0)
    (hR : ∀ x, 0 < g.scalar x) (hco : Tendsto f (cocompact X) atTop) :
    ∃ (p : X) (C : ℝ) (hC : 0 < C), (∀ x, f p ≤ f x) ∧ (∀ x, g.scalar x + g.energy f x = C) ∧
      SolitonEquations (g.rescale C hC) (f.subConstant (f p)) ∧
      IsProperMap (f.subConstant (f p) : X → ℝ) ∧ f.subConstant (f p) p = 0 := by
  obtain ⟨p, hp⟩ := f.continuous.exists_forall_le hco
  obtain ⟨C, hC⟩ := constant_hamilton_energy hsol
  have hpos : 0 < C := (hC p) ▸ add_pos_of_pos_of_nonneg (hR p)
    (metric_inner_self_nonneg (g.lift p) (A.chart p).origin _)
  refine ⟨p, C, hpos, hp, hC, ?_, ?_, sub_self _⟩
  · intro y
    rw [f.subConstant_lift]
    refine ⟨⟨steady_scale_shift (hsol y) (f p) hpos, ?_⟩, fun z => sub_nonneg.mpr (hp _), ?_⟩
    · intro z
      change hamiltonEnergy (scaleMetric C hpos (g.lift y))
        (f.lift y - ContMDiffMap.const (f p)) z = 1
      rw [hamiltonEnergy_scale_shift]
      have h := hC ((A.chart y).project z)
      rw [g.scalar_project, g.energy_project] at h
      rw [show hamiltonEnergy (g.lift y) (f.lift y) z = C from h, inv_mul_cancel₀ hpos.ne']
    · intro z
      change 0 < metricScalarAt (scaleMetric C hpos (g.lift y)) z
      rw [metricScalarAt_scaleMetric, ← g.scalar_project]
      exact mul_pos (inv_pos.mpr hpos) (hR _)
  · apply isProperMap_iff_tendsto_cocompact.mpr
    exact ⟨(f.subConstant (f p)).continuous,
      (tendsto_atTop_add_const_right _ (-f p) hco).mono_right atTop_le_cocompact⟩

end BryantOrbifold
