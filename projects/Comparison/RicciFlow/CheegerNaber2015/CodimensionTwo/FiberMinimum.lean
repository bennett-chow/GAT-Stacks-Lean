import RicciFlow.CheegerNaber2015.HarmonicRadius.ScaleLaws
import RicciFlow.CheegerNaber2015.Splitting.SingularScale
import Mathlib.Topology.Semicontinuity.Basic

/-! An attained interior harmonic-radius minimum on a fiber, as needed in (5.5). -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry
open Geometry.Riemannian

local notation "Euc" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
  [SigmaCompactSpace M] [NeZero (Module.finrank ℝ (Euc n))]

/-- If the outer part of the fiber has radius at least b and the fiber has
one point below b, a minimum of the actual harmonic radius on the whole
open unit fiber is attained in the smaller ball. -/
theorem exists_interior_harmonicRadius_min_on_fiber
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M)
    {F : Type*} [TopologicalSpace F] [T1Space F] (u : M → F) (s : F)
    (hu : ContinuousOn u (riemannianBallOf g p 2))
    {ρ : ℝ} (hρ : ρ ≤ 1) {b : ℝ≥0∞}
    (houter : ∀ y ∈ closure (riemannianBallOf g p 1), u y = s →
      y ∉ riemannianBallOf g p ρ → b ≤ harmonicRadius g y)
    {w : M} (hw : w ∈ riemannianBallOf g p 1) (hws : u w = s) (hwb : harmonicRadius g w < b) :
    ∃ x ∈ riemannianBallOf g p ρ, x ∈ riemannianBallOf g p 1 ∧ u x = s ∧
      harmonicRadius g x ≤ harmonicRadius g w ∧
      IsMinOn (harmonicRadius g) (riemannianBallOf g p 1 ∩ u ⁻¹' {s}) x := by
  let K := closure (riemannianBallOf g p 1)
  let S := K ∩ u ⁻¹' {s}
  have hK : IsCompact K := hg.isCompact_closure_ball p 1
  have hKsub : K ⊆ riemannianBallOf g p 2 := by
    have hclosed : IsClosed {x | riemannianEDistOf g p x ≤ ENNReal.ofReal 1} :=
      isClosed_le (continuous_riemannianEDist g p) continuous_const
    have hsub := closure_minimal (s := riemannianBallOf g p 1)
      (t := {x | riemannianEDistOf g p x ≤ ENNReal.ofReal 1})
      (fun y hy => (show riemannianEDistOf g p y < ENNReal.ofReal 1 from hy).le) hclosed
    exact fun y hy => (hsub hy).trans_lt (by norm_num : ENNReal.ofReal 1 < ENNReal.ofReal 2)
  have hSc : IsCompact S := hK.of_isClosed_subset
    ((hu.mono hKsub).preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton)
    inter_subset_left
  have hwS : w ∈ S := ⟨subset_closure hw, hws⟩
  obtain ⟨x, hx, hmin⟩ := exists_isMinOn_harmonicRadius_of_isCompact g ⟨w, hwS⟩ hSc
  have hle : harmonicRadius g x ≤ harmonicRadius g w := hmin hwS
  have hxsmall : x ∈ riemannianBallOf g p ρ :=
    by_contradiction (fun h => (hle.trans_lt hwb).not_ge (houter x hx.1 hx.2 h))
  exact ⟨x, hxsmall, riemannianBallOf_mono g p hρ hxsmall, hx.2, hle,
    fun y hy => hmin ⟨subset_closure hy.1, hy.2⟩⟩

end DifferentialGeometry
