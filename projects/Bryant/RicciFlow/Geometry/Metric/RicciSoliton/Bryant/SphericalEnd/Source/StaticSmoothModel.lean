/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrdinaryExclusion
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScalarDichotomy
import RicciFlow.Bamler.MetricFlow.TangentFlowFullWindow

/-! # The ordinary Ricci-flat case in the original smooth singularity model

The stationary slice knows its topology and length metric. We pull back
one actual slice distance to compare the two physical heat measures.
-/
open Set MeasureTheory Bamler MetricFlow Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Connection
open scoped ENNReal Manifold ContDiff Topology
noncomputable section
universe u
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

private theorem tangent_restrict {J K : Set ℝ} (F : MetricFlow.{u} J)
    (h : K ⊆ J) (h' : J ⊆ K) (t : K) (q : (F.restrict h).Slice t)
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) :
    (F.restrict h).IsTangentFlowAtInfinity t q Q ↔
      F.IsTangentFlowAtInfinity ⟨t, h t.2⟩ q Q := by
  obtain rfl := Subset.antisymm h h'
  exact Iff.rfl

/-- A complete connected four-dimensional Ricci-flat manifold with the ordinary
heat operator cannot satisfy the metric-only cylindrical source hypothesis. -/
theorem not_cylindricalSourceData_ordinary_of_ricciFlat [ConnectedSpace M]
    (hg : RiemannianMetricComplete g)
    (hR : ∀ x (v w : TangentSpace I₄ x), ricciTensor g x v w = 0) :
    ¬ CylindricalSourceData M (riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ, ℝ) ∞)
      (laplacian (LeviCivita g) g) := by
  rintro ⟨P, _, ⟨s, q, Q, hT, hQ⟩, h, e, he⟩
  let t : Iio (0 : ℝ) := ⟨s, P.subset s.2⟩
  let p := (e t).symm q
  let : MetricSpace M := (e t).isEmbedding.comapMetricSpace (e t)
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc 4) M
  have hd (r : Iio (0 : ℝ)) (x y : M) : edist (e r x) (e r y) = edist x y :=
    (he.distance r x y).trans (he.distance t x y).symm
  have hdom := SphericalEnd.physicalHeatDepthDomination_of_ricciFlat g hg hR e he rfl t p
  have hnot := SphericalEnd.not_round_tangentAtInfinity_of_physical_heat_domination e t p hd hdom hQ
  apply hnot
  change (P.flow.restrict h).IsTangentFlowAtInfinity t ((e t) ((e t).symm q)) Q
  have hq : e t ((e t).symm q) = q := (e t).apply_symm_apply q
  exact (congrArg (fun z : (P.flow.restrict h).Slice t =>
    (P.flow.restrict h).IsTangentFlowAtInfinity t z Q) hq).mpr
    ((tangent_restrict P.flow h P.subset t q Q).mpr
      (MetricFlowPair.isTangentFlowAtInfinity_iff.mp hT))

/-- The ordinary case of the Ricci-flat alternative is impossible for the
raw smooth model, with no density or marked convergence assumptions. -/
theorem SmoothCylindricalModel.false_of_ricciFlat_of_zero_gradient (H : SmoothCylindricalModel g f)
    (hR : ∀ x, metricRicciAt g x = 0) (hf : ∀ x, gradFun g f x = 0) : False := by
  let := H.connected
  apply not_cylindricalSourceData_ordinary_of_ricciFlat H.complete (fun x v w => by
    rw [← metricRicciAt_apply_eq_ricciTensor, hR]
    rfl)
  simpa only [hf, map_zero, zero_apply, add_zero] using H.limits

/-- If the original smooth soliton has even one critical point, its scalar curvature
is positive everywhere. In the Ricci-flat alternative Hamilton's identity would
make its entire gradient vanish. -/
theorem SmoothCylindricalModel.scalar_pos_of_critical (H : SmoothCylindricalModel g f)
    {o : M} (ho : gradFun g f o = 0) (x : M) : 0 < metricScalarAt g x := by
  obtain h | h := H.positive_scalar_or_ricci_flat
  · exact h x
  have hS (p : M) : metricScalarAt g p = 0 := by
    apply metricScalarAt_eq_zero_of_ricciTensor_eq_zero g p
    intro v w
    rw [← metricRicciAt_apply_eq_ricciTensor, h]
    rfl
  obtain ⟨C, _, hE, _⟩ := H.exists_energy_and_gradient_bound
  have hzero := hE o
  simp only [hamiltonEnergy, normGradSqFun, hS, ho, map_zero, add_zero] at hzero
  apply False.elim (H.false_of_ricciFlat_of_zero_gradient h ?_)
  intro y
  by_contra hy
  have hpos := g.pos y _ hy
  have hyE := hE y
  simp only [hamiltonEnergy, hS, zero_add, normGradSqFun] at hyE
  linarith

end BryantBlueprint
