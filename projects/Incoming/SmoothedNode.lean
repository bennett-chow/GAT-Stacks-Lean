/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SmoothedNodeInputs

/-! # An actual implicit node from the scalar and geometric smoothings -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ComplexManifold.PotentialCurrent DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Matrix ComplexOrder
local notation "d" => Module.finrank ℂ E
local notation "ι" => Fin d

variable {S Λ : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩

omit [FiniteDimensional ℂ E] [CompactSpace G] [T2Space G] in
private theorem polar_inner (g : SmoothRiemannianMetric I G) (x : G) (v w : E) :
    g.inner x v w = (g.inner x (v + w) (v + w) - g.inner x v v - g.inner x w w) / 2 := by
  let a : TangentSpace I x := v
  let b : TangentSpace I x := w
  change g.inner x a b = (g.inner x (a + b) (a + b) - g.inner x a a - g.inner x b b) / 2
  simp only [map_add, _root_.add_apply, g.symm x b a]
  ring

omit [FiniteDimensional ℂ E] [CompactSpace G] [T2Space G] in
private theorem chart_metric_limit (Ω : TopologicalSpace.Opens G)
    (q : SmoothRiemannianMetric I Ω) (x : Ω) (e : Module.Basis ι ℂ E)
    (g : ℕ → SmoothRiemannianMetric I G) (H : ℕ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ)
    (lim : Tendsto H atTop (𝓝 A)) (pair : FrameQuadratic e q x A)
    (hg : ∀ᶠ j in atTop, FrameQuadratic e (g j) x.val (H j)) (v w : E) :
    Tendsto (fun j => (g j).inner x.val v w) atTop (𝓝 (q.inner x v w)) := by
  have diag (z : E) : Tendsto (fun j => (g j).inner x.val z z) atTop (𝓝 (q.inner x z z)) := by
    let a := star (e.equivFun z)
    have cont : Continuous (fun M : Matrix ι ι ℂ => M.chartValue a) := by
      simp only [Matrix.chartValue, dotProduct, Matrix.mulVec]
      fun_prop
    rw [pair]
    refine ((cont.tendsto A).comp lim |>.const_mul 2).congr' ?_
    filter_upwards [hg] with j hj
    exact (hj z).symm
  simp_rw [polar_inner _ _ v w]
  exact (((diag (v + w)).sub (diag v)).sub (diag w)).div_const 2

variable [TopologicalSpace S] [MeasurableSpace S] [T2Space S] [CompactSpace S] [BorelSpace S]

/-- Realize the existing implicit solution and obtain a positive global
comparison. No preselected metric limit is used. -/
theorem smoothed_node (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (C : RegularMassChart Ω S d) (e : Ω → Module.Basis ι ℂ E)
    (h : SmoothRiemannianMetric J B) (f : G → B)
    (A : Form E Ω 2) (L : Λ → Real.LeviMean S) (σ μ : Measure Ω)
    [μ.IsOpenPosMeasure] (r : Ω → ℝ) (P : Set (Ω → ℝ)) (m : (Ω → ℝ) → Measure Ω) :
    SmoothedNode Ω C e h f A L σ μ r P m := by
  intro kh hol κ hk curv coords closed W _ _ _ model frame₀ u ru hu q herm form law t v V ht
    cv seq smooth w sol
  obtain ⟨rw₀, l, strict, limit⟩ :=
    (interior_selection C L σ μ t v V seq).2 P m model ht cv w sol
  obtain ⟨p, hw, kg, ep, mp, pair⟩ := centered_metric C A e coords closed L σ μ r P m
    model frame₀ u ru hu q herm form law w rw₀
  obtain ⟨a, b, c, D, M, g, y, err, ha, hb, hc, hD, hM, step, vanish, bg⟩ := smooth
  obtain ⟨δ, hd, cmp⟩ := pointwise_recovery (E := E) h f kh hol κ a b c D M hk curv ha hb hc hD hM
  refine ⟨p, hw, kg, ep, mp, δ, hd, cmp (g ∘ l) (y ∘ l) (err ∘ l) (fun j => step (l j))
    (vanish.comp strict.tendsto_atTop) Ω p ?_⟩
  intro x
  obtain ⟨B₀, hB, quad⟩ := bg x
  exact chart_metric_limit Ω p x (e x) (g ∘ l) _ _ (limit x B₀ hB) (pair x)
    (strict.tendsto_atTop.eventually quad)

end MMPCheck.Projective
end
