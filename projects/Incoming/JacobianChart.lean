/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the pulled back volume in ambient coordinates.
-/
import JacobianRatio
import PullbackBlock

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open Matrix
open scoped Matrix ComplexOrder
local notation "JJ" => canonicalRealTangentJ (E := E) (M := N)

set_option maxHeartbeats 600000 in
-- Typecheck the product of rectangular matrices with the Gram adjoint.
private theorem continuous_det_aux {F : Type*} [TopologicalSpace F] {x : F}
    {n m : ℕ} {A : F → Matrix (Fin m) (Fin n) ℂ} {H : F → Matrix (Fin m) (Fin m) ℂ}
    (ca : ContinuousAt A x) (ch : ContinuousAt H x) :
    ContinuousAt (fun y => ((A y)ᴴ * H y * A y).det.re) x := by
  let f := fun p : Matrix (Fin m) (Fin n) ℂ × Matrix (Fin m) (Fin m) ℂ =>
    (p.1ᴴ * p.2 * p.1).det.re
  have c : Continuous f := Complex.continuous_re.comp
    (((continuous_fst.matrix_conjTranspose.matrix_mul continuous_snd).matrix_mul
      continuous_fst).matrix_det)
  change ContinuousAt (f ∘ (fun y => (A y, H y))) x
  exact c.continuousAt.comp (ca.prodMk ch)

set_option maxHeartbeats 600000 in
-- Match the determinants in the chart and the underlying complex frame.
omit [T2Space N] [SigmaCompactSpace N] in
/-- The ambient Jacobian is the prescribed top-power ratio. To obtain
its chart formula one needs only the diagonal pairing of the form with
the differential of the holomorphic coordinate map. -/
theorem jacobian_chart (h : SmoothRiemannianMetric II N) (hk : CanonicalKahlerPotential.IsKahler h)
    {γ : Form E N 2} (hγ : IsClosedReal11 γ)
    (hchart : ∀ p : N,
      let c := chartAt E p
      ∃ (m : ℕ) (u : Fin m → E → ℂ) (H : E → Matrix (Fin m) (Fin m) ℂ),
        ContinuousAt H (c p) ∧ ∀ᶠ z in 𝓝 (c p), (∀ i, AnalyticAt ℂ (u i) z) ∧ (H z).PosDef ∧
          let x := c.symm z
          let D := mfderiv II II c.symm z
          let A := fderiv ℂ (fun y i => u i y) z
          ∀ w, γ x ![D w, JJ x (D w)] = (star (A w) ⬝ᵥ H z *ᵥ A w).re) :
    AmbientGram E (ambientJacobian h γ) := by
  let J := ambientJacobian h γ
  let e := Module.finBasis ℂ E
  have patch (p : N) :
      let c := chartAt E p
      ∃ (m : ℕ) (u : Fin m → E → ℂ) (H : E → Matrix (Fin m) (Fin m) ℂ) (w : E → ℝ),
        let A := ambientColumns u e
        ContinuousAt H (c p) ∧ ContinuousAt w (c p) ∧ 0 < w (c p) ∧
        ∀ᶠ z in 𝓝 (c p), (∀ i, AnalyticAt ℂ (u i) z) ∧ (H z).PosDef ∧
          J (c.symm z) = w z * ((A z)ᴴ * H z * A z).det.re := by
    intro c
    obtain ⟨m, u, H, ch, he⟩ := hchart p
    let ρ := MixedTrace.chartGramDensity h c (complexRealBasis e)
    obtain ⟨cr, pr⟩ := chart_denominator h p
    have hp : c p ∈ c.target := c.map_source (mem_chart_source E p)
    have hr : ContinuousAt ρ (c p) := cr.continuousAt (c.open_target.mem_nhds hp)
    have pos : 0 < ρ (c p) := pr _ hp
    refine ⟨m, u, H, fun z => ((Module.finrank ℂ E).factorial : ℝ) / ρ z, ch,
      continuousAt_const.div hr pos.ne', div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) pos, ?_⟩
    filter_upwards [he, c.open_target.eventually_mem hp] with z hz hzt
    refine ⟨hz.1, hz.2.1, (jacobian_ratio h hk γ p hzt).trans ?_⟩
    rw [pullback_block hγ p hzt u hz.1 hz.2.1 hz.2.2]
  refine ⟨continuous_iff_continuousAt.mpr fun p => ?_, patch⟩
  obtain ⟨m, u, H, w, ch, cw, _, he⟩ := patch p
  let c := chartAt E p
  have ha := he.self_of_nhds.1
  have ca : ContinuousAt (ambientColumns u e) (c p) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact (((ContinuousLinearMap.apply ℂ ℂ (e j)).analyticAt _).comp
      (ha i).fderiv).continuousAt
  have cj : ContinuousAt (fun z => J (c.symm z)) (c p) :=
    (cw.mul (continuous_det_aux ca ch)).congr (he.mono fun _ hz => hz.2.2.symm)
  have hp : p ∈ c.source := mem_chart_source E p
  exact (cj.comp (c.continuousAt hp)).congr
    ((c.open_source.eventually_mem hp).mono fun y hy => congrArg J (c.left_inv hy))

end MMPCheck
end
