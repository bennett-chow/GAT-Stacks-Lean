/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.MovingTimeChain
import DifferentialGeometry.Bundle.PartialMfderiv.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # The actual drift and signed time chain rule of a moving coordinate inverse -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace RicciFlow.Geometry.Manifold
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A genuine joint coordinate graph retaining time and pole. The forward
map is supplied as an actual geometric map; all inverse calculus is derived. -/
structure MovingCoordinateChart (Y : (ℝ × M) × F → M) where
  /-- The genuine smooth graph and inverse on their open domains. -/
  graph : PartialDiffeomorph ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F))
    (𝓘(ℝ, ℝ).prod (I.prod I)) ((ℝ × M) × F) (ℝ × (M × M)) ∞
  graph_eq : graph.toFun = fun q => (q.1.1, q.1.2, Y q)

variable {Y : (ℝ × M) × F → M}

/-- The actual inverse vector, rather than an independently postulated coordinate field. -/
def MovingCoordinateChart.inverse (d : MovingCoordinateChart (I := I) Y)
    (q : ℝ × (M × M)) : F := (d.graph.invFun q).2

/-- The actual drift is minus the fixed-geometric-point time derivative of
the genuine inverse, evaluated at the actual forward normal map. -/
def MovingCoordinateChart.drift (d : MovingCoordinateChart (I := I) Y)
    (q : (ℝ × M) × F) : F :=
  -deriv (fun t => d.inverse (t, q.1.2, Y q)) q.1.1

omit [IsManifold I ∞ M] in
/-- The actual forward coordinate map is jointly smooth on the genuine source. -/
theorem MovingCoordinateChart.forward_smooth (d : MovingCoordinateChart (I := I) Y) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) I ∞ Y d.graph.source := by
  apply (contMDiff_snd.snd.comp_contMDiffOn d.graph.contMDiffOn_toFun).congr
  intro q _
  change Y q = (d.graph.toFun q).2.2
  rw [d.graph_eq]

omit [IsManifold I ∞ M] in
/-- The inverse of a retained-base graph retains the same time and pole. -/
theorem MovingCoordinateChart.inverse_eq (d : MovingCoordinateChart (I := I) Y)
    {q : ℝ × (M × M)} (hq : q ∈ d.graph.target) :
    d.graph.invFun q = ((q.1, q.2.1), d.inverse q) := by
  have he := d.graph.right_inv hq
  change d.graph.toFun (d.graph.invFun q) = q at he
  rw [d.graph_eq] at he
  have hb := congrArg (fun z : ℝ × (M × M) => (z.1, z.2.1)) he
  exact Prod.ext hb rfl

omit [IsManifold I ∞ M] in
/-- The actual inverse vector is jointly smooth on the genuine target. -/
theorem MovingCoordinateChart.inverse_smooth (d : MovingCoordinateChart (I := I) Y) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, F) ∞ d.inverse d.graph.target :=
  contMDiff_snd.comp_contMDiffOn d.graph.contMDiffOn_invFun

/-- The actual drift is jointly smooth; its sign is fixed by the true inverse identity. -/
theorem MovingCoordinateChart.drift_smooth (d : MovingCoordinateChart (I := I) Y) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ d.drift d.graph.source := by
  intro q hq
  have hv := d.inverse_smooth.contMDiffAt (d.graph.open_target.mem_nhds (d.graph.map_source hq))
  have hd := (DifferentialGeometry.timeDeriv_smoothAt hv (m := ∞) (by simp)).neg
  have hc := hd.comp q
    (d.graph.contMDiffOn_toFun.contMDiffAt (d.graph.open_source.mem_nhds hq))
  apply hc.contMDiffWithinAt.congr
  · intro z _
    change d.drift z = -deriv (fun t => d.inverse (t, (d.graph.toFun z).2)) (d.graph.toFun z).1
    rw [d.graph_eq]
    rfl
  · change d.drift q = -deriv (fun t => d.inverse (t, (d.graph.toFun q).2)) (d.graph.toFun q).1
    rw [d.graph_eq]
    rfl

omit [IsManifold I ∞ M] in
/-- The inverse vector at a true coordinate image is exactly the original vector. -/
theorem MovingCoordinateChart.inverse_forward (d : MovingCoordinateChart (I := I) Y)
    {q : (ℝ × M) × F} (hq : q ∈ d.graph.source) :
    d.inverse (q.1.1, q.1.2, Y q) = q.2 := by
  have hh := congrArg Prod.snd (d.graph.left_inv hq)
  change (d.graph.invFun (d.graph.toFun q)).2 = q.2 at hh
  simpa only [d.graph_eq, MovingCoordinateChart.inverse] using hh

omit [IsManifold I ∞ M] in
/-- A true normal center has zero drift. This uses the local inverse identity
on an open base neighborhood, not a merely pointwise vanishing assumption. -/
theorem MovingCoordinateChart.drift_zero (d : MovingCoordinateChart (I := I) Y)
    {A : Set (ℝ × M)} (hA : IsOpen A)
    (hzero : ∀ p ∈ A, (p, (0 : F)) ∈ d.graph.source ∧ Y (p, 0) = p.2)
    {p : ℝ × M} (hp : p ∈ A) : d.drift (p, 0) = 0 := by
  have hev : (fun t => d.inverse (t, p.2, Y (p, 0))) =ᶠ[𝓝 p.1] (fun _ => (0 : F)) := by
    have ht : ∀ᶠ t in 𝓝 p.1, (t, p.2) ∈ A :=
      (continuous_id.prodMk continuous_const).continuousAt (hA.mem_nhds hp)
    filter_upwards [ht] with t ht
    have hh := d.inverse_forward (hzero (t, p.2) ht).1
    simpa only [(hzero p hp).2, (hzero (t, p.2) ht).2] using hh
  rw [MovingCoordinateChart.drift, hev.deriv_eq, deriv_const, neg_zero]

omit [IsManifold I ∞ M] in
/-- The fixed-geometric-point time derivative is the moving-coordinate time
derivative minus the spatial derivative in the actual drift direction. -/
theorem MovingCoordinateChart.time_chain_rule (d : MovingCoordinateChart (I := I) Y)
    {ψ : ℝ × (M × M) → ℝ} {q : (ℝ × M) × F} (hq : q ∈ d.graph.source)
    (hψ : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ ψ (d.graph q)) :
    deriv (fun t => ψ (t, q.1.2, Y q)) q.1.1 =
      deriv (fun t => (ψ ∘ d.graph) ((t, q.1.2), q.2)) q.1.1 -
        fderiv ℝ (fun v => (ψ ∘ d.graph) (q.1, v)) q.2 (d.drift q) := by
  let x := Y q
  let u := fun t => d.inverse (t, q.1.2, x)
  let f := fun z : ℝ × F => (ψ ∘ d.graph) ((z.1, q.1.2), z.2)
  have hqtarget : (q.1.1, q.1.2, x) ∈ d.graph.target := by
    have hh := d.graph.map_source hq
    change d.graph.toFun q ∈ _ at hh
    simpa only [d.graph_eq, x] using hh
  have huval : u q.1.1 = q.2 := d.inverse_forward hq
  have harg : ContMDiff 𝓘(ℝ, ℝ × F) ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) ∞
      (fun z : ℝ × F => ((z.1, q.1.2), z.2)) :=
    (contDiff_fst.contMDiff.prodMk contMDiff_const).prodMk contDiff_snd.contMDiff
  have hfc := (hψ.comp q
    (d.graph.contMDiffOn_toFun.contMDiffAt (d.graph.open_source.mem_nhds hq))).comp
      (q.1.1, q.2) harg.contMDiffAt
  have hf : DifferentiableAt ℝ f (q.1.1, u q.1.1) := by
    rw [huval]
    exact hfc.contDiffAt.differentiableAt (by simp)
  have htime : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (I.prod I)) ∞
      (fun t : ℝ => (t, q.1.2, x)) := contMDiff_id.prodMk contMDiff_const
  have hu := ((d.inverse_smooth.contMDiffAt (d.graph.open_target.mem_nhds hqtarget)).comp
    q.1.1 htime.contMDiffAt).contDiffAt.differentiableAt (by simp)
  have hdu : HasDerivAt u (deriv u q.1.1) q.1.1 := hu.hasDerivAt
  have hc := hf.hasDerivAt_comp_time_curve hdu
  have heq : (fun t => f (t, u t)) =ᶠ[𝓝 q.1.1] (fun t => ψ (t, q.1.2, x)) := by
    have ht : ∀ᶠ t in 𝓝 q.1.1, (t, q.1.2, x) ∈ d.graph.target :=
      htime.continuous.continuousAt (d.graph.open_target.mem_nhds hqtarget)
    filter_upwards [ht] with t ht
    have he := d.graph.right_inv ht
    change d.graph.toFun (d.graph.invFun (t, q.1.2, x)) = (t, q.1.2, x) at he
    rw [d.inverse_eq ht] at he
    exact congrArg ψ he
  have hd := hc.deriv
  rw [heq.deriv_eq, huval] at hd
  have hvel : deriv u q.1.1 = -d.drift q := by
    simp only [MovingCoordinateChart.drift, neg_neg, u, x]
  rw [hvel, map_neg] at hd
  exact hd.trans (by rfl)

end RicciFlow.Geometry.Manifold
