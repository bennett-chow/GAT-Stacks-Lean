/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Differential
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.CompactSupport
import Mathlib.MeasureTheory.Integral.Average

/-! # Tangency from the closed angular slices

Ordinary Stokes on each compact, connected slice gives a point where its angular
divergence vanishes. The trace of the strain at these points detects a constant radial
component even if the compact core of the ambient orbifold has singularities.
-/

set_option autoImplicit false
noncomputable section

open Bundle Set Filter Manifold MeasureTheory BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology

namespace BryantOrbifold

section Slice
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]

/-- Stokes on one closed, connected, nonempty level gives a zero of divergence. -/
theorem exists_divergence_eq_zero (g : SmoothRiemannianMetric I N)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : N → Type _)⟯) : ∃ x, divergenceG g W x = 0 := by
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  let μ := riemannianVolumeMeasure I N g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hc := (divergence_g_contMDiff g W).continuous
  have hi : Integrable (divergenceG g W) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hav : (⨍ x, divergenceG g W x ∂μ) = 0 := by
    rw [average_eq, show (∫ x, divergenceG g W x ∂μ) = 0 from
      integral_divergence_eq_zero_of_compact g W, smul_zero]
  obtain ⟨a, ha⟩ := exists_le_average (NeZero.ne μ) hi
  obtain ⟨b, hb⟩ := exists_average_le (NeZero.ne μ) hi
  rw [hav] at ha hb
  exact intermediate_value_univ a b hc ⟨ha, hb⟩

/-- The trace of the strain on the slice is the radial strain plus twice the angular
divergence. The limits are stated along arbitrary choices of angles on the same slices. -/
theorem radial_constant_eq_zero_of_slice_trace (g : ℝ → SmoothRiemannianMetric I N)
    (W : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : N → Type _)⟯)
    (v Hs t : ℝ → N → ℝ) {c : ℝ}
    (htrace : ∀ᶠ s in atTop, ∀ x, t s x = v s x * Hs s x + 2 * divergenceG (g s) (W s) x)
    (hv : ∀ x : ℝ → N, Tendsto (fun s => v s (x s)) atTop (𝓝 c))
    (hH : ∀ x : ℝ → N, Tendsto (fun s => s * Hs s (x s)) atTop (𝓝 3))
    (ht : ∀ x : ℝ → N, Tendsto (fun s => s * t s (x s)) atTop (𝓝 0)) : c = 0 := by
  choose x hx using fun s => exists_divergence_eq_zero (g s) (W s)
  have he : (fun s => s * t s (x s)) =ᶠ[atTop] fun s => v s (x s) * (s * Hs s (x s)) := by
    filter_upwards [htrace] with s hs
    rw [hs, hx, mul_zero, add_zero]
    ring
  have hlim := tendsto_nhds_unique ((ht x).congr' he) ((hv x).mul (hH x))
  linarith

end Slice

/-- The normalized tangential trace of the potential Hessian determines the expansion
coefficient without differentiating a limit of the slice metrics. The derivative is
evaluated on the same radial unit vector as the normal Ricci contraction. -/
theorem tendsto_scaled_slice_expansion {ι : Type*} {l : Filter ι}
    {s R dRn q : ι → ℝ} (hsR : Tendsto (fun i => s i * R i) l (𝓝 (3 / 2 : ℝ)))
    (hR : Tendsto R l (𝓝 0)) (hdR : Tendsto (fun i => s i * dRn i) l (𝓝 0))
    (hq : Tendsto q l (𝓝 1)) :
    Tendsto (fun i => s i * (2 * (R i + dRn i / (2 * q i)) / (1 - R i))) l (𝓝 3) := by
  have hn := hsR.add (hdR.div ((tendsto_const_nhds (x := (2 : ℝ))).mul hq) (by norm_num))
  have hD := (tendsto_const_nhds (x := (1 : ℝ))).sub hR
  have hh := ((tendsto_const_nhds (x := (2 : ℝ))).mul hn).div hD (by norm_num)
  convert hh using 1
  · funext i
    simp only [Pi.div_apply]
    ring
  · norm_num

end BryantOrbifold
