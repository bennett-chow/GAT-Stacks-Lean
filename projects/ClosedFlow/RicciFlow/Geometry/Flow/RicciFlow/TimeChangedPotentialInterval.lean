/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.TimeChangedPotentialComparison

/-! # Translated bounded-potential comparison in either orientation -/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] [PreconnectedSpace M]

/-- The same complete bounded-potential comparison on any translated closed
interval, retaining only continuity at its endpoints. -/
theorem bounded_potential_subsolution_nonpos_time_change_interval
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (τ : ℝ → ℝ) (hτc : Continuous τ)
    {a b K Q : ℝ} (hab : a ≤ b) (hn : 2 ≤ Module.finrank ℝ E) (hK : 0 ≤ K) (hQ : 0 ≤ Q)
    (hcarrier : MapsTo τ (Icc a b) D.carrier)
    (hregular : MapsTo τ (Ioo a b) D.regular)
    (hτ : ∀ t ∈ Ioo a b, DifferentiableAt ℝ τ t)
    (hspeed : ∀ t ∈ Ioo a b, |deriv τ t| ≤ 1)
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (S.base.metric (τ t)))
    (hRic : ∀ t ∈ Ioo a b, ∀ y : M, ∀ v : TangentSpace I y,
      |ricciTensor (I := I) (S.base.metric (τ t)) y v v| ≤
        K * (S.base.metric (τ t)).inner y v v)
    (u : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ (univ : Set M)))
    (hut : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun s => u s x) t)
    (hus : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (q : ℝ → M → ℝ) (hq : ∀ t ∈ Ioo a b, ∀ x, -Q ≤ q t x)
    (hPu : ∀ t ∈ Ioo a b, ∀ x, 0 < u t x →
      deriv (fun s => u s x) t ≤
        laplacian (LeviCivita (S.base.metric (τ t))) (S.base.metric (τ t)) (u t) x -
          q t x * u t x)
    (hbounded : ∃ B : ℝ, ∀ t ∈ Icc a b, ∀ x, u t x ≤ B) (hinit : ∀ x, u a x ≤ 0)
    : ∀ t ∈ Icc a b, ∀ x, u t x ≤ 0 := by
  let θ := fun s => τ (s + a)
  let v := fun s x => u (s + a) x
  let p := fun s x => q (s + a) x
  have hI : ∀ s ∈ Icc 0 (b - a), s + a ∈ Icc a b := by
    intro s hs
    constructor <;> linarith only [hs.1, hs.2]
  have hJ : ∀ s ∈ Ioo 0 (b - a), s + a ∈ Ioo a b := by
    intro s hs
    constructor <;> linarith only [hs.1, hs.2]
  have hθc : Continuous θ := hτc.comp (continuous_id.add continuous_const)
  have hθ : ∀ s ∈ Ioo 0 (b - a), DifferentiableAt ℝ θ s :=
    fun s hs => (hτ (s + a) (hJ s hs)).comp s (differentiableAt_id.add_const a)
  have hspeed' : ∀ s ∈ Ioo 0 (b - a), |deriv θ s| ≤ 1 := by
    intro s hs
    have hh := ((hτ (s + a) (hJ s hs)).hasDerivAt.comp s
      ((hasDerivAt_id s).add_const a)).deriv
    have hd : deriv θ s = deriv τ (s + a) := by
      simpa only [θ, Function.comp_def, id_eq, mul_one] using hh
    rw [hd]
    exact hspeed (s + a) (hJ s hs)
  have hv : ContinuousOn (fun z : ℝ × M => v z.1 z.2)
      (Icc 0 (b - a) ×ˢ (univ : Set M)) :=
    hu.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
      (fun z hz => ⟨hI z.1 hz.1, hz.2⟩)
  have hvt : ∀ s ∈ Ioo 0 (b - a), ∀ x, DifferentiableAt ℝ (fun r => v r x) s :=
    fun s hs x => (hut (s + a) (hJ s hs) x).comp s (differentiableAt_id.add_const a)
  have hpv : ∀ s ∈ Ioo 0 (b - a), ∀ x, 0 < v s x →
      deriv (fun r => v r x) s ≤
        laplacian (LeviCivita (S.base.metric (θ s))) (S.base.metric (θ s)) (v s) x -
          p s x * v s x := by
    intro s hs x hx
    have hh := ((hut (s + a) (hJ s hs) x).hasDerivAt.comp s
      ((hasDerivAt_id s).add_const a)).deriv
    have hd : deriv (fun r => v r x) s = deriv (fun r => u r x) (s + a) := by
      simpa only [v, Function.comp_def, id_eq, mul_one] using hh
    rw [hd]
    exact hPu (s + a) (hJ s hs) x hx
  have hvb : ∃ B : ℝ, ∀ s ∈ Icc 0 (b - a), ∀ x, v s x ≤ B := by
    obtain ⟨B, hB⟩ := hbounded
    exact ⟨B, fun s hs x => hB (s + a) (hI s hs) x⟩
  have hh := bounded_potential_subsolution_nonpos_time_change S hS θ hθc
    (sub_nonneg.mpr hab) hn hK hQ (fun _ hs => hcarrier (hI _ hs))
    (fun _ hs => hregular (hJ _ hs)) hθ hspeed'
    (fun s hs => hcomplete (s + a) (hI s hs)) (fun s hs => hRic (s + a) (hJ s hs))
    v hv hvt (fun s hs => hus (s + a) (hJ s hs)) p
    (fun s hs => hq (s + a) (hJ s hs)) hpv hvb
    (fun x => by simpa only [v, zero_add] using hinit x)
  intro t ht x
  have ht' : t - a ∈ Icc 0 (b - a) := by constructor <;> linarith only [ht.1, ht.2]
  simpa only [v, sub_add_cancel] using hh (t - a) ht' x

end RicciFlow.Geometry.Flow
