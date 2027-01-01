/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.NormalTubeSupport
import RicciFlow.Analysis.Calculus.SmoothCutoff

/-!
# The actual squared-distance cutoff, extended by zero

The cutoff uses actual squared Riemannian distance on the retained normal
domain. Outside it, the definition is zero. Compact inner normal tubes prove
that this extension is smooth jointly in time, pole and observation point.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison (gBall)
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The explicit normal cutoff, with inner radius `ρ` and outer radius `2 * ρ`.
The normal domain is part of the definition: infinite distance on different
components must not become a spurious zero distance through `ENNReal.toReal`. -/
def normalCutoff (g : ℝ → SmoothRiemannianMetric I M)
    (D : Set (ℝ × (M × M))) (ρ : ℝ) : ℝ × (M × M) → ℝ :=
  D.indicator (fun q => Real.smoothCutoff (ρ ^ 2) (4 * ρ ^ 2)
    ((riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2))

/-- On the normal domain the cutoff is the prescribed scalar transition. -/
theorem normalCutoff_eq_of_mem (g : ℝ → SmoothRiemannianMetric I M)
    {D : Set (ℝ × (M × M))} (ρ : ℝ) {q : ℝ × (M × M)} (hq : q ∈ D) :
    normalCutoff g D ρ q = Real.smoothCutoff (ρ ^ 2) (4 * ρ ^ 2)
      ((riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) := indicator_of_mem hq _

/-- Outside the prescribed normal domain the cutoff is exactly zero. -/
theorem normalCutoff_eq_zero_of_notMem (g : ℝ → SmoothRiemannianMetric I M)
    {D : Set (ℝ × (M × M))} (ρ : ℝ) {q : ℝ × (M × M)} (hq : q ∉ D) :
    normalCutoff g D ρ q = 0 := indicator_of_notMem hq _

/-- The cutoff equals one on the inner closed normal tube. -/
theorem normalCutoff_eq_one_of_distance_le (g : ℝ → SmoothRiemannianMetric I M)
    {D : Set (ℝ × (M × M))} {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ × (M × M)} (hq : q ∈ D)
    (hd : (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ≤ ρ) :
    normalCutoff g D ρ q = 1 := by
  rw [normalCutoff_eq_of_mem g ρ hq]
  exact Real.smoothCutoff_eq_one (by nlinarith [sq_pos_of_pos hρ])
    (sq_le_sq₀ ENNReal.toReal_nonneg hρ.le |>.mpr hd)

/-- The cutoff vanishes beyond the outer closed normal tube. -/
theorem normalCutoff_eq_zero_of_two_mul_le_distance (g : ℝ → SmoothRiemannianMetric I M)
    {D : Set (ℝ × (M × M))} {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ × (M × M)}
    (hd : 2 * ρ ≤ (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal) :
    normalCutoff g D ρ q = 0 := by
  by_cases hq : q ∈ D
  · rw [normalCutoff_eq_of_mem g ρ hq]
    apply Real.smoothCutoff_eq_zero (by nlinarith [sq_pos_of_pos hρ])
    nlinarith [sq_le_sq₀ (show 0 ≤ 2 * ρ by positivity) ENNReal.toReal_nonneg |>.mpr hd]
  · exact normalCutoff_eq_zero_of_notMem g ρ hq

/-- The actual cutoff has values between zero and one everywhere. -/
theorem normalCutoff_mem_Icc (g : ℝ → SmoothRiemannianMetric I M)
    (D : Set (ℝ × (M × M))) (ρ : ℝ) (q : ℝ × (M × M)) :
    normalCutoff g D ρ q ∈ Icc 0 1 := by
  by_cases hq : q ∈ D
  · rw [normalCutoff_eq_of_mem g ρ hq]
    exact Real.smoothCutoff_mem_Icc _ _ _
  · rw [normalCutoff_eq_zero_of_notMem g ρ hq]
    exact ⟨le_rfl, zero_le_one⟩

/-- On an open normal domain, the explicit cutoff is smooth by smoothness of
the actual squared-distance phase. This interior statement needs no exterior
distance regularity. -/
theorem contMDiffOn_normalCutoff_interior (g : ℝ → SmoothRiemannianMetric I M)
    {D : Set (ℝ × (M × M))} (hD : IsOpen D) (ρ : ℝ)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) D) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (normalCutoff g D ρ) D := by
  intro q hq
  have heq : normalCutoff g D ρ =ᶠ[𝓝 q]
      (fun z => Real.smoothCutoff (ρ ^ 2) (4 * ρ ^ 2)
        ((riemannianEDistOf (g z.1) z.2.1 z.2.2).toReal ^ 2)) := by
    filter_upwards [hD.mem_nhds hq] with z hz
    exact normalCutoff_eq_of_mem g ρ hz
  exact (((Real.contDiff_smoothCutoff _ _).contMDiff.contMDiffAt.comp q
    (hS.contMDiffAt (hD.mem_nhds hq))).congr_of_eventuallyEq heq).contMDiffWithinAt


variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [T2Space (TangentBundle I M)]

/-- The zero extension is identically zero on a full joint neighborhood of
every exterior point whose time-pole base remains in the normal base domain. -/
theorem normalCutoff_eventually_zero_of_notMem_target
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {V : Set (ℝ × M)} (hV : IsOpen V)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) V)
    {r ρ : ℝ} (hρ : 0 < ρ) (hρr : 2 * ρ < r)
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hsrc : Φ.source = {q | (q.1, q.2.proj) ∈ V ∧ q.2.snd ∈ gBall (g q.1) q.2.proj r})
    (htgt : Φ.target = {q | (q.1, q.2.1) ∈ V ∧
      q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 r})
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    (hd : ∀ q ∈ Φ.source, riemannianEDistOf (g q.1) q.2.proj
      (expMap (g q.1) q.2.proj q.2.snd) =
        ENNReal.ofReal (Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd)))
    {q : ℝ × (M × M)} (hq : q ∉ Φ.target) (hqV : (q.1, q.2.1) ∈ V) :
    normalCutoff g Φ.target ρ =ᶠ[𝓝 q] 0 := by
  have hev := eventually_lt_normal_distance_of_notMem_target b g hV hg
    (by linarith) hρr Φ hsrc htgt hF hd hq hqV
  filter_upwards [hev] with z hz
  by_cases hzT : z ∈ Φ.target
  · exact normalCutoff_eq_zero_of_two_mul_le_distance g hρ (hz hzT).le
  · exact normalCutoff_eq_zero_of_notMem g ρ hzT


/-- The actual cutoff is smooth on all spatial pairs over the open normal
base domain, including across the boundary of the normal target. -/
theorem contMDiffOn_normalCutoff
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {V : Set (ℝ × M)} (hV : IsOpen V)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) V)
    {r ρ : ℝ} (hρ : 0 < ρ) (hρr : 2 * ρ < r)
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hsrc : Φ.source = {q | (q.1, q.2.proj) ∈ V ∧ q.2.snd ∈ gBall (g q.1) q.2.proj r})
    (htgt : Φ.target = {q | (q.1, q.2.1) ∈ V ∧
      q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 r})
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    (hd : ∀ q ∈ Φ.source, riemannianEDistOf (g q.1) q.2.proj
      (expMap (g q.1) q.2.proj q.2.snd) =
        ENNReal.ofReal (Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd)))
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) Φ.target) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (normalCutoff g Φ.target ρ)
      {q | (q.1, q.2.1) ∈ V} := by
  intro q hqV
  by_cases hq : q ∈ Φ.target
  · exact ((contMDiffOn_normalCutoff_interior g Φ.open_target ρ hS).contMDiffAt
      (Φ.open_target.mem_nhds hq)).contMDiffWithinAt
  · exact (contMDiffAt_const.congr_of_eventuallyEq
      (normalCutoff_eventually_zero_of_notMem_target b g hV hg hρ hρr
        Φ hsrc htgt hF hd hq hqV)).contMDiffWithinAt

end HeatParametrix
