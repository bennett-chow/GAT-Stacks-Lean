/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedExteriorJoin
import RicciFlow.VolumeDichotomy.SignedRamp

/-! # The joined curvature weight with the manuscript ramp and its actual parameters -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Choose one smooth convex ramp before choosing the remote point, its frame or ε.
On the actual collar the choices agree exactly. The positive scalar margin and the
size of the correction hold for the same ramp whose second derivative enters dissipation. -/
theorem original_signed_joined_ramp_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {K : ℝ} (hK : 0 ≤ K) (α : ℝ) {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    ∀ᶠ N : ℝ in atTop,
      let ρ := 1 / Real.sqrt N
      let δ := 1 / (Real.sqrt N)^3
      ∃ (J : ℝ → ℝ) (F : ℝ), ContDiff ℝ ∞ J ∧ ConvexOn ℝ univ J ∧
        (∀ s ≥ ρ/4, J s = s) ∧ (∀ s ≤ -(ρ/4), J s = 0) ∧
        (∀ s, 0 ≤ deriv J s ∧ deriv J s ≤ 1 ∧ 0 ≤ J s - s * deriv J s ∧
          J s - s * deriv J s ≤ ρ/4 ∧
          deriv (deriv J) s ≤ c₂*N*deriv J s + c₃*δ*(1-deriv J s)) ∧
        11 ≤ F ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∃ (v : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x)) (μ : Fin 3 → ℝ),
        v 0 = potentialUnitNormal g f x ∧
        (∀ i j, g.inner x (v i) (v j) = if i = j then 1 else 0) ∧
        pointwiseHorizontalHodgeMatrix g x (fun i => v i.succ) = Matrix.diagonal μ ∧
        μ 1 ≤ μ 2 ∧ μ 2 ≤ μ 0 ∧
        let a := metricScalarAt g x / 2
        let w := μ 0
        let b := μ 1+μ 2
        b/w ≤ 4*δ → ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ A : ℝ, 0 ≤ A → A ≤ K*N →
        let c := regularizedLowerBlockGap ε (pointwiseHorizontalHodgeMatrix g x (fun i => v i.succ))
        let q := (w-(N+2*w)*b+A*b^2/w+α*c)/a-(1-ρ)
        μ 2 < μ 0 ∧ (q ≤ ρ/4 → a*δ/2 ≤ b) ∧
          (3*δ ≤ b/w → (1-ρ)*a+a*J q = (1-ρ)*a) ∧ 0 ≤ a*J q ∧ a*J q ≤ 5*ρ := by
  obtain ⟨N₀,_,hgeom⟩ := original_signed_join_collar_of_zero_avr hn hdim hzero κ hcompare
    hreg hexclude hvol hK α
  filter_upwards [eventually_ge_atTop N₀,eventually_gt_atTop (1:ℝ),
    signed_ramp_for_large_N hc₂ hc₃] with N hN hlarge hchoose
  intro ρ δ
  let t := Real.sqrt N
  have ht : 1 < t := by
    simpa only [Real.sqrt_one,t] using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hlarge
  have htpos : 0 < t := zero_lt_one.trans ht
  have hsq : t^2 = N := Real.sq_sqrt (zero_lt_one.trans hlarge).le
  have hδ : 0 < δ := one_div_pos.mpr (pow_pos htpos _)
  have hscale : N*δ = ρ := by
    change N*(1/t^3) = 1/t
    rw [← hsq]; field_simp
  have hρ : ρ ≤ 1 := by
    change 1/t ≤ 1
    exact (div_le_iff₀ htpos).mpr (by linarith)
  have hwidth : 1 / (4 * Real.sqrt N) = ρ/4 := by dsimp only [ρ]; ring
  obtain ⟨J,hJ,hcv,hl,hr,hder⟩ := hchoose
  simp only [hwidth] at hl hr hder
  obtain ⟨F,hF,hrows⟩ := hgeom N hN δ hδ (hscale ▸ hρ)
  refine ⟨J,F,hJ,hcv,hr,hl,?_,hF,?_⟩
  · intro s
    obtain ⟨h₀,h₁,h₂,h₃,_,_,hy⟩ := hder s
    refine ⟨h₀,h₁,h₂,h₃,?_⟩
    simpa only [δ,div_eq_mul_inv,one_mul] using hy
  · intro x hx hS
    obtain ⟨v,μ,hv,hON,hd,hu,hz,hrow⟩ := hrows x hx hS
    refine ⟨v,μ,hv,hON,hd,hu,hz,?_⟩
    dsimp only at hrow
    rw [hscale] at hrow
    intro a w b hb ε hε hεδ A hA hAK c q
    obtain ⟨hzw,hb',hj⟩ := hrow hb ε hε hεδ A hA hAK
    have hJsize (s : ℝ) : 0 ≤ J s ∧ J s ≤ max s 0+ρ/4 :=
      ⟨(le_max_right s 0).trans (hder s).2.2.2.2.1,(hder s).2.2.2.2.2.1⟩
    exact ⟨hzw,hb',hj J hl hJsize⟩

end RicciFlow.VolumeDichotomy
